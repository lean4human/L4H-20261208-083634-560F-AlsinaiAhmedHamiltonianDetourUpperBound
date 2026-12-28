import Target
import DetourBound

theorem wishpool_solution : wishpool_target_prop := by
  intro V inst G g hn
  classical
  unfold AlsinaiAhmed41.upperDetourDifferentDistanceNumber
  apply csSup_le'
  intro k hk
  obtain ⟨S,h,rfl⟩ := hk
  exact Detour.upper g hn h.1
