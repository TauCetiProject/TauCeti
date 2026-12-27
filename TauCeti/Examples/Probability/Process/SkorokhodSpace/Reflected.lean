/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.MeasureTheory.MeasurableSpace.Comap
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Examples: first passage below a level and reflection at the infimum

For the descending path `t ↦ -t` of the half-line:

* its first-passage time strictly below the level `-a` is `max a 0` for every real `a`; in
  particular it is `0` for `a = -1`, since the path starts at `0 < 1`, and for `a = 0`, since
  `-t < 0` at every `t > 0`;
* its reflection at its running infimum is the zero path.

The path stopped at time `1`, `t ↦ -min t 1`, agrees with it on `[0, 1]` but never passes below
`-1`. So the event that the first-passage time below `-1` is at most `1` does not belong to the
canonical filtration at time `1`: this time is a stopping time for the right-continuous hull of the
canonical filtration, but not for the canonical filtration itself.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Cadlag
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CadlagReflected

/-- The path `t ↦ -t`. -/
noncomputable def descendingPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ -(t : ℝ), by fun_prop⟩

@[simp] theorem descendingPath_apply (t : ℝ≥0) : descendingPath t = -(t : ℝ) := by
  simp [descendingPath]

/-- The running infimum of `t ↦ -t` at time `t` is `-t`. -/
theorem runningInf_descendingPath_apply (t : ℝ≥0) : runningInf descendingPath t = -(t : ℝ) := by
  refine le_antisymm ?_ ?_
  · simpa only [descendingPath_apply] using
      (runningInf_le (x := descendingPath) (s := t) (t := t) le_rfl)
  · rw [le_runningInf_iff]
    intro s hs
    rw [descendingPath_apply]
    exact neg_le_neg (NNReal.coe_le_coe.2 hs)

/-- The reflected path of `t ↦ -t` vanishes at every time. -/
theorem reflected_descendingPath_apply (t : ℝ≥0) : reflected descendingPath t = 0 := by
  rw [reflected_apply, runningInf_descendingPath_apply, descendingPath_apply]
  ring

/-- The reflected path of `t ↦ -t` is the zero path. -/
theorem reflected_descendingPath : reflected descendingPath = const 0 :=
  Cadlag.ext fun t ↦ by simpa using reflected_descendingPath_apply t

/-- The first-passage time of `t ↦ -t` strictly below the level `-a` is `max a 0`, for every
real `a`. -/
theorem firstPassageBelow_descendingPath (a : ℝ) :
    firstPassageBelow a descendingPath = ENNReal.ofReal (max a 0) := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [max_eq_right ha.le, ENNReal.ofReal_zero]
    exact firstPassageBelow_eq_zero_of_apply_zero_lt (by simpa using ha)
  · rw [max_eq_left ha, ← ENNReal.ofNNReal_toNNReal]
    refine firstPassageBelow_eq_coe_of_forall_apply_lt_iff fun s ↦ ?_
    rw [descendingPath_apply, neg_lt_neg_iff, Real.toNNReal_lt_iff_lt_coe ha]

/-- The first-passage time below `-1` is a stopping time for the right-continuous hull of the
canonical filtration. -/
example : IsStoppingTime (canonicalFiltration ℝ).rightCont (firstPassageBelow 1) :=
  (adapted_canonicalFiltration ℝ).isStoppingTime_firstPassageBelow 1

/-- If the coordinate process has independent increments and starts at `0` almost surely, then its
increment over `[s, t]` is independent of the right-continuous hull of the canonical filtration at
time `s`. -/
example {Q : Measure (Cadlag ℝ)}
    (hQ : HasIndepIncrements (fun t (x : Cadlag ℝ) ↦ x t) Q) (h0 : ∀ᵐ x ∂Q, x 0 = 0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun x : Cadlag ℝ ↦ x t - x s) inferInstance)
      ((canonicalFiltration ℝ).rightCont s) Q := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  exact ((canonicalFiltration ℝ).isStoppingTime_firstPassageBelow
    (fun t ↦ (adapted_canonicalFiltration ℝ t).stronglyMeasurable)
    fun _ _ h ↦ hQ.indep_comap_sub_canonicalFiltration h0 h).2.1 hst

/-- The first-passage time below `-1` is not a stopping time for the canonical filtration itself:
`t ↦ -t` and the same path stopped at time `1`, `t ↦ -min t 1`, agree on `[0, 1]`, but their
first-passage times below `-1` are `1` and `∞`. -/
theorem not_isStoppingTime_firstPassageBelow_canonicalFiltration :
    ¬IsStoppingTime (canonicalFiltration ℝ) (firstPassageBelow 1) := by
  intro h
  have h1 := h.measurableSet_le 1
  rw [canonicalFiltration_eq_comap] at h1
  -- The two paths have the same restriction to `[0, 1]`.
  have hrestrict : (fun s : Set.Iic (1 : ℝ≥0) ↦ descendingPath s) =
      fun s : Set.Iic (1 : ℝ≥0) ↦ stop 1 descendingPath s := by
    ext ⟨s, hs⟩
    rw [stop_apply, min_eq_left (Set.mem_Iic.1 hs)]
  -- Stopping times take values in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  have hdesc : firstPassageBelow 1 descendingPath ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    simp [firstPassageBelow_descendingPath]
  have hle : firstPassageBelow 1 (stop 1 descendingPath) ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
    h1.preimage_singleton_subset_of_comap hdesc hrestrict.symm
  -- The stopped path never passes strictly below `-1`.
  have htop : firstPassageBelow 1 (stop 1 descendingPath) = ⊤ := by simp
  rw [htop] at hle
  exact ENNReal.coe_ne_top (top_le_iff.1 hle)

end TauCeti.Examples.CadlagReflected
