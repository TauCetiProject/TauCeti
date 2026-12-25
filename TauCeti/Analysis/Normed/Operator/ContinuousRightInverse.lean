/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Continuous right inverses of surjections of Banach spaces

A surjective continuous linear map `T : E → F` of real Banach spaces need not have a continuous
linear right inverse, but it always has a continuous one, which may be chosen to vanish at `0`
(`ContinuousLinearMap.exists_continuous_rightInverse`). This is the Bartle–Graves theorem. By the
open mapping theorem `y ↦ T ⁻¹' {y}` is lower hemicontinuous, and its values are closed affine
subspaces, so it has a continuous selection by Michael's theorem
(`LowerHemicontinuous.exists_continuous_selection`).

## References

* R. G. Bartle and L. M. Graves, *Mappings between function spaces*, Transactions of the American
  Mathematical Society 72 (1952), 400–413.
* E. Michael, *Continuous selections. I*, Annals of Mathematics 63 (1956), 361–382.
-/

public section

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The Bartle–Graves theorem.** A surjective continuous linear map of real Banach spaces has a
continuous right inverse, in general nonlinear, which vanishes at `0`. -/
theorem exists_continuous_rightInverse (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    ∃ s : F → E, Continuous s ∧ s 0 = 0 ∧ Function.RightInverse s T := by
  obtain ⟨s, hs, hsT⟩ := (isOpenMap_iff_lowerHemicontinuous.1
    (T.isOpenMap hT)).exists_continuous_selection (fun y ↦ hT y)
      (fun y ↦ (convex_singleton y).linear_preimage (T : E →ₗ[ℝ] F))
      (fun y ↦ isClosed_singleton.preimage T.continuous)
  have hsT' (y : F) : T (s y) = y := hsT y
  exact ⟨fun y ↦ s y - s 0, by fun_prop, sub_self _, fun y ↦ by simp [hsT']⟩

end ContinuousLinearMap
