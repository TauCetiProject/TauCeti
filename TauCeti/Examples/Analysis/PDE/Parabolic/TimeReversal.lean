/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.LowOrder
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.SpaceIndependent

/-!
# Time reversal of the backward heat operator on `u = s`

On the slab `ℝⁿ × [0, T]`, the backward operator `P_back u = ∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u` and
the time reversal `R (x, s) = (x, T - s)` are related by
`P_R (u ∘ R) = -(P_back u) ∘ R`, where `P_R` is the forward operator with the reversed coefficients
(`TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_timeReverseLIE`). So `P_back u = g`
exactly when `P_R v = -g ∘ R` for `v = u ∘ R`, and the terminal-value problem for `P_back` is the
Cauchy problem for `P_R`.

This file checks the identity on the simplest explicit map, with `a = I`, `b = 0` and `c = 0`,
for which `P_back = ∂ₜ + Δ`, and its reversed coefficients are the same constants, so `P_R = ∂ₜ - Δ`
(`TauCeti.Examples.ParabolicTimeReversal.exists_euclideanBackwardParabolicOperatorL_eq_const`).
For `u(x, s) = s` one has `P_back u = u_t + Δu = 1`, while `v = u ∘ R` is `v(x, s) = T - s` and
`P_R v = v_t - Δv = -1`, which is `-(1 ∘ R)`: the sign of the time derivative changes and the
spatial part does not.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 4
  (backward problems by time reversal).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicTimeReversal

open Set ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α T : ℝ≥0} {hT : (0 : ℝ) < T}

/-- **Time reversal on `u = s`.** On `ℝⁿ × [0, T]`, the map `u(x, s) = s` of
`C_b^{2+α,1+α/2}` satisfies `P_back u = ∂ₜu + Δu = 1`. Its time reversal `v = u ∘ R`,
`R (x, s) = (x, T - s)`, is `v(x, s) = T - s`, and it satisfies `P v = ∂ₜv - Δv = -1`. -/
theorem exists_euclideanBackwardParabolicOperatorL_eq_const (hα : α ≤ 1) :
    ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      (∀ p, u p = (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time) ∧
      euclideanBackwardParabolicOperatorL hα
          (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0 u = HolderSpace.const 1 ∧
      (∀ p, timeReverseLIE T (sub_self (T : ℝ)).symm (sub_zero (T : ℝ)).symm u p =
        T - (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time) ∧
      euclideanParabolicOperatorL hα (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0
          (timeReverseLIE T (sub_self (T : ℝ)).symm (sub_zero (T : ℝ)).symm u) =
        HolderSpace.const (-1) := by
  -- The map `u = s`, built from main's map of time alone.
  set u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT :=
    ParabolicCkHolderSpace.equivParabolicC2HolderSpace
      (ParabolicCkHolderSpace.compSlabTime (k := 2) hα (g := id) contDiff_id)
  have hu : ∀ p, u p = (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time := fun p ↦ by
    simp [u]
  -- `u` is constant in space, and its time derivative is `1`.
  have hx : ∀ p, spatialFDerivL u p = 0 := fun p ↦ by simp [u]
  have hxx : ∀ p, spatialSecondFDerivL u p = 0 := fun p ↦ by
    simp [u, LinearIsometryEquiv.map_zero]
  have ht : ∀ p, timeDerivL u p = 1 := fun p ↦ by simp [u]
  refine ⟨u, hu, HolderSpace.ext fun p ↦ ?_, fun p ↦ ?_, HolderSpace.ext fun p ↦ ?_⟩
  · simp [hx, hxx, ht, HolderSpace.zero_apply]
  · simp [hu, coe_slabTimeReverse, time_timeReverse]
  · simp [hx, hxx, ht, HolderSpace.zero_apply]

end TauCeti.Examples.ParabolicTimeReversal
