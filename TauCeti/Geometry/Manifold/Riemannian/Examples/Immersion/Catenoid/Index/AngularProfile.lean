/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The angular ground-state inequality for the catenoid

In conformal height `t`, the first angular Jacobi operator of the catenoid is
`-∂² + 1 - 2 cosh⁻² t`. It has the positive solution `cosh⁻¹ t`. Its quadratic form is
nonnegative on an interval with Dirichlet conditions by the identity
`f'² + (1 - 2 cosh⁻² t) f² = (f' + tanh t f)² - (tanh t f²)'`.

Adapted from Giada Franz's [formalization in ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/3538c7709192d1cb6c2efc22db77bf41182c7226/ForTauCeti/Geometry/Manifold/Riemannian/Examples/Immersion/Catenoid/Index/Profile.lean
-/

public section

open MeasureTheory Set

namespace TauCeti.Manifold.Catenoid.Index

/-- The quadratic form of the first angular Jacobi operator `-∂² + 1 - 2 cosh⁻² t` of the
catenoid is nonnegative on `[a, b]` for `f` continuous on `[a, b]`, with right derivative `f'`
on `(a, b)` and `f` vanishing at both endpoints. -/
theorem integral_angularJacobiForm_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Ioi t) t)
    (ha : f a = 0) (hb : f b = 0) :
    0 ≤ ∫ t in a..b, (f' t ^ 2 + (1 - 2 / Real.cosh t ^ 2) * f t ^ 2) := by
  by_cases hφ : IntervalIntegrable
    (fun t ↦ f' t ^ 2 + (1 - 2 / Real.cosh t ^ 2) * f t ^ 2) volume a b
  · let G (t : ℝ) := -(f t ^ 2 * Real.sinh t / Real.cosh t)
    let G' (t : ℝ) := -((2 * f t * f' t * Real.sinh t + f t ^ 2 * Real.cosh t) *
      Real.cosh t - f t ^ 2 * Real.sinh t * Real.sinh t) / Real.cosh t ^ 2
    have hG (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivWithinAt G (G' t) (Ioi t) t := by
      have h := (((hf t ht).pow 2).mul (Real.hasDerivAt_sinh t).hasDerivWithinAt).div
        (Real.hasDerivAt_cosh t).hasDerivWithinAt
        (Real.cosh_pos t).ne'
      exact h.neg.congr_deriv (by simp only [G', Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]; ring)
    have hGc : ContinuousOn G (Icc a b) :=
      ((hfc.pow 2).mul Real.continuous_sinh.continuousOn |>.div
        Real.continuous_cosh.continuousOn fun t _ ↦ (Real.cosh_pos t).ne').neg
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hGc hG
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hφ) (fun t _ ↦ ?_)
    · simpa [G, ha, hb] using h
    · have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
      have hsq : f' t ^ 2 + (1 - 2 / Real.cosh t ^ 2) * f t ^ 2 - G' t =
          (f' t + f t * Real.sinh t / Real.cosh t) ^ 2 := by
        simp only [G']
        field_simp
        linear_combination (2 * f t ^ 2) * Real.cosh_sq t
      exact sub_nonneg.mp (hsq.ge.trans' (sq_nonneg _))
  · rw [intervalIntegral.integral_undef hφ]

end TauCeti.Manifold.Catenoid.Index
