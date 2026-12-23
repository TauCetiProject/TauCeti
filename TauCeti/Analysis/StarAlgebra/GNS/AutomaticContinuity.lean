/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.StarAlgebra.GNS.Basic
import TauCeti.Analysis.Normed.Algebra.SquareRoot
import TauCeti.Analysis.StarAlgebra.GNS.Bounded
import TauCeti.Topology.Algebra.Star.RealModule

/-!
# Automatic continuity of positive functionals

On a unital complex Banach star algebra, `sqrtNearOne` supplies self-adjoint square roots near
the identity. This gives a real-part bound on self-adjoint elements; GNS Cauchy–Schwarz then
gives norm bounds and continuity. This is the square-root argument in Rieffel's notes below.

## Main statements

* `TauCeti.StarPositiveFunctional.re_apply_le_of_isSelfAdjoint`: for a continuous involution,
  bounds the real part on self-adjoint elements by `‖a‖ * (φ 1).re`.
* `TauCeti.StarPositiveFunctional.apply_star_mul_star_mul_mul_le`: for a continuous involution,
  `φ (star b * star a * a * b) ≤ ‖star a * a‖ * φ (star b * b)`, the real-part bound applied to
  the positive functional `x ↦ φ (star b * x * b)`.
* `TauCeti.StarPositiveFunctional.norm_apply_le_mul_sqrt_norm_star_mul_self`: for a continuous
  involution, bounds `‖φ a‖` by `(φ 1).re * Real.sqrt ‖star a * a‖`.
* `TauCeti.StarPositiveFunctional.norm_apply_le_mul_norm`: for an isometric involution,
  sharpens the bound to `(φ 1).re * ‖a‖`.
* `TauCeti.StarPositiveFunctional.continuous`: a positive functional on a unital complex
  Banach star algebra with continuous involution is continuous.

## References

* M. A. Rieffel, *C⋆-algebras*, Math 208 lectures, UC Berkeley, Spring 2008, notes by
  T. Johnson-Freyd, pp. 10–14.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace TauCeti.StarPositiveFunctional

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CompleteSpace A]
  (φ : StarPositiveFunctional A)

/-- A positive functional on a unital Banach star algebra with continuous involution satisfies
`(φ a).re ≤ ‖a‖ * (φ 1).re` for self-adjoint `a`. -/
theorem re_apply_le_of_isSelfAdjoint [ContinuousStar A] {a : A} (ha : IsSelfAdjoint a) :
    (φ a).re ≤ ‖a‖ * (φ 1).re := by
  let : StarModule ℝ A := ContinuousStar.starModule_real
  have hstrict (r : ℝ) (hr : ‖a‖ < r) : (φ a).re ≤ r * (φ 1).re := by
    have hr₀ : 0 < r := (norm_nonneg a).trans_lt hr
    let x : A := 1 - r⁻¹ • a
    have hx : IsSelfAdjoint x := (IsSelfAdjoint.one A).sub ((IsSelfAdjoint.all _).smul ha)
    have hball : ‖x - 1‖ < 1 := by
      simpa only [x, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr₀), inv_mul_lt_iff₀ hr₀, mul_one] using hr
    let y := sqrtNearOne A x
    have hy : star y * y = x := by
      rw [hx.sqrtNearOne.star_eq]
      exact mul_self_sqrtNearOne hball
    have hnonneg : 0 ≤ (φ x).re := hy ▸ (φ.square_nonneg y).1
    have hreal : (φ x).re = (φ 1).re - r⁻¹ * (φ a).re := by
      simp [x, ← Complex.coe_smul]
    rw [hreal, sub_nonneg, inv_mul_le_iff₀ hr₀] at hnonneg
    exact hnonneg
  apply ge_of_tendsto
    ((continuous_id.mul continuous_const).continuousWithinAt :
      ContinuousWithinAt (fun r : ℝ ↦ r * (φ 1).re) (Set.Ioi ‖a‖) ‖a‖)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hstrict r hr

/-- On a unital complex Banach star algebra with continuous involution, a positive functional
satisfies `φ (star b * star a * a * b) ≤ ‖star a * a‖ * φ (star b * b)`. -/
theorem apply_star_mul_star_mul_mul_le [ContinuousStar A] (a b : A) :
    φ (star b * star a * a * b) ≤ (‖star a * a‖ : ℂ) * φ (star b * b) := by
  -- The compression `x ↦ φ (star b * x * b)` is again a positive functional.
  let ψ : StarPositiveFunctional A :=
    { toLinearMap := φ.toLinearMap ∘ₗ (LinearMap.mulRight ℂ b ∘ₗ LinearMap.mulLeft ℂ (star b))
      square_nonneg x := by
        simpa [mul_assoc] using φ.square_nonneg (x * b) }
  have hψ (x : A) : ψ x = φ (star b * x * b) := by simp [ψ]
  have hre := ψ.re_apply_le_of_isSelfAdjoint (IsSelfAdjoint.star_mul_self a)
  rw [hψ, hψ, mul_one] at hre
  rw [φ.apply_star_mul_star_mul_mul_le_iff_re]
  simpa [mul_assoc] using hre

/-- The GNS Cauchy–Schwarz bound for a positive functional on a unital complex Banach star
algebra with continuous involution, in terms of `‖star a * a‖`. -/
theorem norm_apply_le_mul_sqrt_norm_star_mul_self [ContinuousStar A] [StarModule ℂ A] (a : A) :
    ‖φ a‖ ≤ (φ 1).re * Real.sqrt ‖star a * a‖ := by
  have hsq : ‖φ.classMap a‖ ^ 2 ≤ ‖star a * a‖ * ‖φ.cyclicVector‖ ^ 2 := by
    rw [φ.norm_classMap_sq, φ.norm_cyclicVector_sq]
    exact φ.re_apply_le_of_isSelfAdjoint (.star_mul_self a)
  have hclass : ‖φ.classMap a‖ ≤ Real.sqrt ‖star a * a‖ * ‖φ.cyclicVector‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rwa [mul_pow, Real.sq_sqrt (norm_nonneg _)])
  calc
    ‖φ a‖ ≤ ‖φ.cyclicVector‖ * ‖φ.classMap a‖ := by
      rw [← φ.inner_cyclicVector_classMap]
      exact norm_inner_le_norm _ _
    _ ≤ ‖φ.cyclicVector‖ * (Real.sqrt ‖star a * a‖ * ‖φ.cyclicVector‖) :=
      mul_le_mul_of_nonneg_left hclass (norm_nonneg _)
    _ = (φ 1).re * Real.sqrt ‖star a * a‖ := by rw [← φ.norm_cyclicVector_sq]; ring

/-- For an isometric involution, the bound for a positive functional sharpens to
`‖φ a‖ ≤ (φ 1).re * ‖a‖`. -/
theorem norm_apply_le_mul_norm [NormedStarGroup A] [StarModule ℂ A] (a : A) :
    ‖φ a‖ ≤ (φ 1).re * ‖a‖ := by
  have h₁ : 0 ≤ (φ 1).re := by simpa using (φ.square_nonneg 1).1
  have ha : ‖star a * a‖ ≤ ‖a‖ ^ 2 := by
    simpa only [norm_star, pow_two] using norm_mul_le (star a) a
  exact (φ.norm_apply_le_mul_sqrt_norm_star_mul_self a).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ha⟩) h₁)

/-- Algebraic positivity implies continuity on a unital complex Banach star algebra with
continuous involution. -/
@[fun_prop]
theorem continuous [ContinuousStar A] [StarModule ℂ A] : Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  have hcont : Continuous fun a : A ↦ (φ 1).re * Real.sqrt ‖star a * a‖ := by fun_prop
  simpa only [ContinuousAt, map_zero] using
    (squeeze_zero_norm φ.norm_apply_le_mul_sqrt_norm_star_mul_self (by
      simpa only [star_zero, zero_mul, norm_zero, Real.sqrt_zero, mul_zero] using hcont.tendsto 0))

end TauCeti.StarPositiveFunctional
