/-
Copyright (c) 2026 The Tau Ceti contributors and the QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, QICLean contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Identities and order bounds for the weighted geometric mean

Equivariance under invertible congruences and the exchange of the arguments are the cases
`f = (· ^ t)` of `TauCeti.opMean_star_left_conjugate` and `TauCeti.opMean_swap`.

For `t ∈ [0, 1]` the weighted geometric mean `a #ₜ b` lies between the weighted harmonic and the
weighted arithmetic means,

`((1 - t) • a⁻¹ + t • b⁻¹)⁻¹ ≤ a #ₜ b ≤ (1 - t) • a + t • b`,

and for `0 < t < 1` either bound is attained only when `a = b`. Both bounds are operator means
(`TauCeti.opMean_const_add_mul`, `TauCeti.opMean_inv_const_add_mul_inv`), so they follow from
the scalar weighted arithmetic–geometric mean inequality `x ^ t ≤ (1 - t) + t * x`, applied at
`x` and at `x⁻¹`, through the functional calculus of `√a⁻¹ * b * √a⁻¹`. In the equality cases
the scalar inequality is strict away from `x = 1`, so this element has spectrum `{1}`, hence is
`1`, and `b = a`.

## Main results

* `TauCeti.wgm_star_left_conjugate`: equivariance under invertible congruence.
* `TauCeti.wgm_symm`: exchanging the arguments complements the weight.
* `TauCeti.wgm_wgm`: `a #ₜ (a #ₛ b) = a #_(s t) b`.
* `TauCeti.wgm_ringInverse_ringInverse`: the mean of the inverses is the inverse of the mean.
* `TauCeti.wgm_le_one_sub_smul_add_smul`: the geometric mean is at most the arithmetic mean.
* `TauCeti.ringInverse_one_sub_smul_ringInverse_add_smul_ringInverse_le_wgm`: the harmonic mean
  is at most the geometric mean.
* `TauCeti.wgm_eq_one_sub_smul_add_smul_iff`,
  `TauCeti.ringInverse_one_sub_smul_ringInverse_add_smul_ringInverse_eq_wgm_iff`: the equality
  cases.

## References

* B. Simon, *Loewner's theorem on monotone matrix functions*, Springer, 2019, Theorem 37.7.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, p. 87, for the
  scalar weighted arithmetic–geometric mean inequality lifted here.
-/

public section

open CFC Ring

namespace TauCeti

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [IsSemitopologicalRing A] [T2Space A]

/-- For a nonnegative second argument the weighted mean is the congruence by `sqrt a` of a
real power. -/
theorem wgm_eq_sqrt_mul_rpow_mul_sqrt (t : ℝ) {a b : A} (hb : 0 ≤ b) :
    wgm t a b = sqrt a * ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) ^ t * sqrt a := by
  rw [wgm_def, opMean_def, ← rpow_eq_cfc_real (conjSqrt_nonneg a⁻¹ʳ hb),
    conjSqrt_apply (c := a), conjSqrt_apply (c := a⁻¹ʳ), sqrt_ringInverse]

/-- An invertible congruence commutes with the weighted geometric mean. The statement also
covers singular first arguments and the junk values of the functional calculus. -/
theorem wgm_star_left_conjugate (t : ℝ) {x : A} (hx : IsUnit x) (a b : A) :
    wgm t (star x * a * x) (star x * b * x) = star x * wgm t a b * x := by
  simp only [wgm_def, opMean_star_left_conjugate _ hx]

/-- Exchanging two strictly positive arguments complements the weight. -/
theorem wgm_symm (t : ℝ) {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : wgm t a b = wgm (1 - t) b a := by
  rw [wgm_def, wgm_def, opMean_swap _ hb ha]
  refine opMean_congr_of_isStrictlyPositive (fun x hx ↦ ?_) hb ha
  have hx : 0 < x := hx
  rw [Real.inv_rpow hx.le, Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]

/-- Weighted geometric means with the same first argument compose by multiplying the weights:
`a #ₜ (a #ₛ b) = a #_(s t) b` for strictly positive `a` and `b` and all real `s` and `t`. -/
theorem wgm_wgm (s t : ℝ) {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    wgm t a (wgm s a b) = wgm (s * t) a b := by
  have hs := spectrum_conjSqrt_ringInverse_subset_Ioi ha hb
  have hcomp := cfc_comp' (fun x : ℝ ↦ x ^ t) (fun x : ℝ ↦ x ^ s) (conjSqrt a⁻¹ʳ b)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (Real.continuousAt_rpow_const _ t
        (.inl (Real.rpow_pos_of_pos (hs hx) s).ne')).continuousWithinAt)
    (fun x hx ↦ (Real.continuousAt_rpow_const x s (.inl (ne_of_gt (hs hx)))).continuousWithinAt)
    (isStrictlyPositive_conjSqrt_ringInverse ha hb).isSelfAdjoint
  rw [wgm_def s, opMean_def, wgm_def, opMean_def, conjSqrt_ringInverse_conjSqrt a _ ha, ← hcomp,
    ← opMean_def, wgm_def]
  exact opMean_congr_of_isStrictlyPositive (fun x hx ↦ (Real.rpow_mul (le_of_lt hx) s t).symm) ha hb

/-- The weighted geometric mean of the totalized inverses equals the inverse of the mean.
The second argument can be singular. -/
theorem wgm_ringInverse_ringInverse (t : ℝ) (a : A) {b : A} (hb : 0 ≤ b) :
    wgm t a⁻¹ʳ b⁻¹ʳ = (wgm t a b)⁻¹ʳ := by
  symm
  by_cases ha : IsStrictlyPositive a
  · by_cases hbu : IsUnit b
    · have hbp : IsStrictlyPositive b := ⟨hb, hbu⟩
      set c := conjSqrt a⁻¹ʳ b with hc_def
      have hC : IsStrictlyPositive c := isStrictlyPositive_conjSqrt_ringInverse ha hbp
      have hc : c⁻¹ʳ = conjSqrt a b⁻¹ʳ := ringInverse_conjSqrt_ringInverse b ha
      have hpow : (c⁻¹ʳ) ^ t = (c ^ t)⁻¹ʳ := by
        rw [inverse_rpow c t hC]
        obtain ⟨v, hv⟩ := hC.isUnit
        rw [← hv, Ring.inverse_invertible, invOf_units]
        exact (rpow_neg v t (hv ▸ hC.nonneg)).symm
      simp only [wgm_def, opMean_def, ringInverse_conjSqrt _ _ ha, inverse_inverse ha.isUnit,
        ← hc_def]
      rw [← hc, ← rpow_eq_cfc_real hC.nonneg, ← rpow_eq_cfc_real hC.ringInverse.nonneg, hpow]
    rw [inverse_non_unit _ hbu]
    by_cases ht : t = 0
    · subst t
      rw [wgm_zero ha.nonneg hb.isSelfAdjoint,
        wgm_zero ha.ringInverse.nonneg (show IsSelfAdjoint (0 : A) by simp)]
    rw [wgm_zero_right ht, wgm_def, opMean_def,
      ← rpow_eq_cfc_real (conjSqrt_nonneg a⁻¹ʳ hb), conjSqrt_apply (c := a)]
    apply inverse_non_unit
    have hu := ha.sqrt.isUnit
    rwa [hu.mul_right_iff, hu.mul_left_iff, isUnit_rpow_iff _ t ht (conjSqrt_nonneg a⁻¹ʳ hb),
      conjSqrt_apply, sqrt_ringInverse, hu.ringInverse.mul_right_iff, hu.ringInverse.mul_left_iff]
  · by_cases hau : IsUnit a
    · have hna : ¬ 0 ≤ a := fun h => ha ⟨h, hau⟩
      have hnai : ¬ 0 ≤ a⁻¹ʳ := mt (ringInverse_nonneg_iff_nonneg_of_isUnit hau).1 hna
      rw [wgm_of_not_nonneg _ hna, inverse_zero, wgm_of_not_nonneg _ hnai]
    rw [inverse_non_unit _ hau, zero_wgm]
    by_cases ha₀ : 0 ≤ a
    · rw [wgm_of_not_isUnit hau ha₀]
      by_cases ht : t = 0
      · simp [ht, inverse_non_unit _ hau]
      · simp [Real.zero_rpow ht]
    · rw [wgm_of_not_nonneg _ ha₀, inverse_zero]

/-- The **weighted geometric mean is at most the weighted arithmetic mean**: for nonnegative `a`,
`b` and `t ∈ [0, 1]`, `a #ₜ b ≤ (1 - t) • a + t • b`. -/
theorem wgm_le_one_sub_smul_add_smul {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {a b : A} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : wgm t a b ≤ (1 - t) • a + t • b := by
  by_cases hu : IsUnit a
  · rw [← opMean_const_add_mul (1 - t) t ⟨ha, hu⟩ hb.isSelfAdjoint, wgm_def]
    refine opMean_le_opMean (fun x hx ↦ ?_) (Real.continuous_rpow_const ht₀).continuousOn
      (by fun_prop) hb
    simpa using Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht₁) ht₀ zero_le_one hx
      (by ring)
  -- for a singular `a` the mean is `0 ^ t • a`
  rw [wgm_of_not_isUnit hu ha]
  rcases ht₀.eq_or_lt with rfl | ht
  · simp
  · rw [Real.zero_rpow ht.ne', zero_smul]
    exact add_nonneg (CFC.smul_nonneg (sub_nonneg.2 ht₁) ha) (CFC.smul_nonneg ht₀ hb)

/-- The scalar weighted arithmetic–geometric mean inequality at `x⁻¹`, in the form
`(x ^ t)⁻¹ ≤ (1 - t) + t * x⁻¹` used for the harmonic kernel. -/
private theorem inv_rpow_le_one_sub_add_mul_inv {t x : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hx : 0 < x) : (x ^ t)⁻¹ ≤ 1 - t + t * x⁻¹ := by
  simpa [Real.inv_rpow hx.le] using Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht₁) ht₀
    zero_le_one (inv_nonneg.2 hx.le) (by ring)

/-- The weighted harmonic kernel `x ↦ ((1 - t) + t * x⁻¹)⁻¹` is continuous on `(0, ∞)`. -/
private theorem continuousOn_inv_one_sub_add_mul_inv {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ContinuousOn (fun x : ℝ ↦ (1 - t + t * x⁻¹)⁻¹) (Set.Ioi 0) :=
  (continuousOn_const.add (continuousOn_const.mul (continuousOn_inv₀.mono
    fun _ hx ↦ (Set.mem_Ioi.1 hx).ne'))).inv₀
    fun _ hx ↦ ((inv_pos.2 (Real.rpow_pos_of_pos hx t)).trans_le
      (inv_rpow_le_one_sub_add_mul_inv ht₀ ht₁ hx)).ne'

/-- The **weighted harmonic mean is at most the weighted geometric mean**: for strictly positive
`a`, `b` and `t ∈ [0, 1]`, `((1 - t) • a⁻¹ + t • b⁻¹)⁻¹ ≤ a #ₜ b`. -/
theorem ringInverse_one_sub_smul_ringInverse_add_smul_ringInverse_le_wgm {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    ((1 - t) • a⁻¹ʳ + t • b⁻¹ʳ)⁻¹ʳ ≤ wgm t a b := by
  rw [← opMean_inv_const_add_mul_inv (sub_nonneg.2 ht₁) ht₀ ha hb, wgm_def]
  exact opMean_le_opMean_of_isStrictlyPositive (fun x hx ↦ inv_le_of_inv_le₀
    (Real.rpow_pos_of_pos hx t) (inv_rpow_le_one_sub_add_mul_inv ht₀ ht₁ hx))
    (continuousOn_inv_one_sub_add_mul_inv ht₀ ht₁)
    (Real.continuous_rpow_const ht₀).continuousOn ha hb

/-- **Equality in the geometric–arithmetic mean inequality**: for `0 < t < 1`, a strictly
positive `a` and a nonnegative `b`, `a #ₜ b = (1 - t) • a + t • b` iff `a = b`. -/
theorem wgm_eq_one_sub_smul_add_smul_iff {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) {a b : A}
    (ha : IsStrictlyPositive a) (hb : 0 ≤ b) : wgm t a b = (1 - t) • a + t • b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hX : 0 ≤ conjSqrt a⁻¹ʳ b := conjSqrt_nonneg _ hb
    rw [← opMean_const_add_mul (1 - t) t ha hb.isSelfAdjoint, wgm_def,
      opMean_eq_opMean_iff (Real.continuous_rpow_const ht₀.le).continuousOn (by fun_prop) ha
        hb.isSelfAdjoint] at h
    -- the scalar inequality `x ^ t ≤ 1 - t + t * x` is strict away from `x = 1`
    have hsub : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ {1} := fun x hx ↦
      ((Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (sub_pos.2 ht₁) ht₀ zero_le_one
        (spectrum_nonneg_of_nonneg hX hx) (by ring)).1 (by simpa using h hx)).symm
    exact eq_of_spectrum_conjSqrt_ringInverse_subset_one hsub ha hb.isSelfAdjoint
  · rw [← h, wgm_self t ha, ← add_smul, sub_add_cancel, one_smul]

/-- **Equality in the harmonic–geometric mean inequality**: for `0 < t < 1` and strictly
positive `a`, `b`, `((1 - t) • a⁻¹ + t • b⁻¹)⁻¹ = a #ₜ b` iff `a = b`. -/
theorem ringInverse_one_sub_smul_ringInverse_add_smul_ringInverse_eq_wgm_iff {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : ((1 - t) • a⁻¹ʳ + t • b⁻¹ʳ)⁻¹ʳ = wgm t a b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpos := spectrum_conjSqrt_ringInverse_subset_Ioi ha hb
    rw [← opMean_inv_const_add_mul_inv (sub_nonneg.2 ht₁.le) ht₀.le ha hb, wgm_def,
      opMean_eq_opMean_iff ((continuousOn_inv_one_sub_add_mul_inv ht₀.le ht₁.le).mono hpos)
        (Real.continuous_rpow_const ht₀.le).continuousOn ha hb.isSelfAdjoint] at h
    -- equality at `x` is equality in the arithmetic–geometric inequality at `x⁻¹`
    have hsub : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ {1} := fun x hx ↦ by
      have hx₀ : 0 < x := hpos hx
      have hx' : x⁻¹ ^ t = 1 - t + t * x⁻¹ := by
        rw [Real.inv_rpow hx₀.le, ← inv_inv (1 - t + t * x⁻¹)]
        exact congrArg (·⁻¹) (h hx).symm
      exact (inv_eq_one.1 ((Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (sub_pos.2 ht₁) ht₀
        zero_le_one (inv_nonneg.2 hx₀.le) (by ring)).1 (by simpa using hx')).symm)
    exact eq_of_spectrum_conjSqrt_ringInverse_subset_one hsub ha hb.isSelfAdjoint
  · rw [← h, wgm_self t ha, ← add_smul, sub_add_cancel, one_smul, inverse_inverse ha.isUnit]

end TauCeti
