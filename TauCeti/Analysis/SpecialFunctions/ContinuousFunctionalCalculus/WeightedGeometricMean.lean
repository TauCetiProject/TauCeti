/-
Copyright (c) 2026 The Tau Ceti contributors and the QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, QICLean contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Identities and order bounds for the weighted geometric mean

The square roots in the definition can be transported through an invertible congruence by
introducing the unitary factor of the polar decomposition. Applying this congruence with
the inverse square root of the first argument reduces exchange to the scalar exponent laws.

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
* The congruence and exchange arguments adapt the proof of `geomMean_star_conj` and
  `geomMean_comm` from AxiomMath/AreaLaw2D at `7768136b2e90d736e5de25a6d857b2ea4fdea7b2`,
  `AreaLawForMathlib/Analysis/Matrix/WeightedGeometricMean.lean`. That file credits QICLean at
  `5f76b263e3a1c418645102d90f7bef6b92f04cf3`.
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
  set S := sqrt a with hS_def
  set T := sqrt (star x * a * x) with hT_def
  by_cases ha : IsStrictlyPositive a
  · have hS : IsUnit S := ha.sqrt.isUnit
    have hc := hx.isStrictlyPositive_star_left_conjugate_iff.2 ha
    have hT : IsUnit T := hc.sqrt.isUnit
    have hSs : star S = S := (sqrt_nonneg _).isSelfAdjoint.star_eq
    have hTs : star T = T := (sqrt_nonneg _).isSelfAdjoint.star_eq
    obtain ⟨u, hpolar⟩ := hx.exists_unitary_mul_sqrt_star_left_conjugate ha
    rw [← hS_def, ← hT_def] at hpolar
    have hxu : x * T⁻¹ʳ = S⁻¹ʳ * (u : A) := by
      rw [← inverse_mul_cancel_left S x hS, mul_assoc S⁻¹ʳ, ← hpolar,
        mul_inverse_cancel_right _ _ hT]
    have hxuStar : T⁻¹ʳ * star x = star (u : A) * S⁻¹ʳ := by
      simpa only [star_mul, ← inverse_star, hTs, hSs] using congrArg star hxu
    have hwhite : T⁻¹ʳ * (star x * b * x) * T⁻¹ʳ =
        star (u : A) * (S⁻¹ʳ * b * S⁻¹ʳ) * (u : A) := by
      calc
        _ = (T⁻¹ʳ * star x) * b * (x * T⁻¹ʳ) := by simp only [mul_assoc]
        _ = _ := by simp only [hxu, hxuStar, mul_assoc]
    have hpolarStar : T * star (u : A) = star x * S := by
      simpa only [star_mul, hSs, hTs] using congrArg star hpolar
    simp only [wgm_def, opMean_eq_sqrt_mul_mul, ← hS_def, ← hT_def, hwhite]
    let e := Unitary.conjStarAlgAut ℝ A (star u)
    rw [← Unitary.conjStarAlgAut_star_apply (S := ℝ) u]
    have he : Continuous (fun z : A => e z) := by
      simpa only [e, Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
        (continuous_mul_const (u : A)).comp (continuous_const_mul (star (u : A)))
    rw [cfc_eq_cfc_transfer (p := IsSelfAdjoint) (q := IsSelfAdjoint) e he
      (fun _ => (e.injective.isSelfAdjoint_apply_iff e).symm) (fun r : ℝ => r ^ t) (e _),
      e.symm_apply_apply]
    simp only [e, Unitary.conjStarAlgAut_star_apply]
    calc
      _ = (T * star (u : A)) * cfc (fun r : ℝ => r ^ t) (S⁻¹ʳ * b * S⁻¹ʳ) * ((u : A) * T) :=
        by simp only [mul_assoc]
      _ = _ := by simp only [hpolar, hpolarStar, mul_assoc]
  · have hc : ¬ IsStrictlyPositive (star x * a * x) :=
      mt hx.isStrictlyPositive_star_left_conjugate_iff.1 ha
    by_cases ha₀ : 0 ≤ a
    · have hc₀ := star_left_conjugate_nonneg ha₀ x
      rw [wgm_of_not_isUnit (fun h => hc ⟨hc₀, h⟩) hc₀ _ _,
        wgm_of_not_isUnit (fun h => ha ⟨ha₀, h⟩) ha₀ _ _]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    · have hc₀ : ¬ 0 ≤ star x * a * x := mt hx.star_left_conjugate_nonneg_iff.1 ha₀
      rw [wgm_of_not_nonneg _ hc₀, wgm_of_not_nonneg _ ha₀, mul_zero, zero_mul]

/-- Exchanging two strictly positive arguments complements the weight. -/
theorem wgm_symm (t : ℝ) {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : wgm t a b = wgm (1 - t) b a := by
  let S := (sqrt a)⁻¹ʳ
  have hS : IsUnit S := ha.sqrt.isUnit.ringInverse
  have hs : star S = S := ha.sqrt.ringInverse.isSelfAdjoint.star_eq
  have hSa : star S * a * S = 1 := by
    simpa only [hs, S, conjSqrt_apply, sqrt_ringInverse] using conjSqrt_ringInverse_self a ha
  set c := star S * b * S with hc_def
  have hc : IsStrictlyPositive c := hS.isStrictlyPositive_star_left_conjugate_iff.2 hb
  have hmodel : wgm t 1 c = wgm (1 - t) c 1 := by
    rw [one_wgm, ← rpow_eq_cfc_real hc.nonneg,
      wgm_eq_sqrt_mul_rpow_mul_sqrt _ zero_le_one, mul_one, sqrt_eq_rpow,
      inverse_rpow _ _ hc, ← rpow_add hc.isUnit,
      rpow_rpow _ _ _ hc, ← rpow_add hc.isUnit, ← rpow_add hc.isUnit]
    congr 1
    ring
  have h1 := wgm_star_left_conjugate t hS a b
  have h2 := wgm_star_left_conjugate (1 - t) hS b a
  rw [hSa, ← hc_def] at h1 h2
  rw [hmodel, h2] at h1
  exact (hS.star.mul_right_inj.mp (hS.mul_left_inj.mp h1)).symm

/-- The weighted geometric mean of the totalized inverses equals the inverse of the mean.
The second argument can be singular. -/
theorem wgm_ringInverse_ringInverse (t : ℝ) (a : A) {b : A} (hb : 0 ≤ b) :
    wgm t a⁻¹ʳ b⁻¹ʳ = (wgm t a b)⁻¹ʳ := by
  symm
  by_cases ha : IsStrictlyPositive a
  · by_cases hbu : IsUnit b
    · have hbp : IsStrictlyPositive b := ⟨hb, hbu⟩
      set c := conjSqrt a⁻¹ʳ b with hc_def
      have hC : IsStrictlyPositive c :=
        (isStrictlyPositive_conjSqrt_iff _ _ ha.ringInverse).2 hbp
      have hc : c⁻¹ʳ = conjSqrt a b⁻¹ʳ := by
        simpa only [← hc_def, inverse_inverse ha.isUnit] using
          ringInverse_conjSqrt a⁻¹ʳ b ha.ringInverse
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
  have hX : IsStrictlyPositive (conjSqrt a⁻¹ʳ b) :=
    (isStrictlyPositive_conjSqrt_iff _ _ ha.ringInverse).2 hb
  have hpos : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ Set.Ioi 0 := fun _ hx ↦ hX.spectrum_pos hx
  rw [← opMean_inv_const_add_mul_inv (sub_nonneg.2 ht₁) ht₀ ha hb, wgm_def, opMean_def,
    opMean_def]
  exact conjSqrt_le_conjSqrt (cfc_mono (fun _ hx ↦ inv_le_of_inv_le₀
    (Real.rpow_pos_of_pos (hpos hx) t) (inv_rpow_le_one_sub_add_mul_inv ht₀ ht₁ (hpos hx)))
    ((continuousOn_inv_one_sub_add_mul_inv ht₀ ht₁).mono hpos)
    (Real.continuous_rpow_const ht₀).continuousOn)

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
    rw [← conjSqrt_conjSqrt_ringInverse a b ha,
      CFC.eq_one_of_spectrum_subset_one _ hsub hX.isSelfAdjoint, conjSqrt_one a ha.nonneg]
  · rw [← h, wgm_self t ha, ← add_smul, sub_add_cancel, one_smul]

/-- **Equality in the harmonic–geometric mean inequality**: for `0 < t < 1` and strictly
positive `a`, `b`, `((1 - t) • a⁻¹ + t • b⁻¹)⁻¹ = a #ₜ b` iff `a = b`. -/
theorem ringInverse_one_sub_smul_ringInverse_add_smul_ringInverse_eq_wgm_iff {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : ((1 - t) • a⁻¹ʳ + t • b⁻¹ʳ)⁻¹ʳ = wgm t a b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hX : IsStrictlyPositive (conjSqrt a⁻¹ʳ b) :=
      (isStrictlyPositive_conjSqrt_iff _ _ ha.ringInverse).2 hb
    have hpos : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ Set.Ioi 0 := fun _ hx ↦ hX.spectrum_pos hx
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
    rw [← conjSqrt_conjSqrt_ringInverse a b ha,
      CFC.eq_one_of_spectrum_subset_one _ hsub hX.isSelfAdjoint, conjSqrt_one a ha.nonneg]
  · rw [← h, wgm_self t ha, ← add_smul, sub_add_cancel, one_smul, inverse_inverse ha.isUnit]

end TauCeti
