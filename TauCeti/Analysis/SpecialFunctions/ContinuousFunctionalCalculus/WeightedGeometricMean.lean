/-
Copyright (c) 2026 The Tau Ceti contributors and the QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, QICLean contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic

/-!
# Congruence, exchange, and inversion for the weighted geometric mean

The square roots in the definition can be transported through an invertible congruence by
introducing the unitary factor of the polar decomposition. Applying this congruence with
the inverse square root of the first argument reduces exchange to the scalar exponent laws.

## Main results

* `TauCeti.wgm_star_left_conjugate`: equivariance under invertible congruence.
* `TauCeti.wgm_exchange`: exchanging the arguments complements the weight.
* `TauCeti.wgm_ringInverse`: the inverse of the mean is the mean of the inverses.

## References

* B. Simon, *Loewner's theorem on monotone matrix functions*, Springer, 2019, Theorem 37.7.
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

omit [PartialOrder A] [StarOrderedRing A] [IsSemitopologicalRing A] [T2Space A] in
private theorem cfc_unitary_mul_mul_star [ContinuousMap.UniqueHom ℝ A] (u : unitary A)
    (hu : Continuous fun x : A => (u : A) * x * star (u : A)) (f : ℝ → ℝ) (a : A) :
    cfc f ((u : A) * a * star (u : A)) = u * cfc f a * star (u : A) := by
  let e := Unitary.conjStarAlgAut ℝ A u
  change cfc f (e a) = e (cfc f a)
  by_cases ha : IsSelfAdjoint a
  · by_cases hf : ContinuousOn f (spectrum ℝ a)
    · exact (StarAlgHomClass.map_cfc (S := ℝ) e f a hf hu ha (ha.map e)).symm
    · have hspec : spectrum ℝ (e a) = spectrum ℝ a :=
        Unitary.spectrum_star_right_conjugate
      have hfe : ¬ ContinuousOn f (spectrum ℝ (e a)) := by rwa [hspec]
      rw [cfc_apply_of_not_continuousOn _ hfe, cfc_apply_of_not_continuousOn _ hf, map_zero]
  · have hea : ¬ IsSelfAdjoint (e a) := fun h => ha (by simpa using h.map e.symm)
    rw [cfc_apply_of_not_predicate _ ha, cfc_apply_of_not_predicate _ hea, map_zero]

omit [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [IsSemitopologicalRing A] [T2Space A] in
private theorem isStrictlyPositive_star_left_conjugate_iff {a x : A} (hx : IsUnit x) :
    IsStrictlyPositive (star x * a * x) ↔ IsStrictlyPositive a := by
  simp only [IsStrictlyPositive.iff_of_unital, hx.star_left_conjugate_nonneg_iff,
    hx.mul_right_iff, hx.star.mul_left_iff]

/-- For a nonnegative second argument the weighted mean is the congruence by `sqrt a` of a
real power. -/
theorem wgm_eq_sqrt_mul_rpow_mul_sqrt (t : ℝ) {a b : A} (hb : 0 ≤ b) :
    wgm t a b = sqrt a * ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) ^ t * sqrt a := by
  have hs : IsSelfAdjoint ((sqrt a)⁻¹ʳ) := (sqrt_nonneg a).isSelfAdjoint.ringInverse
  have hc : 0 ≤ (sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ := by
    simpa only [hs.star_eq] using star_left_conjugate_nonneg hb (sqrt a)⁻¹ʳ
  rw [wgm_def, opMean_eq_sqrt_mul_mul, rpow_eq_cfc_real hc]

open scoped NNReal in
omit [IsSemitopologicalRing A] [T2Space A] in
private theorem wgm_of_not_isUnit [SeparatelyContinuousMul A]
    {a : A} (ha : ¬ IsUnit a) (hp : 0 ≤ a)
    (b : A) (t : ℝ) : wgm t a b = (0 : ℝ) ^ t • a := by
  have hzero : conjSqrt (0 : A) b = 0 := by
    simp only [conjSqrt_apply, sqrt_zero, zero_mul]
  rw [wgm_def, opMean_def, inverse_non_unit _ ha, hzero, cfc_apply_zero,
    conjSqrt_apply, ← Algebra.commutes, ← Algebra.smul_def, Algebra.smul_mul_assoc,
    sqrt_eq_nnrpow, ← nnrpow_add (by norm_num) (by norm_num),
    show (1 / 2 : ℝ≥0) + 1 / 2 = 1 by norm_num, nnrpow_one _ hp]

private theorem exists_unitary_mul_sqrt_conjugate {a x : A} (hx : IsUnit x)
    (ha : IsStrictlyPositive a) :
    ∃ u : unitary A, (u : A) * sqrt (star x * a * x) = sqrt a * x := by
  let S := sqrt a
  have hS : IsUnit S := ha.sqrt.isUnit
  have hSa : S * S = a := sqrt_mul_sqrt_self _ ha.nonneg
  have hSs : star S = S := ha.sqrt.isSelfAdjoint.star_eq
  let y : Aˣ := (hS.mul hx).unit
  have hy : (y : A) = S * x := (hS.mul hx).unit_spec
  have hy' : star (y : A) * (y : A) = star x * a * x := by
    rw [hy, star_mul, hSs, mul_assoc (star x) S, ← mul_assoc S, hSa, mul_assoc]
  refine ⟨y.polarUnitary, ?_⟩
  rw [← hy', ← hy]
  exact y.polarUnitary_mul_sqrt_star_mul

/-- An invertible congruence commutes with the weighted geometric mean. The statement also
covers singular first arguments and the junk values of the functional calculus. -/
theorem wgm_star_left_conjugate (t : ℝ) {x : A} (hx : IsUnit x) (a b : A) :
    wgm t (star x * a * x) (star x * b * x) = star x * wgm t a b * x := by
  set S := sqrt a
  set T := sqrt (star x * a * x)
  by_cases ha : IsStrictlyPositive a
  · have hS : IsUnit S := ha.sqrt.isUnit
    have hc := (isStrictlyPositive_star_left_conjugate_iff (a := a) hx).2 ha
    have hT : IsUnit T := hc.sqrt.isUnit
    have hSs : star S = S := (sqrt_nonneg _).isSelfAdjoint.star_eq
    have hTs : star T = T := (sqrt_nonneg _).isSelfAdjoint.star_eq
    obtain ⟨u, hpolar⟩ := exists_unitary_mul_sqrt_conjugate hx ha
    change (u : A) * T = S * x at hpolar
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
    simp only [wgm_def, opMean_eq_sqrt_mul_mul]
    change T * cfc _ (T⁻¹ʳ * (star x * b * x) * T⁻¹ʳ) * T =
      star x * (S * cfc _ (S⁻¹ʳ * b * S⁻¹ʳ) * S) * x
    rw [hwhite, show star (u : A) * (S⁻¹ʳ * b * S⁻¹ʳ) * (u : A) =
      (↑(star u) : A) * (S⁻¹ʳ * b * S⁻¹ʳ) * star (↑(star u) : A) by simp]
    rw [cfc_unitary_mul_mul_star (star u)
      ((continuous_mul_const _).comp (continuous_const_mul _))]
    simp only [Unitary.coe_star, star_star]
    calc
      _ = (T * star (u : A)) * cfc (fun r : ℝ => r ^ t) (S⁻¹ʳ * b * S⁻¹ʳ) * ((u : A) * T) :=
        by simp only [mul_assoc]
      _ = _ := by simp only [hpolar, hpolarStar, mul_assoc]
  · have hc : ¬ IsStrictlyPositive (star x * a * x) :=
      mt (isStrictlyPositive_star_left_conjugate_iff hx).1 ha
    by_cases ha₀ : 0 ≤ a
    · have hc₀ := star_left_conjugate_nonneg ha₀ x
      rw [wgm_of_not_isUnit (fun h => hc ⟨hc₀, h⟩) hc₀ _ _,
        wgm_of_not_isUnit (fun h => ha ⟨ha₀, h⟩) ha₀ _ _]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    · have hc₀ : ¬ 0 ≤ star x * a * x := mt hx.star_left_conjugate_nonneg_iff.1 ha₀
      rw [wgm_of_not_nonneg _ hc₀, wgm_of_not_nonneg _ ha₀, mul_zero, zero_mul]

/-- Exchanging two strictly positive arguments complements the weight. -/
theorem wgm_exchange (t : ℝ) {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : wgm t a b = wgm (1 - t) b a := by
  let S := (sqrt a)⁻¹ʳ
  have hS : IsUnit S := ha.sqrt.isUnit.ringInverse
  have hs : star S = S := ha.sqrt.ringInverse.isSelfAdjoint.star_eq
  have hSa : star S * a * S = 1 := by
    rw [hs, ← sqrt_mul_sqrt_self a ha.nonneg, ← mul_assoc S,
      inverse_mul_cancel _ ha.sqrt.isUnit, one_mul, mul_inverse_cancel _ ha.sqrt.isUnit]
  let c := star S * b * S
  have hc : IsStrictlyPositive c := (isStrictlyPositive_star_left_conjugate_iff hS).2 hb
  have hmodel : wgm t 1 c = wgm (1 - t) c 1 := by
    rw [one_wgm, ← rpow_eq_cfc_real hc.nonneg,
      wgm_eq_sqrt_mul_rpow_mul_sqrt _ zero_le_one, mul_one, sqrt_eq_rpow,
      inverse_rpow _ _ hc, ← rpow_add hc.isUnit,
      rpow_rpow _ _ _ hc, ← rpow_add hc.isUnit, ← rpow_add hc.isUnit]
    congr 1
    ring
  have h1 := wgm_star_left_conjugate t hS a b
  have h2 := wgm_star_left_conjugate (1 - t) hS b a
  rw [hSa] at h1 h2
  change wgm t 1 c = _ at h1
  change wgm (1 - t) c 1 = _ at h2
  rw [hmodel, h2] at h1
  exact (hS.star.mul_right_inj.mp (hS.mul_left_inj.mp h1)).symm

/-- The totalized inverse of the weighted geometric mean equals the mean of the inverses.
The second argument can be singular. -/
theorem wgm_ringInverse (t : ℝ) (a : A) {b : A} (hb : 0 ≤ b) :
    (wgm t a b)⁻¹ʳ = wgm t a⁻¹ʳ b⁻¹ʳ := by
  by_cases ha : IsStrictlyPositive a
  · by_cases hbu : IsUnit b
    · have hbp : IsStrictlyPositive b := ⟨hb, hbu⟩
      have hS := ha.sqrt.isUnit
      have hC : IsStrictlyPositive ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) := by
        have := (isStrictlyPositive_star_left_conjugate_iff (a := b) hS.ringInverse).2 hbp
        simpa only [ha.sqrt.ringInverse.isSelfAdjoint.star_eq] using this
      set S := sqrt a
      set c := S⁻¹ʳ * b * S⁻¹ʳ
      have hc : c⁻¹ʳ = S * b⁻¹ʳ * S := by
        rw [show c = S⁻¹ʳ * b * S⁻¹ʳ from rfl, Ring.inverse_mul (.inr hS.ringInverse),
          Ring.inverse_mul (.inl hS.ringInverse), inverse_inverse hS, mul_assoc]
      have hpow : (c⁻¹ʳ) ^ t = (c ^ t)⁻¹ʳ := by
        rw [inverse_rpow c t hC]
        obtain ⟨v, hv⟩ := hC.isUnit
        rw [← hv, Ring.inverse_invertible, invOf_units]
        exact (rpow_neg v t (hv ▸ hC.nonneg)).symm
      rw [wgm_eq_sqrt_mul_rpow_mul_sqrt t hbp.nonneg,
        wgm_eq_sqrt_mul_rpow_mul_sqrt t hbp.ringInverse.nonneg, sqrt_ringInverse,
        inverse_inverse hS]
      change (S * c ^ t * S)⁻¹ʳ = S⁻¹ʳ * (S * b⁻¹ʳ * S) ^ t * S⁻¹ʳ
      rw [← hc, hpow, Ring.inverse_mul (.inr hS), Ring.inverse_mul (.inl hS), mul_assoc]
    rw [inverse_non_unit _ hbu]
    by_cases ht : t = 0
    · subst t
      rw [wgm_zero ha.nonneg hb.isSelfAdjoint,
        wgm_zero ha.ringInverse.nonneg (show IsSelfAdjoint (0 : A) by simp)]
    rw [wgm_zero_right ht, wgm_eq_sqrt_mul_rpow_mul_sqrt t hb]
    apply inverse_non_unit
    have hu := ha.sqrt.isUnit
    have hc : ¬ IsUnit ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) := by
      rwa [hu.ringInverse.mul_right_iff, hu.ringInverse.mul_left_iff]
    have hcn : 0 ≤ (sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ := by
      simpa only [ha.sqrt.ringInverse.isSelfAdjoint.star_eq] using
        star_left_conjugate_nonneg hb (sqrt a)⁻¹ʳ
    rwa [hu.mul_right_iff, hu.mul_left_iff, isUnit_rpow_iff _ t ht hcn]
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

end TauCeti
