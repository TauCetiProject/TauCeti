/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Arithmetic

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Polynomial.HermiteInterpolation
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Transcendental.Baker.Padic.FrequencySeparation
import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz

/-!
# Core extrapolation and contradiction for Baker's p-adic theorem

This file formalizes the inductive extrapolation argument and final Hermite-interpolation
contradiction of Baker's theorem over `p`-adic complete normed fields (Baker, Chapter 2,
Lemmas 4, 5, and §5, in the `p`-adic setting of Brumer).

For any number field `K`, there exists a constant `C ≥ 1` depending only on `K` such that, for any
finite type `ι`, elements `αK : Option ι → K`, `βK : ι → K`, and `βK₀ : K`, a nonzero natural
number `δ : ℕ`, and `G : ℝ` with `(δ : ℝ) ≤ G` such that the scaled values `(δ : K) * αK o`,
`(δ : K) * βK i`, and `(δ : K) * βK₀` are integral over `ℤ` (`IsIntegral ℤ`) of house at most `G`,
embedded via `ι₀ : K →+* L₀` into a complete normed `ℚ_[p]`-algebra field `L₀` so that
`ι₀ (αK o) = NormedSpace.exp (ℓ o)`, `ι₀ (βK i) = β i`, and `ι₀ βK₀ = β₀` (with
`‖β₀‖, ‖β i‖ ≤ B` for `B ≥ 1`), `ℕ`-linearly independent points `ℓ : Option ι → L₀` satisfying
`0 ≤ lmin ≤ ‖ℓ o‖` and `‖ℓ o‖ * r₀ ≤ amiceRadius p 0` for some `r₀ > 1`, and parameters `L : ℕ`,
`h ≥ 1`, `Kmax`, and sequences `S, R` satisfying the combinatorial counting bound, initial and
halving bounds (`S 0 ≤ h ^ 2`, `R 0 ≤ h`, `2 * S (J + 1) ≤ S J` for `J < Kmax`), extrapolation
bounds, and final bound, the relation `ℓ none = β₀ + ∑ i, β i * ℓ (some i)` leads to a
contradiction:

1. Siegel's lemma (`TauCeti.Baker.exists_auxiliaryCoefficients`) supplies nonzero integral
   coefficients `P` of bounded house for which `A_m(l) = 0` (where `A_m(l)` denotes
   `TauCeti.Baker.auxiliaryValue`) on the initial grid `m₀, m i ≤ h ^ 2`, `1 ≤ l ≤ h`.
2. Induction on `J ≤ Kmax` shows `A_m(l) = 0` for `m₀ + ∑ i, m i ≤ S J` and `1 ≤ l ≤ R J`:
   the nonarchimedean Schwarz lemma
   (`PowerSeries.norm_ofScalarsSum_le_of_ofScalarsSum_iterate_derivative_eq_zero`) bounds the
   diagonal series value `(∏ i, ℓ (some i) ^ m i) * ι₀ (A_m(l))` at a new integer
   `1 ≤ l ≤ R (J + 1)` against Liouville's inequality
   (`NumberField.one_le_house_pow_mul_norm_of_normedAlgebra`).
3. At `J = Kmax`, every coefficient of the zeroth diagonal series `f₀` is exponentially small,
   while ultrametric Hermite interpolation
   (`Polynomial.exists_iterate_derivative_eval_eq_ite_of_isUltrametricDist`) at the separated
   frequencies (`LinearIndependent.inv_pow_le_norm_sub_sum_nsmul`) extracts a nonzero entry
   `ι₀ (P t₀)`, contradicting Liouville's inequality.

## Main results

* `TauCeti.Baker.exists_one_le_forall_ne_add_sum_mul`: existence of a constant `C ≥ 1` depending
  only on a number field `K` such that, for any finite type `ι` and parameters satisfying the
  counting, initial and halving, extrapolation, and final inequalities, the linear relation
  `ℓ none = β₀ + ∑ i, β i * ℓ (some i)` cannot hold.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2,
  Lemmas 4, 5, and §5 (Lemmas 6 and 7 enter via the imported frequency-separation and
  Hermite-interpolation modules).
* A. Brumer, *On the units of algebraic number fields*, Mathematika 14 (1967), 121–124.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Core.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit
  `65cdef5722194f07709ab40ff46eede531f52f5d`, Apache 2.0), whose interface and statement for `core`
  this independent formalization follows (generalized to arbitrary complete normed
  `ℚ_[p]`-algebra fields).
-/

public section

open Finset Module NumberField Polynomial
open scoped Nat PowerSeries

namespace TauCeti.Baker

section Helpers

private theorem norm_coeff_diagSeries_mul_pow_le {p : ℕ} [Fact p.Prime] {L₀ : Type*}
    [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] {K : Type*} [CommRing K]
    {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} {r₀ B : ℝ}
    (hr₀ : 1 ≤ r₀) (hB : 1 ≤ B) (hℓr₀ : ∀ o, ‖ℓ o‖ * r₀ ≤ amiceRadius p 0) {β : ι → L₀}
    {β₀ : L₀} (hβ₀B : ‖β₀‖ ≤ B) (hβB : ∀ i, ‖β i‖ ≤ B) {L : ℕ}
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} (hP : ∀ t, IsIntegral ℤ (P t))
    {m₀ : ℕ} {m : ι → ℕ} {S' : ℕ} (hm : m₀ + ∑ i, m i ≤ S') (n : ℕ) :
    ‖PowerSeries.coeff n (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P)‖ * r₀ ^ n ≤
      B ^ S' * r₀ ^ L := by
  classical
  have : IsUltrametricDist L₀ := .of_normedAlgebra ℚ_[p]
  have hψ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      ‖∑ o : Option ι, (t.2 o : ℕ) • ℓ o‖ * r₀ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
    simpa only [amiceRadius_def, Nat.cast_zero, pow_zero, mul_one, one_div] using
      IsUltrametricDist.norm_sum_mul_le_of_forall_le (s := univ) (zero_le_one.trans hr₀)
        (amiceRadius_pos 0).le fun o _ ↦
          (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_nsmul_le (ℓ o) (t.2 o : ℕ))
            (zero_le_one.trans hr₀)).trans (hℓr₀ o)
  have ha (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : ‖(t.2 none : L₀) * β₀‖ ≤ B := by
    rw [← nsmul_eq_mul]
    exact (IsUltrametricDist.norm_nsmul_le _ _).trans hβ₀B
  have hc (t : Fin (L + 1) × (Option ι → Fin (L + 1))) (i : ι) :
      ‖((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)‖ ≤ B := by
    have hℓ1 : ‖ℓ (some i)‖ ≤ 1 :=
      ((le_mul_of_one_le_right (norm_nonneg _) hr₀).trans (hℓr₀ (some i))).trans
        (amiceRadius_lt_one 0).le
    have hsum : ‖(t.2 (some i) : L₀) + (t.2 none : L₀) * β i‖ ≤ B := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (IsUltrametricDist.norm_natCast_le_one _ _).trans hB
      · rw [← nsmul_eq_mul]
        exact (IsUltrametricDist.norm_nsmul_le _ _).trans (hβB i)
    calc ‖((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)‖
        ≤ ‖(t.2 (some i) : L₀) + (t.2 none : L₀) * β i‖ * ‖ℓ (some i)‖ := norm_mul_le _ _
      _ ≤ B * 1 := mul_le_mul hsum hℓ1 (norm_nonneg _) (zero_le_one.trans hB)
      _ = B := mul_one B
  have hD (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      (C (ι₀ (P t)) * X ^ (t.1 : ℕ)).natDegree ≤ L :=
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ t.1.isLt)
  have hQ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) (j : ℕ) :
      ‖(C (ι₀ (P t)) * X ^ (t.1 : ℕ)).coeff j‖ ≤ 1 := by
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        ((hP t).map ι₀.toIntAlgHom)
    · simp
  have hmain := norm_coeff_diagonalAuxiliarySeries_mul_pow_le (p := p) hr₀ hB zero_le_one
    hψ ha hc hD hQ m₀ m n
  rw [diagonalAuxiliarySeriesOfLinearForm_eq]
  refine hmain.trans ?_
  rw [mul_one]
  gcongr

private theorem map_eq_sum_coeff_mul_factorial_mul_coeff {L₀ : Type*} [CommRing L₀]
    [Algebra ℚ L₀] {K : Type*} [Semiring K] {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀)
    {ℓ : Option ι → L₀} (β : ι → L₀) (β₀ : L₀) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) (W : L₀[X])
    (t₀ : Fin (L + 1) × (Option ι → Fin (L + 1)))
    (hW : ∀ e : Option ι → Fin (L + 1), ∀ d < L + 1,
      (derivative^[d] W).eval (∑ o, (e o : ℕ) • ℓ o) = if e = t₀.2 ∧ d = t₀.1 then 1 else 0) :
    ι₀ (P t₀) =
      ∑ s ∈ range (W.natDegree + 1), W.coeff s * ((s ! : L₀) *
        PowerSeries.coeff s (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ 0 0 P)) := by
  classical
  let Q (e : Option ι → Fin (L + 1)) : L₀[X] := ∑ d : Fin (L + 1), C (ι₀ (P (d, e))) * X ^ (d : ℕ)
  have hQdeg (e) : (Q e).natDegree ≤ L := natDegree_sum_le_of_forall_le _ _ fun d _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ d.isLt)
  rw [diagonalAuxiliarySeriesOfLinearForm_zero_orders_eq_sum ι₀ ℓ β β₀ P]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [PowerSeries.sum_range_coeff_mul_factorial_mul_coeff_coe_mul_rescale_exp]
  symm
  rw [Finset.sum_eq_single t₀.2]
  · have hQcoeff : (Q t₀.2).coeff t₀.1 = ι₀ (P t₀) := by simp [Q, coeff_X_pow, Fin.val_inj]
    rw [Finset.sum_eq_single (t₀.1 : ℕ)]
    · rw [hQcoeff, hW t₀.2 t₀.1 t₀.1.isLt]; simp
    · intro d hd hdt
      have hd' : d < L + 1 := lt_of_lt_of_le (mem_range.mp hd) (Nat.succ_le_succ (hQdeg t₀.2))
      rw [hW t₀.2 d hd', ite_eq_right_iff.mpr fun h ↦ absurd h.2 hdt, mul_zero]
    · intro ht₀
      have hlt : (Q t₀.2).natDegree < t₀.1 :=
        not_le.mp (Nat.lt_succ_iff.not.mp (mem_range.not.mp ht₀))
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  · intro e _ het
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd' : d < L + 1 := lt_of_lt_of_le (mem_range.mp hd) (Nat.succ_le_succ (hQdeg e))
    rw [hW e d hd', ite_eq_right_iff.mpr fun h ↦ absurd h.1 het, mul_zero]
  · exact fun h ↦ absurd (mem_univ _) h

section Complete

variable {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀] [Algebra ℚ L₀]
  [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] [IsUltrametricDist L₀] [CharZero L₀]

private theorem exists_finset_ofScalarsSum_iterate_derivative_diagSeries_eq_zero {K : Type*}
    [CommSemiring K] {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) {m₀ : ℕ} {m : ι → ℕ} {S' S R : ℕ}
    (hmS : m₀ + ∑ i, m i + S' ≤ S)
    (ih : ∀ m₀' : ℕ, ∀ m' : ι → ℕ, m₀' + ∑ i, m' i ≤ S → ∀ l ∈ Icc 1 R,
      auxiliaryValue αK βK βK₀ L m₀' m' l P = 0) :
    ∃ A : Finset L₀, A.card = R ∧ (∀ a ∈ A, ‖a‖ ≤ 1) ∧
      ∀ a ∈ A, ∀ j < S', FormalMultilinearSeries.ofScalarsSum (E := L₀)
        (fun n ↦ PowerSeries.coeff n ((PowerSeries.derivative (R := L₀))^[j]
          (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P))) a = 0 := by
  classical
  refine ⟨(Icc 1 R).image (Nat.cast : ℕ → L₀), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]
  · rintro _ ha
    obtain ⟨l', -, rfl⟩ := mem_image.mp ha
    exact IsUltrametricDist.norm_natCast_le_one L₀ l'
  · rintro _ ha j hj
    obtain ⟨l', hl', rfl⟩ := mem_image.mp ha
    exact ofScalarsSum_iterate_derivative_diagonalAuxiliarySeriesOfLinearForm_eq_zero
      ι₀ hℓ hα hβ hβ₀ hrel (m₀ := m₀) (m := m) (j := j) fun m₀' m' _ _ hm' ↦
        ih m₀' m' (by omega) l' hl'

private theorem forall_auxiliaryValue_eq_zero_of_two_mul_le {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ}
    (hδG : (δ : ℝ) ≤ G) (hαint : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
    (hβint : ∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G)
    (hβ₀int : IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G)
    {r₀ B lmin H_P : ℝ} (hr₀ : 1 < r₀) (hB : 1 ≤ B) (hℓr₀ : ∀ o, ‖ℓ o‖ * r₀ ≤ amiceRadius p 0)
    (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0)
    (hβ₀B : ‖β₀‖ ≤ B) (hβB : ∀ i, ‖β i‖ ≤ B) (hlmin : 0 ≤ lmin) (hℓmin : ∀ o, lmin ≤ ‖ℓ o‖)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K)
    (hP : ∀ t, house (P t : K) ≤ H_P) {S S' R R' : ℕ} (h2S : 2 * S' ≤ S)
    (h3 : B ^ S' * r₀ ^ L * (((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (R' : ℝ) ^ L *
      (2 * L * G) ^ S' * G ^ ((Fintype.card ι + 1) * L * R')) ^ Module.finrank ℚ K <
      lmin ^ S' * r₀ ^ (R * S'))
    (ih : ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S → ∀ l ∈ Icc 1 R,
      auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0) :
    ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S' → ∀ l ∈ Icc 1 R',
      auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0 := by
  classical
  have hlmin1 : lmin ≤ 1 := (hℓmin none).trans ((hℓ none).le.trans (amiceRadius_lt_one 0).le)
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  have hH_P : 0 ≤ H_P := (house_nonneg _).trans (hP ⟨0, fun _ ↦ 0⟩)
  intro m₀ m hm l hl
  by_contra hne
  -- 1. Nonarchimedean Schwarz upper bound on the diagonal series value
  obtain ⟨A, hAcard, hA1, hvan⟩ := exists_finset_ofScalarsSum_iterate_derivative_diagSeries_eq_zero
    ι₀ hℓ hα hβ hβ₀ hrel (fun t ↦ (P t : K)) (m₀ := m₀) (m := m) (S' := S') (by omega) ih
  have hschwarz := PowerSeries.norm_ofScalarsSum_le_of_ofScalarsSum_iterate_derivative_eq_zero hr₀
    (norm_coeff_diagSeries_mul_pow_le ι₀ hr₀.le hB hℓr₀ hβ₀B hβB
      (fun t ↦ RingOfIntegers.isIntegral_coe (P t)) hm) A hA1 S' hvan
    (IsUltrametricDist.norm_natCast_le_one L₀ l)
  rw [ofScalarsSum_diagonalAuxiliarySeriesOfLinearForm_natCast ι₀ hℓ hα hβ hβ₀
    (fun t ↦ (P t : K)) m₀ m l, hAcard, norm_mul] at hschwarz
  -- 2. Liouville lower bound for the nonzero algebraic number `A_m(l)`
  set M := ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (R' : ℝ) ^ L *
    (2 * L * G) ^ S' * G ^ ((Fintype.card ι + 1) * L * R')
  have hhouse : house ((δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
      auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K))) ≤ M :=
    house_pow_mul_auxiliaryValue_le_of_le hL hδG (fun o ↦ (hαint o).2) (fun i ↦ (hβint i).2)
      hβ₀int.2 hP hm hl
  have hint := isIntegral_pow_mul_auxiliaryValue (fun o ↦ (hαint o).1)
    (fun i ↦ (hβint i).1) hβ₀int.1 (fun t ↦ RingOfIntegers.isIntegral_coe (P t)) m₀ m l
  have hliou := one_le_house_pow_mul_norm_of_normedAlgebra p
    (c := (δ : ℤ) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l))
    (pow_ne_zero _ (mod_cast hδ)) hne (by simpa using hint) (by simpa using hhouse) ι₀
  have hprod : lmin ^ S' ≤ ‖∏ i : ι, ℓ (some i) ^ m i‖ := by
    rw [norm_prod]
    refine (pow_le_pow_of_le_one hlmin hlmin1 (by omega : ∑ i, m i ≤ S')).trans ?_
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ ↦ pow_nonneg hlmin _) fun i _ ↦
      (pow_le_pow_left₀ hlmin (hℓmin (some i)) _).trans_eq (norm_pow _ _).symm
  -- 3. Final comparison contradicting `h3`
  have hcomb : lmin ^ S' ≤ M ^ Module.finrank ℚ K * (B ^ S' * r₀ ^ L * (r₀ ^ (R * S'))⁻¹) := calc
    lmin ^ S' ≤ ‖∏ i : ι, ℓ (some i) ^ m i‖ * (M ^ Module.finrank ℚ K *
        ‖ι₀ (auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)))‖) := by
        simpa using mul_le_mul hprod hliou zero_le_one (norm_nonneg _)
      _ = M ^ Module.finrank ℚ K * _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hschwarz (by positivity)
  exact not_le_of_gt h3 <| (le_div_iff₀ (pow_pos (zero_lt_one.trans hr₀) _)).mp
    (hcomb.trans_eq (by rw [← div_eq_mul_inv]; ring))

private theorem norm_map_le_of_norm_coeff_diagSeries_le {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) (β : ι → L₀) (β₀ : L₀) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K)
    (t₀ : Fin (L + 1) × (Option ι → Fin (L + 1))) {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ} (hδG : (δ : ℝ) ≤ G)
    (hli : LinearIndependent ℕ ℓ) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o))
    (hαint : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G) {C₀ : ℝ}
    (hcoeff : ∀ s : ℕ,
      ‖PowerSeries.coeff s (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ 0 0 P)‖ ≤ C₀) :
    ‖ι₀ (P t₀)‖ ≤ (p : ℝ) ^ L *
      (2 * G ^ ((Fintype.card ι + 1) * L)) ^ (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) *
      C₀ := by
  classical
  -- 1. Construct the ultrametric Hermite interpolation polynomial `W` at `(t₀.2, t₀.1)`.
  let ψ (e : Option ι → Fin (L + 1)) : L₀ := ∑ o, (e o : ℕ) • ℓ o
  let ϱ : ℝ := ((2 * G ^ ((Fintype.card ι + 1) * L)) ^ Module.finrank ℚ K)⁻¹
  have hG1 : 1 ≤ G := (Nat.one_le_cast_iff_ne_zero.mpr hδ).trans hδG
  have hbase : (1 : ℝ) ≤ 2 * G ^ ((Fintype.card ι + 1) * L) := by
    have := one_le_pow₀ (n := (Fintype.card ι + 1) * L) hG1
    linarith
  have hϱ0 : 0 < ϱ := inv_pos.mpr (pow_pos (by linarith) _)
  have hϱ1 : ϱ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hbase)
  have hsep : ∀ e₁ e₂ : Option ι → Fin (L + 1), e₁ ≠ e₂ → ϱ ≤ ‖ψ e₁ - ψ e₂‖ := fun e₁ e₂ he ↦ by
    simpa [ϱ, ψ, Fintype.card_option] using hli.inv_pow_le_norm_sub_sum_nsmul
      hℓ ι₀ hα hδ hδG (fun o ↦ (hαint o).1) (fun o ↦ (hαint o).2) he
  obtain ⟨W, hW, hWcoeff⟩ := Polynomial.exists_iterate_derivative_eval_eq_ite_of_isUltrametricDist ψ
    (fun e ↦ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun o _ ↦
      ((IsUltrametricDist.norm_nsmul_le _ _).trans_lt (hℓ o)).le.trans (amiceRadius_lt_one 0).le)
    hϱ0 hϱ1 hsep (L + 1) t₀.2 t₀.1.isLt
  -- 2. Apply the ultrametric maximum-term bound to `∑ s, W.coeff s * (s ! * coeff s f₀)`.
  rw [map_eq_sum_coeff_mul_factorial_mul_coeff ι₀ β β₀ P W t₀ hW]
  obtain ⟨s, -, hs⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ fun s ↦ W.coeff s * ((s ! : L₀) * PowerSeries.coeff s _)
  have hcardW : Fintype.card (Option ι → Fin (L + 1)) * (L + 1) =
      (L + 1) ^ (Fintype.card ι + 2) := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    ring
  have hfacL : ‖((t₀.1.val ! : ℕ) : L₀)⁻¹‖ ≤ (p : ℝ) ^ L :=
    (norm_inv_factorial_le_pow p t₀.1.val).trans <|
      pow_le_pow_right₀ one_lt_natCast_p.le (Nat.le_of_lt_succ t₀.1.isLt)
  have hWs : ‖W.coeff s‖ ≤ (p : ℝ) ^ L *
      (2 * G ^ ((Fintype.card ι + 1) * L)) ^
        (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) :=
    (hWcoeff s).trans <| by
      dsimp only [ϱ]
      rw [hcardW, inv_pow, inv_inv, ← pow_mul]
      exact mul_le_mul_of_nonneg_right hfacL (by positivity)
  refine hs.trans ?_
  simp only [norm_mul]
  have hns := IsUltrametricDist.norm_natCast_le_one L₀ (s !)
  have hcs := hcoeff s
  calc ‖W.coeff s‖ * (‖(s ! : L₀)‖ * ‖PowerSeries.coeff s _‖)
      ≤ ((p : ℝ) ^ L * (2 * G ^ ((Fintype.card ι + 1) * L)) ^
          (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2))) * (1 * C₀) := by gcongr
    _ = _ := by rw [one_mul]

private theorem false_of_forall_auxiliaryValue_eq_zero {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} (hli : LinearIndependent ℕ ℓ)
    {αK : Option ι → K} (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ}
    (hδG : (δ : ℝ) ≤ G) (hαint : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
    {r₀ H_P : ℝ} (hr₀ : 1 < r₀) (hℓr₀ : ∀ o, ‖ℓ o‖ * r₀ ≤ amiceRadius p 0)
    (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K) (hP0 : P ≠ 0)
    (hP : ∀ t, house (P t : K) ≤ H_P) {S_end R_end : ℕ}
    (hend : ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S_end → ∀ l ∈ Icc 1 R_end,
      auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0)
    (h4 : H_P ^ Module.finrank ℚ K * (p : ℝ) ^ L *
      (2 * G ^ ((Fintype.card ι + 1) * L)) ^ (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) *
      r₀ ^ L < r₀ ^ (R_end * S_end)) :
    False := by
  classical
  obtain ⟨A, hAcard, hA1, hvan⟩ :=
    exists_finset_ofScalarsSum_iterate_derivative_diagSeries_eq_zero ι₀ hℓ hα hβ hβ₀ hrel
      (fun t ↦ (P t : K)) (by simp : 0 + ∑ _ : ι, (0 : ℕ) + S_end ≤ S_end) hend
  have hzero :=
    (diagonalAuxiliarySeriesOfLinearForm_zero_orders ι₀ ℓ β β₀ (fun t ↦ (P t : K))).symm
  have hcoeff (s : ℕ) :
      ‖PowerSeries.coeff s
        (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ 0 0 fun t ↦ (P t : K))‖ ≤
        r₀ ^ L * (r₀ ^ (R_end * S_end))⁻¹ := by
    have hM := norm_coeff_diagSeries_mul_pow_le (p := p) (B := 1) (β := 0) (β₀ := 0)
      ι₀ hr₀.le le_rfl hℓr₀ (by simp) (fun _ ↦ by simp) (fun t ↦ (P t).property)
      (m₀ := 0) (m := 0) (S' := 0) (by simp)
    have hM' (n : ℕ) :
        ‖PowerSeries.coeff n
          (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ 0 0 fun t ↦ (P t : K))‖ * r₀ ^ n ≤
          1 ^ 0 * r₀ ^ L :=
      (congrArg (fun f ↦ ‖PowerSeries.coeff n f‖ * r₀ ^ n) hzero).symm.trans_le (hM n)
    simpa [hAcard] using PowerSeries.norm_coeff_le_of_ofScalarsSum_iterate_derivative_eq_zero hr₀
      hM' A hA1 S_end hvan s
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hP0
  have hnorm_P := norm_map_le_of_norm_coeff_diagSeries_le (p := p) ι₀ hℓ β β₀ (fun t ↦ (P t : K))
    t₀ hδ hδG hli hα hαint hcoeff
  have hliou := one_le_house_pow_mul_norm_of_normedAlgebra p (c := (1 : ℤ)) one_ne_zero
    ((RingOfIntegers.coe_ne_zero_iff).mpr ht₀)
    (by simpa using RingOfIntegers.isIntegral_coe (P t₀)) (by simpa using hP t₀) ι₀
  have hH_P : 0 ≤ H_P := (house_nonneg _).trans (hP t₀)
  have h1le := hliou.trans (mul_le_mul_of_nonneg_left hnorm_P (pow_nonneg hH_P _))
  have hrpos : 0 < r₀ ^ (R_end * S_end) := pow_pos (zero_lt_one.trans hr₀) _
  have h4' : H_P ^ Module.finrank ℚ K * ((p : ℝ) ^ L *
      (2 * G ^ ((Fintype.card ι + 1) * L)) ^ (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) *
      (r₀ ^ L * (r₀ ^ (R_end * S_end))⁻¹)) < 1 := by
    simp only [← mul_assoc]
    rwa [← div_eq_mul_inv, div_lt_one hrpos]
  exact not_le_of_gt h4' h1le

end Complete

end Helpers

universe u

/-- **Core extrapolation and contradiction for Baker's `p`-adic theorem.**
For any number field `K`, there exists a constant `C ≥ 1` depending only on `K` such that, for any
finite type `ι`, elements `αK : Option ι → K`, `βK : ι → K`, and `βK₀ : K`, a nonzero natural
number `δ : ℕ`, and `G : ℝ` with `(δ : ℝ) ≤ G` such that the scaled values `(δ : K) * αK o`,
`(δ : K) * βK i`, and `(δ : K) * βK₀` are integral over `ℤ` (`IsIntegral ℤ`) of house at most `G`,
embedded via `ι₀ : K →+* L₀` into a complete normed `ℚ_[p]`-algebra field `L₀` so that
`ι₀ (αK o) = NormedSpace.exp (ℓ o)`, `ι₀ (βK i) = β i`, and `ι₀ βK₀ = β₀` (with
`‖β₀‖, ‖β i‖ ≤ B` for `B ≥ 1`), `ℕ`-linearly independent points `ℓ : Option ι → L₀` satisfying
`0 ≤ lmin ≤ ‖ℓ o‖` and `‖ℓ o‖ * r₀ ≤ amiceRadius p 0` for some `r₀ > 1`, and parameters `L : ℕ`,
`h ≥ 1`, `Kmax`, `S`, `R` satisfying the counting, initial and halving, extrapolation, and final
bounds, the linear relation `ℓ none = β₀ + ∑ i, β i * ℓ (some i)` is impossible. -/
theorem exists_one_le_forall_ne_add_sum_mul (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι : Type u} [Fintype ι] {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
        [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] (ι₀ : K →+* L₀)
        {ℓ : Option ι → L₀},
        LinearIndependent ℕ ℓ →
        ∀ {αK : Option ι → K}, (∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) →
        ∀ {βK : ι → K} {β : ι → L₀}, (∀ i, ι₀ (βK i) = β i) →
        ∀ {βK₀ : K} {β₀ : L₀}, ι₀ βK₀ = β₀ →
        ∀ {δ : ℕ}, δ ≠ 0 → ∀ {G : ℝ}, (δ : ℝ) ≤ G →
        (∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G) →
        (∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G) →
        (IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G) →
        ∀ {r₀ B lmin : ℝ}, 1 < r₀ → 1 ≤ B →
        (∀ o, ‖ℓ o‖ * r₀ ≤ amiceRadius p 0) → ‖β₀‖ ≤ B → (∀ i, ‖β i‖ ≤ B) →
        0 ≤ lmin → (∀ o, lmin ≤ ‖ℓ o‖) →
        ∀ {L h Kmax : ℕ} {S R : ℕ → ℕ},
          IsExtrapolationParameters (Fintype.card ι) (Module.finrank ℚ K) p r₀ B G C lmin
            L h Kmax S R →
        ℓ none ≠ β₀ + ∑ i, β i * ℓ (some i) := by
  classical
  obtain ⟨C, hC₁, haux⟩ := exists_auxiliaryCoefficients K
  refine ⟨C, hC₁, fun {ι} _ {p} _ {L₀} _ _ _ ι₀ {ℓ} hli {αK} hα {βK} {β} hβ {βK₀} {β₀} hβ₀ {δ} hδ
      {G} hδG hαint hβint hβ₀int {r₀ B lmin} hr₀ hB hℓr₀ hβ₀B hβB hlmin hℓmin {L h Kmax} {S R}
      hparams hrel ↦ ?_⟩
  have : IsUltrametricDist L₀ := .of_normedAlgebra ℚ_[p]
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  let : Algebra ℚ L₀ := DivisionRing.toRatAlgebra
  obtain ⟨P, hP0, hPhouse, hPvan⟩ :=
    haux αK βK βK₀ hδ hδG hαint hβint hβ₀int hparams.one_le_h hparams.counting
  have hL : 1 ≤ L := hparams.one_le_L
  have hℓ (o : Option ι) : ‖ℓ o‖ < amiceRadius p 0 :=
    (norm_nonneg (ℓ o)).eq_or_lt.elim (fun h0 ↦ lt_of_eq_of_lt h0.symm (amiceRadius_pos 0))
      fun hpos ↦ (lt_mul_of_one_lt_right hpos hr₀).trans_le (hℓr₀ o)
  have hind (J : ℕ) (hJ : J ≤ Kmax) :
      ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S J → ∀ l ∈ Icc 1 (R J),
        auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0 := by
    induction J with
    | zero =>
      intro m₀ m hm l hl
      obtain ⟨hl1, hlR⟩ := mem_Icc.mp hl
      have hmS := hm.trans hparams.initial_S
      exact hPvan m₀ (by omega) m (fun i ↦ by
        have := single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (mem_univ i)
        omega) l (mem_Icc.mpr ⟨hl1, hlR.trans hparams.initial_R⟩)
    | succ J ih =>
      exact forall_auxiliaryValue_eq_zero_of_two_mul_le ι₀ hα hβ hβ₀ hrel hδ hδG hαint hβint
        hβ₀int hr₀ hB hℓr₀ hℓ hβ₀B hβB hlmin hℓmin hL P hPhouse
        (hparams.halving J (Nat.lt_of_succ_le hJ))
        (hparams.extrap J (Nat.lt_of_succ_le hJ)) (ih (Nat.le_of_succ_le hJ))
  exact false_of_forall_auxiliaryValue_eq_zero ι₀ hli hα hβ hβ₀ hrel hδ hδG hαint hr₀ hℓr₀ hℓ P hP0
    hPhouse (hind Kmax le_rfl) hparams.final

end TauCeti.Baker
