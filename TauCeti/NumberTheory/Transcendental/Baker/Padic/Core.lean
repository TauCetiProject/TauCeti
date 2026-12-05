/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Arithmetic

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Polynomial.HermiteInterpolation
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Transcendental.Baker.Padic.FrequencySeparation
import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz

/-!
# Core extrapolation and contradiction for Baker's p-adic theorem

This file formalizes the inductive extrapolation argument and final Hermite-interpolation
contradiction of Baker's theorem over `p`-adic complete normed fields (Baker, Chapter 2,
Lemmas 4, 5, and §5, in the `p`-adic setting of Brumer).

Given number field data `(αK, βK, βK₀)` with denominator `δ ≠ 0` and house bound `G ≥ δ`,
embedded via `ι₀ : K →+* L₀` into a complete normed `ℚ_[p]`-algebra field `L₀` so that
`ι₀ (αK o) = NormedSpace.exp (ℓ o)`, `ι₀ (βK i) = β i`, and `ι₀ βK₀ = β₀` (with
`‖β₀‖, ‖β i‖ ≤ B` for `B ≥ 1`), `ℚ`-linearly independent points `ℓ : Option ι → L₀` satisfying
`0 ≤ lmin ≤ ‖ℓ o‖` and `‖ℓ o‖ * r₀ ≤ amiceRadius p 0` for some `r₀ > 1`, and parameters `L : ℕ`
and `h ≥ 1`, `Kmax`, and sequences `S, R` satisfying the combinatorial counting bound, extrapolation
bounds, and final bound, the relation `ℓ none = β₀ + ∑ i, β i * ℓ (some i)` leads to a
contradiction:

1. Siegel's lemma (`TauCeti.Baker.exists_auxiliaryCoefficients`) supplies nonzero integral
   coefficients `P` of bounded house for which `A_m(l) = 0` on the initial grid `m o ≤ h ^ 2`,
   `1 ≤ l ≤ h`.
2. Induction on `J ≤ Kmax` shows `A_m(l) = 0` for `m₀ + ∑ i, m i ≤ S J` and `1 ≤ l ≤ R J`:
   the nonarchimedean Schwarz lemma
   (`PowerSeries.norm_ofScalarsSum_le_of_ofScalarsSum_iterate_derivative_eq_zero`) bounds the
   value at a new integer `l ≤ R (J + 1)` against Liouville's inequality
   (`NumberField.one_le_house_pow_mul_norm_of_normedAlgebra`).
3. At `J = Kmax`, every coefficient of the zeroth diagonal series `f₀` is exponentially small,
   while ultrametric Hermite interpolation
   (`Polynomial.exists_iterate_derivative_eval_eq_ite_of_isUltrametricDist`) at the separated
   frequencies (`LinearIndependent.inv_pow_le_norm_sub_sum_nsmul`) extracts a nonzero entry
   `ι₀ (P t₀)`, contradicting Liouville's inequality.

## Main results

* `TauCeti.Baker.exists_siegelConstant_ne_add_sum_mul`: given the parameter inequalities, the
  linear relation `ℓ none = β₀ + ∑ i, β i * ℓ (some i)` cannot hold.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2,
  Lemmas 4–7 and §5.
* A. Brumer, *On the units of algebraic number fields*, Mathematika 14 (1967), 121–124.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Core.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit `65cdef5722`).
-/

public section

open Finset Module NumberField Polynomial
open scoped Nat PowerSeries

namespace TauCeti.Baker

section Helpers

private abbrev diagCoord {L₀ ι : Type*} [CommRing L₀] {L : ℕ} (ℓ : Option ι → L₀)
    (β : ι → L₀) (t : Fin (L + 1) × (Option ι → Fin (L + 1))) (i : ι) : L₀ :=
  ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)

private theorem ofScalarsSum_iterate_derivative_diagonalAuxiliarySeries_eq_zero {p : ℕ}
    [Fact p.Prime] {L₀ : Type*} [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀]
    [CompleteSpace L₀] {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) {m₀ : ℕ} {m : ι → ℕ} {j S R : ℕ}
    (hmj : m₀ + ∑ i, m i + j ≤ S)
    (hvan : ∀ m₀' : ℕ, ∀ m' : ι → ℕ, m₀' + ∑ i, m' i ≤ S → ∀ l ∈ Icc 1 R,
      auxiliaryValue αK βK βK₀ L m₀' m' l P = 0)
    {l : ℕ} (hl : l ∈ Icc 1 R) :
    FormalMultilinearSeries.ofScalarsSum (E := L₀)
      (fun n ↦ PowerSeries.coeff n ((PowerSeries.derivative (R := L₀))^[j]
        (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
          (fun t ↦ (t.2 none : L₀) * β₀) (diagCoord ℓ β)
          m₀ m (fun t ↦ C (ι₀ (P t)) * X ^ (t.1 : ℕ))))) (l : L₀) = 0 := by
  let ψ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : L₀ := ∑ o, (t.2 o : ℕ) • ℓ o
  let a (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : L₀ := (t.2 none : L₀) * β₀
  let Q (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : L₀[X] := C (ι₀ (P t)) * X ^ (t.1 : ℕ)
  obtain ⟨s, hsdeg, hssum⟩ := exists_iterate_derivative_diagonalAuxiliarySeries_eq_sum (ψ := ψ)
    (a := a) (c := diagCoord ℓ β) (fun t ↦ sum_nsmul_eq_mul_add_sum_mul hrel fun o ↦ (t.2 o : ℕ))
    Q m₀ m j
  rw [hssum, ← Fin.sum_univ_fun_getElem, FormalMultilinearSeries.ofScalars_sum_eq]
  have hterm : ∀ i : Fin s.length, i ∈ univ →
      HasSum (fun n ↦ PowerSeries.coeff n
        (diagonalAuxiliarySeries ψ a (diagCoord ℓ β) s[i.val].1 s[i.val].2 Q) *
        (l : L₀) ^ n) 0 := fun i _ ↦ by
    have hzero := hvan s[i.val].1 s[i.val].2 (le_of_eq_of_le (hsdeg _ (List.getElem_mem _)) hmj)
      l hl
    have hs := hasSum_coeff_diagonalAuxiliarySeries_of_ringHom ι₀ hℓ hα hβ hβ₀ P
      s[i.val].1 s[i.val].2 l
    rwa [hzero, map_zero, mul_zero] at hs
  simpa [map_sum, Finset.sum_mul] using (hasSum_sum hterm).tsum_eq

private theorem norm_coeff_diagonalAuxiliarySeries_P_mul_pow_le {p : ℕ} [Fact p.Prime] {L₀ : Type*}
    [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} {r₀ B : ℝ}
    (hr₀ : 1 ≤ r₀) (hB : 1 ≤ B) (hℓr₀ : ∀ o, ‖ℓ o‖ * r₀ ≤ amiceRadius p 0) {β : ι → L₀}
    {β₀ : L₀} (hβ₀B : ‖β₀‖ ≤ B) (hβB : ∀ i, ‖β i‖ ≤ B) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K) {m₀ : ℕ} {m : ι → ℕ} {S' : ℕ}
    (hm : m₀ + ∑ i, m i ≤ S') (n : ℕ) :
    ‖PowerSeries.coeff n (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
      (fun t ↦ (t.2 none : L₀) * β₀) (diagCoord ℓ β)
      m₀ m (fun t ↦ C (ι₀ (P t : K)) * X ^ (t.1 : ℕ)))‖ * r₀ ^ n ≤ B ^ S' * r₀ ^ L := by
  have : IsUltrametricDist L₀ := .of_normedAlgebra ℚ_[p]
  have hψ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      ‖∑ o : Option ι, (t.2 o : ℕ) • ℓ o‖ * r₀ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
    obtain ⟨o, -, ho⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (univ_nonempty : (univ : Finset (Option ι)).Nonempty) (fun o ↦ (t.2 o : ℕ) • ℓ o)
    have hnorm := ho.trans (IsUltrametricDist.norm_nsmul_le (ℓ o) (t.2 o : ℕ))
    simpa [amiceRadius_def] using
      (mul_le_mul_of_nonneg_right hnorm (zero_le_one.trans hr₀)).trans (hℓr₀ o)
  have ha (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : ‖(t.2 none : L₀) * β₀‖ ≤ B := by
    calc ‖(t.2 none : L₀) * β₀‖ ≤ ‖(t.2 none : L₀)‖ * ‖β₀‖ := norm_mul_le _ _
      _ ≤ 1 * B := mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ _) hβ₀B (norm_nonneg _)
          zero_le_one
      _ = B := one_mul B
  have hc (t : Fin (L + 1) × (Option ι → Fin (L + 1))) (i : ι) :
      ‖((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)‖ ≤ B := by
    have hℓ1 : ‖ℓ (some i)‖ ≤ 1 := by
      have h1 : ‖ℓ (some i)‖ ≤ amiceRadius p 0 :=
        (le_mul_of_one_le_right (norm_nonneg _) hr₀).trans (hℓr₀ (some i))
      exact h1.trans (amiceRadius_lt_one 0).le
    have hsum : ‖(t.2 (some i) : L₀) + (t.2 none : L₀) * β i‖ ≤ B := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (IsUltrametricDist.norm_natCast_le_one _ _).trans hB
      · exact (norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one _ _)
            (norm_nonneg _)).trans (by simpa using hβB i))
    calc ‖((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)‖
        ≤ ‖(t.2 (some i) : L₀) + (t.2 none : L₀) * β i‖ * ‖ℓ (some i)‖ := norm_mul_le _ _
      _ ≤ B * 1 := mul_le_mul hsum hℓ1 (norm_nonneg _) (zero_le_one.trans hB)
      _ = B := mul_one B
  have hD (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      (C (ι₀ (P t : K)) * X ^ (t.1 : ℕ)).natDegree ≤ L :=
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ t.1.isLt)
  have hQ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) (j : ℕ) :
      ‖(C (ι₀ (P t : K)) * X ^ (t.1 : ℕ)).coeff j‖ ≤ 1 := by
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        ((RingOfIntegers.isIntegral_coe (P t)).map ι₀.toIntAlgHom)
    · simp
  have hmain := norm_coeff_diagonalAuxiliarySeries_mul_pow_le (p := p) hr₀ hB zero_le_one
    hψ ha hc hD hQ m₀ m n
  refine hmain.trans ?_
  rw [mul_one]
  gcongr

private theorem diagAux_vanish_on_Icc {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K) {m₀ : ℕ} {m : ι → ℕ} {S' S R : ℕ}
    (hmS : m₀ + ∑ i, m i + S' ≤ S)
    (ih : ∀ m₀' : ℕ, ∀ m' : ι → ℕ, m₀' + ∑ i, m' i ≤ S → ∀ l ∈ Icc 1 R,
      auxiliaryValue αK βK βK₀ L m₀' m' l (fun t ↦ (P t : K)) = 0) :
    ∃ A : Finset L₀, A.card = R ∧ (∀ a ∈ A, ‖a‖ ≤ 1) ∧
      ∀ a ∈ A, ∀ j < S', FormalMultilinearSeries.ofScalarsSum (E := L₀)
        (fun n ↦ PowerSeries.coeff n ((PowerSeries.derivative (R := L₀))^[j]
          (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
            (fun t ↦ (t.2 none : L₀) * β₀) (diagCoord ℓ β)
            m₀ m (fun t ↦ C (ι₀ (P t : K)) * X ^ (t.1 : ℕ))))) a = 0 := by
  classical
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  refine ⟨(Icc 1 R).image (Nat.cast : ℕ → L₀), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]
  · rintro _ ha
    obtain ⟨l', -, rfl⟩ := mem_image.mp ha
    exact IsUltrametricDist.norm_natCast_le_one L₀ l'
  · rintro _ ha j hj
    obtain ⟨l', hl', rfl⟩ := mem_image.mp ha
    exact ofScalarsSum_iterate_derivative_diagonalAuxiliarySeries_eq_zero ι₀ hℓ hα hβ hβ₀ hrel
      (fun t ↦ (P t : K)) (by omega) ih hl'

private theorem extrapolation_house_bound {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ L : ℕ} {G H_P : ℝ}
    (hL : 1 ≤ L) (hδ : δ ≠ 0) (hδG : (δ : ℝ) ≤ G)
    (hα : ∀ o, house ((δ : K) * αK o) ≤ G) (hβ : ∀ i, house ((δ : K) * βK i) ≤ G)
    (hβ₀ : house ((δ : K) * βK₀) ≤ G) {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K}
    (hP : ∀ t, house (P t : K) ≤ H_P) {m₀ : ℕ} {m : ι → ℕ} {S' l R' : ℕ}
    (hm : m₀ + ∑ i, m i ≤ S') (hl : l ∈ Icc 1 R') :
    house ((δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
        auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K))) ≤
      ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (L + 1) * (R' : ℝ) ^ L * (2 * L * G) ^ S' *
        G ^ ((Fintype.card ι + 1) * L * R') := by
  obtain ⟨hl1, hlR'⟩ := mem_Icc.mp hl
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
  have hG1 : (1 : ℝ) ≤ G := (by exact_mod_cast Nat.pos_of_ne_zero hδ : (1 : ℝ) ≤ δ).trans hδG
  have h2LG : (1 : ℝ) ≤ 2 * L * G := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  refine (house_pow_mul_auxiliaryValue_le hδG hα hβ hβ₀ hP m₀ m hl1).trans ?_
  have hH_P : 0 ≤ H_P := (house_nonneg _).trans (hP ⟨0, fun _ ↦ 0⟩)
  have hmul : ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (l : ℝ) ^ L ≤
      ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (L + 1) * (R' : ℝ) ^ L := by
    have hlR : (l : ℝ) ^ L ≤ (R' : ℝ) ^ L := by gcongr
    calc ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (l : ℝ) ^ L
        = ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (1 * (l : ℝ) ^ L) := by rw [one_mul]
      _ ≤ ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (((L : ℝ) + 1) * (R' : ℝ) ^ L) := by
          gcongr
      _ = _ := by ring
  exact mul_le_mul (mul_le_mul hmul (pow_le_pow_right₀ h2LG hm) (by positivity) (by positivity))
    (pow_le_pow_right₀ hG1 (Nat.mul_le_mul_left _ hlR')) (by positivity) (by positivity)

private theorem extrapolation_step {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {K : Type*} [Field K]
    [NumberField K] {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    {αK : Option ι → K} (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K}
    {β : ι → L₀} (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ}
    (hδG : (δ : ℝ) ≤ G) (hαint : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
    (hβint : ∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G)
    (hβ₀int : IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G)
    {r₀ B lmin H_P : ℝ} (hr₀ : 1 < r₀) (hB : 1 ≤ B) (hℓr₀ : ∀ o, ‖ℓ o‖ * r₀ ≤ amiceRadius p 0)
    (hβ₀B : ‖β₀‖ ≤ B) (hβB : ∀ i, ‖β i‖ ≤ B) (hlmin : 0 ≤ lmin) (hℓmin : ∀ o, lmin ≤ ‖ℓ o‖)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K)
    (hP : ∀ t, house (P t : K) ≤ H_P) {S S' R R' : ℕ} (h2S : 2 * S' ≤ S)
    (h3 : B ^ S' * r₀ ^ L * (((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (L + 1) *
      (R' : ℝ) ^ L * (2 * L * G) ^ S' * G ^ ((Fintype.card ι + 1) * L * R')) ^
      Module.finrank ℚ K < lmin ^ S' * r₀ ^ (R * S'))
    (ih : ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S → ∀ l ∈ Icc 1 R,
      auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0) :
    ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S' → ∀ l ∈ Icc 1 R',
      auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0 := by
  classical
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  have hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0 := fun o ↦ by
    nlinarith [norm_nonneg (ℓ o), amiceRadius_pos (p := p) 0, hℓr₀ o]
  have hlmin1 : lmin ≤ 1 :=
    (hℓmin none).trans ((hℓ none).le.trans (amiceRadius_lt_one 0).le)
  intro m₀ m hm l hl
  by_contra hne
  obtain ⟨A, hAcard, hA1, hvan⟩ := diagAux_vanish_on_Icc ι₀ hℓ hα hβ hβ₀ hrel P
    (m₀ := m₀) (m := m) (S' := S') (by omega) ih
  have hschwarz := PowerSeries.norm_ofScalarsSum_le_of_ofScalarsSum_iterate_derivative_eq_zero hr₀
    (norm_coeff_diagonalAuxiliarySeries_P_mul_pow_le ι₀ hr₀.le hB hℓr₀ hβ₀B hβB P hm)
    A hA1 S' hvan (IsUltrametricDist.norm_natCast_le_one L₀ l)
  rw [ofScalarsSum_diagonalAuxiliarySeries_natCast ι₀ hℓ hα hβ hβ₀ (fun t ↦ (P t : K)) m₀ m l,
    hAcard, norm_mul] at hschwarz
  have hliou := one_le_house_pow_mul_norm_of_normedAlgebra p
    (c := (δ : ℤ) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l)) (pow_ne_zero _ (mod_cast hδ))
    hne (by
      simpa using isIntegral_pow_mul_auxiliaryValue (fun o ↦ (hαint o).1)
        (fun i ↦ (hβint i).1) hβ₀int.1 (fun t ↦ RingOfIntegers.isIntegral_coe (P t)) m₀ m l)
    (by
      simpa using extrapolation_house_bound hL hδ hδG (fun o ↦ (hαint o).2)
        (fun i ↦ (hβint i).2) hβ₀int.2 hP hm hl) ι₀
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  have hH_P : 0 ≤ H_P := (house_nonneg _).trans (hP ⟨0, fun _ ↦ 0⟩)
  have hprod : lmin ^ S' ≤ ‖∏ i : ι, ℓ (some i) ^ m i‖ := by
    rw [norm_prod]
    refine (pow_le_pow_of_le_one hlmin hlmin1 (by omega : ∑ i, m i ≤ S')).trans ?_
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ ↦ pow_nonneg hlmin _) fun i _ ↦
      (pow_le_pow_left₀ hlmin (hℓmin (some i)) _).trans_eq (norm_pow _ _).symm
  have hrpos : 0 < r₀ ^ (R * S') := pow_pos (zero_lt_one.trans hr₀) _
  have hcomb : lmin ^ S' ≤
      (((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (L + 1) * (R' : ℝ) ^ L *
        (2 * L * G) ^ S' * G ^ ((Fintype.card ι + 1) * L * R')) ^ Module.finrank ℚ K *
        (B ^ S' * r₀ ^ L * (r₀ ^ (R * S'))⁻¹) := calc
    lmin ^ S' ≤ ‖∏ i : ι, ℓ (some i) ^ m i‖ * 1 := by simpa using hprod
      _ ≤ ‖∏ i : ι, ℓ (some i) ^ m i‖ * (_ ^ Module.finrank ℚ K *
          ‖ι₀ (auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)))‖) :=
          mul_le_mul_of_nonneg_left hliou (norm_nonneg _)
      _ = _ ^ Module.finrank ℚ K * (‖∏ i : ι, ℓ (some i) ^ m i‖ *
          ‖ι₀ (auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)))‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hschwarz (by positivity)
  have hcontra := mul_le_mul_of_nonneg_right hcomb hrpos.le
  rw [mul_assoc _ _ (r₀ ^ (R * S')), mul_assoc _ (r₀ ^ (R * S'))⁻¹, inv_mul_cancel₀ hrpos.ne',
    mul_one, mul_comm (_ ^ Module.finrank ℚ K) (B ^ S' * r₀ ^ L)] at hcontra
  exact not_le_of_gt h3 hcontra

private theorem diagAux_zero_orders_eq_sum_poly {L₀ : Type*} [CommRing L₀] [Algebra ℚ L₀]
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (ι₀ : K →+* L₀)
    {ℓ : Option ι → L₀} {β : ι → L₀} {β₀ : L₀} {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K) :
    diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
        (fun t ↦ (t.2 none : L₀) * β₀) (diagCoord ℓ β)
        0 0 (fun t ↦ C (ι₀ (P t : K)) * X ^ (t.1 : ℕ)) =
      ∑ e : Option ι → Fin (L + 1),
        ((∑ d : Fin (L + 1), C (ι₀ (P (d, e) : K)) * X ^ (d : ℕ) : L₀[X]) : L₀⟦X⟧) *
          PowerSeries.rescale (∑ o, (e o : ℕ) • ℓ o) (PowerSeries.exp L₀) := by
  rw [diagonalAuxiliarySeries_zero_orders, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  ext n
  simp only [map_sum, coeff_coe]
  exact (map_sum (lcoeff L₀ n) _ univ).symm

private theorem hermite_extract_P_val {L₀ : Type*} [CommRing L₀] [Algebra ℚ L₀] {K : Type*}
    [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    (β : ι → L₀) (β₀ : L₀) {L : ℕ} (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K)
    (W : L₀[X]) (t₀ : Fin (L + 1) × (Option ι → Fin (L + 1)))
    (hW : ∀ e : Option ι → Fin (L + 1), ∀ d < L + 1,
      (derivative^[d] W).eval (∑ o, (e o : ℕ) • ℓ o) = if e = t₀.2 ∧ d = t₀.1 then 1 else 0) :
    ι₀ (P t₀ : K) =
      ∑ s ∈ range (W.natDegree + 1), W.coeff s * ((s ! : L₀) * PowerSeries.coeff s
        (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
          (fun t ↦ (t.2 none : L₀) * β₀) (diagCoord ℓ β)
          0 0 (fun t ↦ C (ι₀ (P t : K)) * X ^ (t.1 : ℕ)))) := by
  let ψ (e : Option ι → Fin (L + 1)) : L₀ := ∑ o, (e o : ℕ) • ℓ o
  let Q (e : Option ι → Fin (L + 1)) : L₀[X] :=
    ∑ d : Fin (L + 1), C (ι₀ (P (d, e) : K)) * X ^ (d : ℕ)
  rw [diagAux_zero_orders_eq_sum_poly ι₀ P]
  simp_rw [map_sum, Finset.mul_sum, PowerSeries.factorial_mul_coeff_coe_mul_rescale_exp]
  rw [Finset.sum_comm]
  have hterm (e : Option ι → Fin (L + 1)) :
      ∑ s ∈ range (W.natDegree + 1), W.coeff s * (expDerivFactor (ψ e) s (Q e)).eval 0 =
        ∑ d : Fin (L + 1),
          ι₀ (P (d, e) : K) * (if e = t₀.2 ∧ (d : ℕ) = (t₀.1 : ℕ) then 1 else 0) := by
    simp only [Q, map_sum, ← coe_evalRingHom, mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [coe_evalRingHom, ← smul_eq_C_mul, LinearMap.map_smul, eval_smul, smul_eq_mul]
    simp_rw [mul_left_comm (W.coeff _), ← mul_sum, sum_coeff_mul_eval_expDerivFactor_zero]
    dsimp only [ψ]
    rw [hW e d d.isLt]
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e]
  rw [← Fintype.sum_prod_type_right (f := fun t : Fin (L + 1) × (Option ι → Fin (L + 1)) ↦
    ι₀ (P t : K) * (if t.2 = t₀.2 ∧ (t.1 : ℕ) = (t₀.1 : ℕ) then (1 : L₀) else 0))]
  have heq (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      ι₀ (P t : K) * (if t.2 = t₀.2 ∧ (t.1 : ℕ) = (t₀.1 : ℕ) then (1 : L₀) else 0) =
        if t = t₀ then ι₀ (P t₀ : K) else 0 := by
    by_cases ht : t = t₀
    · subst ht; simp
    · have hneq : ¬ (t.2 = t₀.2 ∧ (t.1 : ℕ) = (t₀.1 : ℕ)) := fun ⟨h2, h1⟩ ↦
        ht (Prod.ext (Fin.ext h1) h2)
      simp [ht, hneq]
  simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private theorem norm_hermite_extract_P_le {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {K : Type*} [Field K]
    [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) (β : ι → L₀) (β₀ : L₀) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K)
    (t₀ : Fin (L + 1) × (Option ι → Fin (L + 1))) {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ} (hδG : (δ : ℝ) ≤ G)
    (hli : LinearIndependent ℚ ℓ) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o))
    (hαint : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G) {C₀ : ℝ}
    (hcoeff : ∀ s : ℕ, ‖PowerSeries.coeff s (diagonalAuxiliarySeries
      (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o) (fun t ↦ (t.2 none : L₀) * β₀) (diagCoord ℓ β)
      0 0 (fun t ↦ C (ι₀ (P t : K)) * X ^ (t.1 : ℕ)))‖ ≤ C₀) :
    ‖ι₀ (P t₀ : K)‖ ≤ (p : ℝ) ^ L *
      (2 * G ^ ((Fintype.card ι + 1) * L)) ^ (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) *
      C₀ := by
  classical
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  let ψ (e : Option ι → Fin (L + 1)) : L₀ := ∑ o, (e o : ℕ) • ℓ o
  let ϱ : ℝ := ((2 * G ^ ((Fintype.card ι + 1) * L)) ^ Module.finrank ℚ K)⁻¹
  have hG1 : (1 : ℝ) ≤ G := (by exact_mod_cast Nat.pos_of_ne_zero hδ : (1 : ℝ) ≤ δ).trans hδG
  have hbase : (1 : ℝ) ≤ 2 * G ^ ((Fintype.card ι + 1) * L) := by
    have := one_le_pow₀ (n := (Fintype.card ι + 1) * L) hG1
    linarith
  have hϱ0 : 0 < ϱ := inv_pos.mpr (pow_pos (by linarith) _)
  have hϱ1 : ϱ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hbase)
  have hsep : ∀ e₁ e₂ : Option ι → Fin (L + 1), e₁ ≠ e₂ → ϱ ≤ ‖ψ e₁ - ψ e₂‖ := fun e₁ e₂ he ↦ by
    simpa [ϱ, ψ, Fintype.card_option] using (hli.restrict_scalars' ℕ).inv_pow_le_norm_sub_sum_nsmul
      hℓ ι₀ hα hδ hδG (fun o ↦ (hαint o).1) (fun o ↦ (hαint o).2) he
  obtain ⟨W, hW, hWcoeff⟩ := Polynomial.exists_iterate_derivative_eval_eq_ite_of_isUltrametricDist ψ
    (fun e ↦ (mem_ball_zero_iff.mp <|
      (IsUltrametricDist.ball_openAddSubgroup L₀ (amiceRadius_pos 0)).sum_mem fun o _ ↦
        mem_ball_zero_iff.mpr <|
          (IsUltrametricDist.norm_nsmul_le _ _).trans_lt (hℓ o)).le.trans
      (amiceRadius_lt_one 0).le) hϱ0 hϱ1 hsep (L + 1) t₀.2 t₀.1.isLt
  rw [hermite_extract_P_val ι₀ β β₀ P W t₀ hW]
  obtain ⟨s, -, hs⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
    fun s ↦ W.coeff s * ((s ! : L₀) * PowerSeries.coeff s _)
  refine hs.trans ?_
  have hcardW : Fintype.card (Option ι → Fin (L + 1)) * (L + 1) =
      (L + 1) ^ (Fintype.card ι + 2) := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    ring
  have hfacL : ‖((t₀.1.val ! : ℕ) : L₀)⁻¹‖ ≤ (p : ℝ) ^ L :=
    (norm_inv_factorial_le_pow_sub_one t₀.1.val).trans
      (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
        (by have := t₀.1.isLt; omega))
  have hWs : ‖W.coeff s‖ ≤ (p : ℝ) ^ L *
      (2 * G ^ ((Fintype.card ι + 1) * L)) ^
        (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) := by
    refine (hWcoeff s).trans ?_
    rw [hcardW]
    refine mul_le_mul hfacL ?_ (by positivity) (by positivity)
    dsimp only [ϱ]
    rw [inv_pow, inv_inv, ← pow_mul, mul_comm (Module.finrank ℚ K)]
  calc ‖W.coeff s * ((s ! : L₀) * PowerSeries.coeff s _)‖
      ≤ ‖W.coeff s‖ * (‖(s ! : L₀)‖ * ‖PowerSeries.coeff s _‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ _ * (1 * C₀) := mul_le_mul hWs (mul_le_mul (IsUltrametricDist.norm_natCast_le_one L₀ _)
        (hcoeff s) (norm_nonneg _) zero_le_one) (by positivity) (by positivity)
    _ = _ := by rw [one_mul]

private theorem final_contradiction {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {K : Type*} [Field K]
    [NumberField K] {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    (hli : LinearIndependent ℚ ℓ) {αK : Option ι → K} (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o))
    {βK : ι → K} {β : ι → L₀} (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀}
    (hβ₀ : ι₀ βK₀ = β₀) (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {δ : ℕ} (hδ : δ ≠ 0)
    {G : ℝ} (hδG : (δ : ℝ) ≤ G)
    (hαint : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G) {r₀ B H_P : ℝ}
    (hr₀ : 1 < r₀) (hB : 1 ≤ B) (hℓr₀ : ∀ o, ‖ℓ o‖ * r₀ ≤ amiceRadius p 0) (hβ₀B : ‖β₀‖ ≤ B)
    (hβB : ∀ i, ‖β i‖ ≤ B) {L : ℕ} (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K)
    (hP0 : P ≠ 0) (hP : ∀ t, house (P t : K) ≤ H_P) {S_end R_end : ℕ}
    (hend : ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S_end → ∀ l ∈ Icc 1 R_end,
      auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0)
    (h4 : H_P ^ Module.finrank ℚ K * (p : ℝ) ^ L *
      (2 * G ^ ((Fintype.card ι + 1) * L)) ^ (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) *
      r₀ ^ L < r₀ ^ (R_end * S_end)) :
    False := by
  classical
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  have hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0 := fun o ↦ by
    nlinarith [norm_nonneg (ℓ o), amiceRadius_pos (p := p) 0, hℓr₀ o]
  obtain ⟨A, hAcard, hA1, hvan⟩ := diagAux_vanish_on_Icc ι₀ hℓ hα hβ hβ₀ hrel P
    (by simp : 0 + ∑ _ : ι, (0 : ℕ) + S_end ≤ S_end) hend
  have hcoeff (s : ℕ) : ‖PowerSeries.coeff s (diagonalAuxiliarySeries
      (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o) (fun t ↦ (t.2 none : L₀) * β₀) (diagCoord ℓ β)
      0 0 (fun t ↦ C (ι₀ (P t : K)) * X ^ (t.1 : ℕ)))‖ ≤
      r₀ ^ L * (r₀ ^ (R_end * S_end))⁻¹ := by
    have hM := norm_coeff_diagonalAuxiliarySeries_P_mul_pow_le (p := p) ι₀ hr₀.le hB hℓr₀ hβ₀B hβB
      P (m₀ := 0) (m := 0) (S' := 0) (by simp)
    simpa [hAcard] using PowerSeries.norm_coeff_le_of_ofScalarsSum_iterate_derivative_eq_zero hr₀
      hM A hA1 S_end hvan s
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hP0
  have hnorm_P := norm_hermite_extract_P_le (p := p) ι₀ hℓ β β₀ P t₀ hδ hδG hli hα hαint hcoeff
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

end Helpers

universe u

/-- **Core extrapolation and contradiction for Baker's `p`-adic theorem.**
There exists a Siegel constant `C ≥ 1` depending only on `K` such that, for any finite type `ι`,
number field data `(αK, βK, βK₀)` with denominator `δ ≠ 0` and house bound `G ≥ δ` embedded via
`ι₀ : K →+* L₀` into a complete normed `ℚ_[p]`-algebra field `L₀` so that
`ι₀ (αK o) = NormedSpace.exp (ℓ o)`, `ι₀ (βK i) = β i`, and `ι₀ βK₀ = β₀` (with
`‖β₀‖, ‖β i‖ ≤ B` for `B ≥ 1`), `ℚ`-linearly independent points `ℓ : Option ι → L₀` satisfying
`0 ≤ lmin ≤ ‖ℓ o‖` and `‖ℓ o‖ * r₀ ≤ amiceRadius p 0` for some `r₀ > 1`, and parameters `L : ℕ`
and `h ≥ 1`, `Kmax`, `S`, `R` satisfying the counting, monotonicity, extrapolation, and final
bounds, the linear relation `ℓ none = β₀ + ∑ i, β i * ℓ (some i)` is impossible. -/
theorem exists_siegelConstant_ne_add_sum_mul (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι : Type u} [Fintype ι] {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
        [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] (ι₀ : K →+* L₀)
        {ℓ : Option ι → L₀},
        LinearIndependent ℚ ℓ →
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
        ∀ {L h Kmax : ℕ} {S R : ℕ → ℕ}, 1 ≤ h →
        2 * ((h ^ 2 + 1) ^ (Fintype.card ι + 1) * h) ≤ (L + 1) ^ (Fintype.card ι + 2) →
        (S 0 ≤ h ^ 2 ∧ R 0 ≤ h ∧ ∀ J < Kmax, 2 * S (J + 1) ≤ S J) →
        (∀ J < Kmax,
          B ^ S (J + 1) * r₀ ^ L * (((L : ℝ) + 1) ^ (Fintype.card ι + 2) *
            (C * ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * siegelEntryBound (Fintype.card ι) G L h) *
            (L + 1) * (R (J + 1) : ℝ) ^ L * (2 * L * G) ^ S (J + 1) *
            G ^ ((Fintype.card ι + 1) * L * R (J + 1))) ^ Module.finrank ℚ K <
          lmin ^ S (J + 1) * r₀ ^ (R J * S (J + 1))) →
        ((C * ((L : ℝ) + 1) ^ (Fintype.card ι + 2) *
            siegelEntryBound (Fintype.card ι) G L h) ^ Module.finrank ℚ K * (p : ℝ) ^ L *
            (2 * G ^ ((Fintype.card ι + 1) * L)) ^
              (Module.finrank ℚ K * (L + 1) ^ (Fintype.card ι + 2)) * r₀ ^ L <
          r₀ ^ (R Kmax * S Kmax)) →
        ℓ none ≠ β₀ + ∑ i, β i * ℓ (some i) := by
  classical
  obtain ⟨C, hC₁, haux⟩ := exists_auxiliaryCoefficients K
  refine ⟨C, hC₁, fun {ι} _ {p} _ {L₀} _ _ _ _ ι₀ {ℓ} hli {αK} hα {βK} {β} hβ {βK₀} {β₀} hβ₀ {δ} hδ
      {G} hδG hαint hβint hβ₀int {r₀ B lmin} hr₀ hB hℓr₀ hβ₀B hβB hlmin hℓmin {L h Kmax} {S R}
      hh h1 h2 h3 h4 hrel ↦ ?_⟩
  obtain ⟨P, hP0, hPhouse, hPvan⟩ := haux αK βK βK₀ hδ hδG hαint hβint hβ₀int hh h1
  have hL : 1 ≤ L := by
    by_contra! hL0
    have hL0' : L = 0 := by omega
    have h2' : 2 ≤ (h ^ 2 + 1) ^ (Fintype.card ι + 1) * h :=
      Nat.mul_le_mul ((by nlinarith : 2 ≤ h ^ 2 + 1).trans
        (Nat.le_self_pow (Nat.succ_ne_zero _) _)) hh
    rw [hL0', zero_add, one_pow] at h1
    linarith
  have hind (J : ℕ) (hJ : J ≤ Kmax) :
      ∀ m₀ : ℕ, ∀ m : ι → ℕ, m₀ + ∑ i, m i ≤ S J → ∀ l ∈ Icc 1 (R J),
        auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0 := by
    induction J with
    | zero =>
      intro m₀ m hm l hl
      obtain ⟨hl1, hlR⟩ := mem_Icc.mp hl
      exact hPvan m₀ (by omega) m (fun i ↦ by
        have := single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (mem_univ i)
        omega) l (mem_Icc.mpr ⟨hl1, hlR.trans h2.2.1⟩)
    | succ J ih =>
      exact extrapolation_step ι₀ hα hβ hβ₀ hrel hδ hδG hαint hβint hβ₀int hr₀ hB hℓr₀ hβ₀B
        hβB hlmin hℓmin hL P hPhouse (h2.2.2 J (Nat.lt_of_succ_le hJ)) (h3 J (Nat.lt_of_succ_le hJ))
        (ih (Nat.le_of_succ_le hJ))
  exact final_contradiction ι₀ hli hα hβ hβ₀ hrel hδ hδG hαint hr₀ hB hℓr₀ hβ₀B hβB P hP0
    hPhouse (hind Kmax le_rfl) h4

end TauCeti.Baker
