/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Arithmetic
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.UltrametricLiouville
import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz

/-!
# Extrapolation in Baker's p-adic method

Let `ℓ o`, for `o : Option ι`, be points of a complete normed field `L₀` over `ℚ_[p]` whose
exponentials are algebraic, and suppose the linear relation
`ℓ none = β₀ + ∑ i, β i * ℓ (some i)` with algebraic `β₀` and `β i`. Baker's auxiliary function,
restricted to the diagonal and differentiated to the orders `(m₀, m)`, is the power series
`TauCeti.Baker.diagonalAuxiliarySeries`; its value at a natural number `l` is
`(∏ i, ℓ (some i) ^ m i) * ι₀ (A_m(l))`, where `A_m(l) = TauCeti.Baker.auxiliaryValue` lies in a
number field `K`.

*Extrapolation* enlarges the set on which `A_m(l)` vanishes. If `A_m(l) = 0` for all orders with
`m₀ + ∑ i, m i ≤ S` and all `1 ≤ l ≤ R`, then, for `m₀ + ∑ i, m i ≤ S'` with `2 * S' ≤ S`, the
diagonal series vanishes to order `S'` at the `R` points `1, …, R` of the closed unit disc: under
the relation its formal derivatives are again diagonal series of higher order. Its coefficients are
bounded at a radius `r > 1` on which every exponential converges, so the ultrametric Schwarz lemma
makes its values on the closed unit disc at most `B ^ S' * r ^ L * (r ^ (R * S'))⁻¹`. If `A_m(l)`
were nonzero, Liouville's inequality at the place of `L₀` would bound its value from below by the
house bounds of Baker's Lemma 3. When the upper bound is the smaller one, `A_m(l) = 0` for all
`1 ≤ l ≤ R'`, however large `R'` is.

## Main results

* `TauCeti.Baker.auxiliaryValue_eq_zero_of_auxiliaryValue_eq_zero`: one extrapolation step, from
  the orders `≤ S` and points `1, …, R` to the orders `≤ S'` and points `1, …, R'`.
* `TauCeti.Baker.auxiliaryValue_eq_zero_of_extrapolation`: the steps iterated along sequences
  `S J` and `R J`, `J ≤ J₀`, with `2 * S (J + 1) ≤ S J`.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2.
* B. Rousseau, *Théorème de Baker–Brumer sur les unités d'un corps de nombres algébriques*,
  Séminaire de théorie des nombres de Bordeaux (1968–1969), exposé 11, Lemme 3.
-/

public section

open Finset NumberField Polynomial

namespace TauCeti.Baker

/-- The coefficients of Baker's diagonal series are bounded at a radius `r ≥ 1` on which every
`ℓ o` stays in the exponential disc, when the polynomial factors are monomials with coefficients of
norm at most one and `B ≥ 1` bounds `β₀` and the `β i`. -/
private theorem norm_coeff_diagonalAuxiliarySeries_monomial_mul_pow_le
    {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : Option ι → L₀} {β : ι → L₀} {β₀ : L₀} {L : ℕ}
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → L₀} (hP : ∀ t, ‖P t‖ ≤ 1) {r : ℝ} (hr : 1 ≤ r)
    (hℓr : ∀ o, ‖ℓ o‖ * r ≤ amiceRadius p 0) {B : ℝ} (hB : 1 ≤ B) (hβ₀B : ‖β₀‖ ≤ B)
    (hβB : ∀ i, ‖β i‖ ≤ B) (m₀ : ℕ) (m : ι → ℕ) (k : ℕ) :
    ‖PowerSeries.coeff k
        (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
          (fun t ↦ (t.2 none : L₀) * β₀)
          (fun t i ↦ ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)) m₀ m
          (fun t ↦ C (P t) * X ^ (t.1 : ℕ)))‖ * r ^ k ≤
      B ^ (m₀ + ∑ i, m i) * 1 * r ^ L := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have hρ : amiceRadius p 0 = (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
    simp only [amiceRadius_def, pow_zero, mul_one, one_div]
  have hρ₁ := amiceRadius_lt_one (p := p) 0
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hψ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      ‖∑ o : Option ι, (t.2 o : ℕ) • ℓ o‖ * r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
    rw [← hρ, ← le_div_iff₀ hr₀]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (amiceRadius_pos 0).le hr₀.le) fun o _ ↦ ?_
    exact (IsUltrametricDist.norm_nsmul_le _ _).trans ((le_div_iff₀ hr₀).2 (hℓr o))
  have hℓ₁ (o : Option ι) : ‖ℓ o‖ ≤ 1 := by
    nlinarith [hℓr o, norm_nonneg (ℓ o)]
  have ha (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : ‖(t.2 none : L₀) * β₀‖ ≤ B := by
    rw [norm_mul]
    nlinarith [IsUltrametricDist.norm_natCast_le_one L₀ (t.2 none : ℕ), norm_nonneg β₀,
      norm_nonneg ((t.2 none : ℕ) : L₀)]
  have hc (t : Fin (L + 1) × (Option ι → Fin (L + 1))) (i : ι) :
      ‖((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)‖ ≤ B := by
    have hsum : ‖(t.2 (some i) : L₀) + (t.2 none : L₀) * β i‖ ≤ B := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (IsUltrametricDist.norm_natCast_le_one L₀ _).trans hB
      · rw [norm_mul]
        nlinarith [IsUltrametricDist.norm_natCast_le_one L₀ (t.2 none : ℕ), norm_nonneg (β i),
          norm_nonneg ((t.2 none : ℕ) : L₀), hβB i]
    rw [norm_mul]
    nlinarith [hℓ₁ (some i), norm_nonneg (ℓ (some i)),
      norm_nonneg ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i)]
  have hD (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      (C (P t) * X ^ (t.1 : ℕ)).natDegree ≤ L :=
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ t.1.isLt)
  have hQ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) (j : ℕ) :
      ‖(C (P t) * X ^ (t.1 : ℕ)).coeff j‖ ≤ 1 := by
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hP t
    · simp
  exact norm_coeff_diagonalAuxiliarySeries_mul_pow_le hr hB zero_le_one hψ ha hc hD hQ m₀ m k

/-- The upper bound in an extrapolation step. If the diagonal series sum to zero at the points
`1, …, R` for all orders with `m₀ + ∑ i, m i ≤ S`, then a diagonal series of order at most `S'`,
with `2 * S' ≤ S`, has value at most `B ^ S' * r ^ L * (r ^ (R * S'))⁻¹` on the closed unit disc.
-/
private theorem norm_ofScalarsSum_diagonalAuxiliarySeries_le
    {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CompleteSpace L₀] {ℓ : Option ι → L₀} {β : ι → L₀} {β₀ : L₀}
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i))
    {L : ℕ} {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → L₀} (hP : ∀ t, ‖P t‖ ≤ 1)
    {r : ℝ} (hr : 1 < r) (hℓr : ∀ o, ‖ℓ o‖ * r ≤ amiceRadius p 0)
    {B : ℝ} (hB : 1 ≤ B) (hβ₀B : ‖β₀‖ ≤ B) (hβB : ∀ i, ‖β i‖ ≤ B) {S S' R : ℕ}
    (hS : 2 * S' ≤ S)
    (hvan : ∀ (m₀ : ℕ) (m : ι → ℕ), m₀ + ∑ i, m i ≤ S → ∀ l ∈ Icc 1 R,
      HasSum (fun n ↦ PowerSeries.coeff n
        (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
          (fun t ↦ (t.2 none : L₀) * β₀)
          (fun t i ↦ ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)) m₀ m
          (fun t ↦ C (P t) * X ^ (t.1 : ℕ))) * (l : L₀) ^ n) 0)
    {m₀ : ℕ} {m : ι → ℕ} (hm : m₀ + ∑ i, m i ≤ S') {x : L₀} (hx : ‖x‖ ≤ 1) :
    ‖FormalMultilinearSeries.ofScalarsSum (E := L₀)
      (fun n ↦ PowerSeries.coeff n
        (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
          (fun t ↦ (t.2 none : L₀) * β₀)
          (fun t i ↦ ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)) m₀ m
          (fun t ↦ C (P t) * X ^ (t.1 : ℕ)))) x‖ ≤
      B ^ S' * r ^ L * (r ^ (R * S'))⁻¹ := by
  classical
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have : CharZero L₀ := algebraRat.charZero L₀
  have hM (k : ℕ) := norm_coeff_diagonalAuxiliarySeries_monomial_mul_pow_le hP hr.le hℓr hB hβ₀B
    hβB m₀ m k
  -- the series vanishes to order `S'` at each of the points `1, …, R`
  have hrelψ (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      ∑ o : Option ι, (t.2 o : ℕ) • ℓ o =
        (t.2 none : L₀) * β₀ + ∑ i, ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i) :=
    sum_nsmul_eq_mul_add_sum_mul hrel fun o ↦ (t.2 o : ℕ)
  obtain ⟨A, hAdef⟩ : ∃ A : Finset L₀, A = (Icc 1 R).image (Nat.cast : ℕ → L₀) := ⟨_, rfl⟩
  have hA : A.card = R := by
    rw [hAdef, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]
  have hAnorm : ∀ a ∈ A, ‖a‖ ≤ 1 := by
    intro a ha
    rw [hAdef] at ha
    obtain ⟨l, -, rfl⟩ := mem_image.1 ha
    exact IsUltrametricDist.norm_natCast_le_one L₀ l
  have hzero : ∀ a ∈ A, ∀ j < S', FormalMultilinearSeries.ofScalarsSum (E := L₀)
      (fun k ↦ PowerSeries.coeff k ((⇑(PowerSeries.derivative (R := L₀)))^[j]
        (diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
          (fun t ↦ (t.2 none : L₀) * β₀)
          (fun t i ↦ ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)) m₀ m
          (fun t ↦ C (P t) * X ^ (t.1 : ℕ))))) a = 0 := by
    intro a ha j hj
    rw [hAdef] at ha
    obtain ⟨l, hl, rfl⟩ := mem_image.1 ha
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simpa only [smul_eq_mul] using (hasSum_coeff_iterate_derivative_diagonalAuxiliarySeries hrelψ _
      (fun m₀' m' hm' ↦ hvan m₀' m' hm' l hl) j m₀ m (by omega)).tsum_eq
  have h := PowerSeries.norm_ofScalarsSum_le_of_ofScalarsSum_iterate_derivative_eq_zero hr
    (M := B ^ S' * 1 * r ^ L) (fun k ↦ (hM k).trans (by gcongr)) A hAnorm S'
    hzero hx
  rwa [hA, mul_one] at h

/-- The lower bound in an extrapolation step: Liouville's inequality at the place of `L₀`,
with the house bound of Baker's Lemma 3 enlarged to the orders `≤ S'` and the points `≤ R'`. -/
private theorem one_le_pow_mul_norm_auxiliaryValue (p : ℕ) [Fact p.Prime] {L₀ : Type*}
    [NormedField L₀] [NormedAlgebra ℚ_[p] L₀] {ι : Type*} [Fintype ι] {K : Type*} [Field K]
    [NumberField K]
    (ι₀ : K →+* L₀) {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ}
    (hδG : (δ : ℝ) ≤ G) (hαK : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
    (hβK : ∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G)
    (hβK₀ : IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G) {L : ℕ} (hL : 1 ≤ L)
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} {H : ℝ}
    (hP : ∀ t, IsIntegral ℤ (P t) ∧ house (P t) ≤ H) {S' R' m₀ : ℕ} {m : ι → ℕ}
    (hm : m₀ + ∑ i, m i ≤ S') {l : ℕ} (hl : l ∈ Icc 1 R')
    (hne : auxiliaryValue αK βK βK₀ L m₀ m l P ≠ 0) :
    1 ≤ (((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H * (R' : ℝ) ^ L * (2 * L * G) ^ S' *
        G ^ ((Fintype.card ι + 1) * L * R')) ^ Module.finrank ℚ K *
      ‖ι₀ (auxiliaryValue αK βK βK₀ L m₀ m l P)‖ := by
  obtain ⟨hl₁, hlR⟩ := mem_Icc.1 hl
  set N := m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l
  have hcast : (((δ ^ N : ℕ) : ℤ) : K) = (δ : K) ^ N := by push_cast; ring
  have hG : 1 ≤ G := (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hδ : (1 : ℝ) ≤ δ).trans hδG
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2LG : 1 ≤ 2 * (L : ℝ) * G := by nlinarith
  have hH : 0 ≤ H := (house_nonneg _).trans (hP (0, fun _ ↦ 0)).2
  refine NumberField.one_le_house_pow_mul_norm_of_normedAlgebra p (c := ((δ ^ N : ℕ) : ℤ))
    (Int.natCast_ne_zero.2 (pow_ne_zero N hδ)) hne ?_ ?_ ι₀
  · rw [hcast]
    exact isIntegral_pow_mul_auxiliaryValue (fun o ↦ (hαK o).1) (fun i ↦ (hβK i).1) hβK₀.1
      (fun t ↦ (hP t).1) m₀ m l
  · rw [hcast]
    refine (house_pow_mul_auxiliaryValue_le hδG (fun o ↦ (hαK o).2) (fun i ↦ (hβK i).2) hβK₀.2
      (fun t ↦ (hP t).2) m₀ m hl₁).trans ?_
    have hlR' : (l : ℝ) ≤ R' := by exact_mod_cast hlR
    gcongr

/-- **An extrapolation step in Baker's p-adic method.** Let `ℓ none = β₀ + ∑ i, β i * ℓ (some i)`,
where `exp (ℓ o)`, `β₀` and `β i` are the images of elements of a number field `K` under
`ι₀ : K →+* L₀`, with common denominator `δ` and house bound `G ≥ δ`. Let `P` be integral of house
at most `H`. Suppose a radius `r > 1` keeps every `ℓ o` in the exponential disc, `B ≥ 1` bounds
`β₀` and the `β i`, and `0 ≤ μ ≤ 1` bounds each `ℓ (some i)` from below. If `A_m(l) = 0` for all
orders `m₀ + ∑ i, m i ≤ S` and all `1 ≤ l ≤ R`, where `2 * S' ≤ S`, and the inequality
`B ^ S' * r ^ L * bnd ^ [K : ℚ] < μ ^ S' * r ^ (R * S')` holds for the house bound
`bnd = (L + 1) ^ (k + 2) * H * R' ^ L * (2 * L * G) ^ S' * G ^ ((k + 1) * L * R')` of Baker's
Lemma 3, `k = Fintype.card ι`, then `A_m(l) = 0` for all orders `m₀ + ∑ i, m i ≤ S'` and all
`1 ≤ l ≤ R'`. -/
theorem auxiliaryValue_eq_zero_of_auxiliaryValue_eq_zero
    {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {ι : Type*} [Fintype ι]
    {K : Type*} [Field K] [NumberField K]
    (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ}
    (hδG : (δ : ℝ) ≤ G) (hαK : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
    (hβK : ∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G)
    (hβK₀ : IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G) {L : ℕ} (hL : 1 ≤ L)
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} {H : ℝ}
    (hP : ∀ t, IsIntegral ℤ (P t) ∧ house (P t) ≤ H) {r : ℝ} (hr : 1 < r)
    (hℓr : ∀ o, ‖ℓ o‖ * r ≤ amiceRadius p 0) {B : ℝ} (hB : 1 ≤ B) (hβ₀B : ‖β₀‖ ≤ B)
    (hβB : ∀ i, ‖β i‖ ≤ B) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hμ : ∀ i, μ ≤ ‖ℓ (some i)‖)
    {S S' R R' : ℕ} (hS : 2 * S' ≤ S)
    (hvan : ∀ (m₀ : ℕ) (m : ι → ℕ), m₀ + ∑ i, m i ≤ S → ∀ l ∈ Icc 1 R,
      auxiliaryValue αK βK βK₀ L m₀ m l P = 0)
    (hlt : B ^ S' * r ^ L * (((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H * (R' : ℝ) ^ L *
        (2 * L * G) ^ S' * G ^ ((Fintype.card ι + 1) * L * R')) ^ Module.finrank ℚ K <
      μ ^ S' * r ^ (R * S')) :
    ∀ (m₀ : ℕ) (m : ι → ℕ), m₀ + ∑ i, m i ≤ S' → ∀ l ∈ Icc 1 R',
      auxiliaryValue αK βK βK₀ L m₀ m l P = 0 := by
  classical
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hℓ (o : Option ι) : ‖ℓ o‖ < amiceRadius p 0 := by
    rcases (norm_nonneg (ℓ o)).eq_or_lt with h | h
    · rw [← h]
      exact amiceRadius_pos 0
    · exact (lt_mul_of_one_lt_right h hr).trans_le (hℓr o)
  have hPnorm (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : ‖ι₀ (P t)‖ ≤ 1 :=
    IsUltrametricDist.norm_le_one_of_isIntegral (fun x n _ ↦ norm_pow x n)
      (map_isIntegral_int ι₀ (hP t).1)
  intro m₀ m hm l hl
  by_contra hne
  set x := auxiliaryValue αK βK βK₀ L m₀ m l P
  set bnd := ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H * (R' : ℝ) ^ L * (2 * L * G) ^ S' *
    G ^ ((Fintype.card ι + 1) * L * R')
  have hlow := one_le_pow_mul_norm_auxiliaryValue p ι₀ hδ hδG hαK hβK hβK₀ hL hP hm hl hne
  -- the value of the diagonal series at `l` is `(∏ i, ℓ (some i) ^ m i) * ι₀ x`
  have hup := norm_ofScalarsSum_diagonalAuxiliarySeries_le (R := R) hrel hPnorm hr hℓr hB hβ₀B hβB
    hS (fun m₀' m' hm' l' hl' ↦ by
      simpa only [hvan m₀' m' hm' l' hl', map_zero, mul_zero] using
        hasSum_coeff_diagonalAuxiliarySeries_of_ringHom ι₀ hℓ hα hβ hβ₀ P m₀' m' l')
    hm (IsUltrametricDist.norm_natCast_le_one L₀ l)
  rw [ofScalarsSum_diagonalAuxiliarySeries_natCast ι₀ hℓ hα hβ hβ₀ P m₀ m l, norm_mul,
    norm_prod] at hup
  have hprod : μ ^ S' ≤ ∏ i, ‖ℓ (some i) ^ m i‖ := by
    calc μ ^ S' ≤ μ ^ ∑ i, m i := pow_le_pow_of_le_one hμ₀ hμ₁ (by omega)
      _ = ∏ i, μ ^ m i := (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ i, ‖ℓ (some i) ^ m i‖ := prod_le_prod₀ (fun _ _ ↦ pow_nonneg hμ₀ _)
          fun i _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ hμ₀ (hμ i) _
  have hbnd : 0 ≤ bnd ^ Module.finrank ℚ K := by
    by_contra! hneg
    nlinarith [norm_nonneg (ι₀ x)]
  have hrRS : 0 < r ^ (R * S') := pow_pos hr₀ _
  -- `μ ^ S' * ‖ι₀ x‖ ≤ B ^ S' * r ^ L / r ^ (R * S')`, against `1 ≤ bnd ^ d * ‖ι₀ x‖`
  have key : μ ^ S' * ‖ι₀ x‖ * r ^ (R * S') ≤ B ^ S' * r ^ L := by
    rw [← le_div_iff₀ hrRS, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans hup
  have : μ ^ S' * r ^ (R * S') ≤ B ^ S' * r ^ L * bnd ^ Module.finrank ℚ K := by
    calc μ ^ S' * r ^ (R * S') ≤ μ ^ S' * r ^ (R * S') * (bnd ^ Module.finrank ℚ K * ‖ι₀ x‖) :=
          le_mul_of_one_le_right (by positivity) hlow
      _ = μ ^ S' * ‖ι₀ x‖ * r ^ (R * S') * bnd ^ Module.finrank ℚ K := by ring
      _ ≤ B ^ S' * r ^ L * bnd ^ Module.finrank ℚ K := mul_le_mul_of_nonneg_right key hbnd
  exact absurd hlt (not_lt.2 this)

/-- **Iterated extrapolation in Baker's p-adic method.** Under the hypotheses of
`TauCeti.Baker.auxiliaryValue_eq_zero_of_auxiliaryValue_eq_zero`, let `S J` and `R J`, for
`J ≤ J₀`, be orders and evaluation ranges with `2 * S (J + 1) ≤ S J` and the step inequality from
`(S J, R J)` to `(S (J + 1), R (J + 1))` for each `J < J₀`. If `A_m(l) = 0` for
`m₀ + ∑ i, m i ≤ S 0` and `1 ≤ l ≤ R 0`, then `A_m(l) = 0` for `m₀ + ∑ i, m i ≤ S J` and
`1 ≤ l ≤ R J`, for every `J ≤ J₀`. -/
theorem auxiliaryValue_eq_zero_of_extrapolation
    {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {ι : Type*} [Fintype ι]
    {K : Type*} [Field K] [NumberField K]
    (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {δ : ℕ} (hδ : δ ≠ 0) {G : ℝ}
    (hδG : (δ : ℝ) ≤ G) (hαK : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
    (hβK : ∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G)
    (hβK₀ : IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G) {L : ℕ} (hL : 1 ≤ L)
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} {H : ℝ}
    (hP : ∀ t, IsIntegral ℤ (P t) ∧ house (P t) ≤ H) {r : ℝ} (hr : 1 < r)
    (hℓr : ∀ o, ‖ℓ o‖ * r ≤ amiceRadius p 0) {B : ℝ} (hB : 1 ≤ B) (hβ₀B : ‖β₀‖ ≤ B)
    (hβB : ∀ i, ‖β i‖ ≤ B) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hμ : ∀ i, μ ≤ ‖ℓ (some i)‖)
    {J₀ : ℕ} {S R : ℕ → ℕ} (hS : ∀ J < J₀, 2 * S (J + 1) ≤ S J)
    (hlt : ∀ J < J₀, B ^ S (J + 1) * r ^ L * (((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H *
        (R (J + 1) : ℝ) ^ L * (2 * L * G) ^ S (J + 1) *
          G ^ ((Fintype.card ι + 1) * L * R (J + 1))) ^ Module.finrank ℚ K <
      μ ^ S (J + 1) * r ^ (R J * S (J + 1)))
    (hvan : ∀ (m₀ : ℕ) (m : ι → ℕ), m₀ + ∑ i, m i ≤ S 0 → ∀ l ∈ Icc 1 (R 0),
      auxiliaryValue αK βK βK₀ L m₀ m l P = 0) :
    ∀ J ≤ J₀, ∀ (m₀ : ℕ) (m : ι → ℕ), m₀ + ∑ i, m i ≤ S J → ∀ l ∈ Icc 1 (R J),
      auxiliaryValue αK βK βK₀ L m₀ m l P = 0 := by
  intro J hJ
  induction J with
  | zero => exact hvan
  | succ J ih =>
    exact auxiliaryValue_eq_zero_of_auxiliaryValue_eq_zero ι₀ hα hβ hβ₀ hrel hδ hδG hαK hβK hβK₀
      hL hP hr hℓr hB hβ₀B hβB hμ₀ hμ₁ hμ (hS J hJ) (ih (by omega)) (hlt J hJ)

end TauCeti.Baker
