/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Arithmetic
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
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
bounded at a radius `r > 1` with `‖ℓ o‖ * r ≤ amiceRadius p 0` for every `o`, that is, `r` scales
each `ℓ o` into the closed disc whose radius is the convergence radius of the exponential. So the
ultrametric Schwarz lemma makes its values on the closed unit disc at most
`B ^ S' * r ^ L * (r ^ (R * S'))⁻¹`. If `A_m(l)` were nonzero, Liouville's inequality at the place
of `L₀` would bound it from below by the inverse of the `[K : ℚ]`-th power of the house bound of
Baker's Lemma 3. When the two bounds are incompatible, `A_m(l) = 0` for all `1 ≤ l ≤ R'`. The
lower bound depends on `R'`, so this inequality limits how large `R'` may be.

## Main results

* `TauCeti.Baker.auxiliaryValue_eq_zero_of_auxiliaryValue_eq_zero`: one extrapolation step, from
  the orders `≤ S` and points `1, …, R` to the orders `≤ S'` and points `1, …, R'`.
* `TauCeti.Baker.auxiliaryValue_eq_zero_of_auxiliaryValue_eq_zero_of_forall_lt`: the steps
  iterated along sequences `S J` and `R J`, `J ≤ J₀`, with `2 * S (J + 1) ≤ S J`.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2.
* B. Rousseau, *Théorème de Baker–Brumer sur les unités d'un corps de nombres algébriques*,
  Séminaire de théorie des nombres de Bordeaux (1968–1969), exposé 11, Lemme 3.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Core.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit `65cdef5722`), which formalizes
  this extrapolation induction within `PadicBaker.core`.
-/

public section

open Finset NumberField Polynomial

namespace TauCeti.Baker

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
  have hM (k : ℕ) := norm_coeff_diagonalAuxiliarySeries_monomial_mul_pow_le hP hr.le
    (fun o ↦ by simpa only [amiceRadius_def, pow_zero, mul_one, one_div] using hℓr o) hB hβ₀B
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
    (M := B ^ S' * r ^ L) (fun k ↦ (hM k).trans (by gcongr)) A hAnorm S'
    hzero hx
  rwa [hA] at h

/-- **An extrapolation step in Baker's p-adic method.** Let `ℓ none = β₀ + ∑ i, β i * ℓ (some i)`,
where `exp (ℓ o)`, `β₀` and `β i` are the images of elements of a number field `K` under
`ι₀ : K →+* L₀`, with common denominator `δ` and house bound `G ≥ δ`. Let `P` be integral of house
at most `H`. Suppose `r > 1` satisfies `‖ℓ o‖ * r ≤ amiceRadius p 0` for every `o`, that is, `r`
scales each `ℓ o` into the closed disc whose radius is the convergence radius of the exponential.
Suppose also that `B ≥ 1` bounds `β₀` and the `β i`, and `0 ≤ μ ≤ 1` bounds each `ℓ (some i)` from
below. If `A_m(l) = 0` for all orders `m₀ + ∑ i, m i ≤ S` and all `1 ≤ l ≤ R`, where `2 * S' ≤ S`,
and the inequality `B ^ S' * r ^ L * bnd ^ [K : ℚ] < μ ^ S' * r ^ (R * S')` holds for the house
bound `bnd = (L + 1) ^ (k + 2) * H * R' ^ L * (2 * L * G) ^ S' * G ^ ((k + 1) * L * R')` of Baker's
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
theorem auxiliaryValue_eq_zero_of_auxiliaryValue_eq_zero_of_forall_lt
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
