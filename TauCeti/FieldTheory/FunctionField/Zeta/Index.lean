/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Index
public import TauCeti.FieldTheory.FunctionField.Zeta.ConstantExtension
public import TauCeti.FieldTheory.FunctionField.Zeta.DivisorClass
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.FieldTheory.Finite.Polynomial
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# The zeta series and the index of a function field; F. K. Schmidt's theorem

Let `F / k` be an algebraic function field over a finite field `k` with `q` elements and exact
constant field, of genus `g`, class number `h` and index `δ`, the least positive degree of a
divisor (`TauCeti.index`). Every place and every divisor has degree divisible by `δ`, so the
coefficients `A_n` of the zeta series `Z_F(T)` and the weighted place counts `N_n` vanish unless
`δ ∣ n`. In a degree `n ≥ 2g - 1` divisible by `δ` there are `h` divisor classes, and
`(q - 1) A_n = h (q ^ (n + 1 - g) - 1)`. Summing the two resulting geometric series in `T ^ δ`
shows that

`Z_F(T) (1 - T ^ δ) (1 - q ^ δ T ^ δ) = R(T)`

for a polynomial `R ∈ ℤ[T]` with `(q - 1) R(1) = h (q ^ δ - 1)`; in particular `R(1) ≠ 0`, so
`Z_F` has a simple pole at `T = 1`.

If `k' / k` is a finite extension whose degree `r` divides `δ`, every place of `F` of degree `d`
splits into `r` places of degree `d / r` in the constant field extension `F' = F · k'`. On zeta
series this is `Z_{F'}(T ^ r) = Z_F(T) ^ r`, which this file proves by comparing logarithmic
derivatives: `T Z'/Z` is the generating series of the point counts, and `N_n(F') = N_{rn}(F)`.

**F. K. Schmidt's theorem** follows: `δ = 1`, so `F` has a divisor of degree one. Take `r = δ`.
The left side `Z_{F'}(T ^ δ)` has a simple pole at `T = 1`, by the rationality above for `F'`,
while `Z_F(T) ^ δ` has a pole of order `δ` there. Cleared of denominators, this is an identity of
integer polynomials comparing the multiplicity of the root `1`. The theorem does not produce a
rational place: in genus at least two a curve over a finite field can have none.

## Main results

* `TauCeti.effectiveDivisorCount_eq_zero_of_not_dvd`, `TauCeti.pointCount_eq_zero_of_not_dvd`:
  `A_n = 0` and `N_n = 0` unless the index divides `n`.
* `TauCeti.natCard_sub_one_mul_effectiveDivisorCount_of_index_dvd`:
  `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` for `n ≥ 2g - 1` divisible by the index.
* `TauCeti.exists_zetaSeries_mul_eq_coe`: `Z_F(T) (1 - T ^ δ) (1 - q ^ δ T ^ δ)` is a polynomial
  `R` with `(q - 1) R(1) = h (q ^ δ - 1)`.
* `TauCeti.expand_zetaSeries_eq_pow_of_constantCompositum_eq_top`: `Z_{F · k'}(T ^ r) = Z_F(T) ^ r`
  when `r = [k' : k]` divides the index.
* `TauCeti.index_eq_one_of_finite`, `TauCeti.exists_divisor_degree_eq_one`,
  `TauCeti.Divisor.degree_surjective`: F. K. Schmidt's theorem.

## References

* P. Roquette, *Class field theory in characteristic p, its origin and development*, §4.3.3,
  p. 26 (F. K. Schmidt's theorem and its zeta-function proof).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section V.1, Lemma 5.1.9 and the proof of Corollary 5.1.11.
-/

public section

open PowerSeries

namespace TauCeti

open AlgebraicGeometry Divisor

universe u u' v v'

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-! ### Counts in degrees prime to the index -/

/-- There is no place of a degree that the index does not divide. -/
theorem placeCount_eq_zero_of_not_dvd (hF : IsFunctionField k F) {d : ℕ}
    (hd : ¬ index k F ∣ d) : placeCount k F d = 0 := by
  have h : {P : Place k F | P.degree = d} = ∅ :=
    Set.eq_empty_of_forall_notMem fun P (hP : P.degree = d) ↦ hd (hP ▸ P.index_dvd_degree hF)
  rw [placeCount_def, h, Set.ncard_empty]

/-- The weighted place count `N_n` vanishes unless the index divides `n`: a place of degree
dividing `n` has degree divisible by the index. -/
theorem pointCount_eq_zero_of_not_dvd (hF : IsFunctionField k F) {n : ℕ}
    (hn : ¬ index k F ∣ n) : pointCount k F n = 0 := by
  rw [pointCount_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [placeCount_eq_zero_of_not_dvd hF fun h ↦ hn (h.trans (Nat.dvd_of_mem_divisors hd)),
    mul_zero]

/-- There is no effective divisor of a degree that the index does not divide. -/
theorem effectiveDivisorCount_eq_zero_of_not_dvd (hF : IsFunctionField k F) {n : ℕ}
    (hn : ¬ index k F ∣ n) : effectiveDivisorCount k F n = 0 := by
  have h : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun D hD ↦
      hn (Int.natCast_dvd_natCast.mp (hD.2 ▸ index_dvd_degree hF D))
  rw [effectiveDivisorCount_def, h, Set.ncard_empty]

/-! ### Rationality in terms of the index -/

/-- **Effective divisor counts in large degree, in terms of the index**: over an exact constant
field with `q` elements, if `n ≥ 2g - 1` and the index divides `n`, then

`(q - 1) · A_n = h · (q ^ (n + 1 - g) - 1)`,

since the divisor classes of degree `n` form a coset of `Cl⁰(F)`. -/
theorem natCard_sub_one_mul_effectiveDivisorCount_of_index_dvd (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {n : ℕ} (hn : 2 * (genus k F : ℤ) - 1 ≤ n)
    (hd : index k F ∣ n) :
    (Nat.card k - 1) * effectiveDivisorCount k F n =
      classNumber hF * (Nat.card k ^ (n + 1 - genus k F) - 1) := by
  obtain ⟨D, hD⟩ := (index_dvd_iff_exists_degree_eq hF).mp (Int.natCast_dvd_natCast.mpr hd)
  rw [natCard_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le hF hex hn,
    natCard_preimage_degreeClass_singleton hF hD]

/-- The telescoping sum `∑_{i < m + δ} (y_i - y_{i - δ}) = ∑_{m ≤ i < m + δ} y_i`, with
`y_{i - δ}` read as zero for `i < δ`. -/
private theorem sum_range_sub_ite_eq (y : ℕ → ℤ) (m δ : ℕ) :
    ∑ i ∈ Finset.range (m + δ), (y i - if δ ≤ i then y (i - δ) else 0) =
      ∑ i ∈ Finset.range δ, y (m + i) := by
  have hshift : ∑ i ∈ Finset.range (m + δ), (if δ ≤ i then y (i - δ) else 0) =
      ∑ i ∈ Finset.range m, y i := by
    rw [add_comm m δ, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by simpa using hi), zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rw [Finset.sum_sub_distrib, hshift, Finset.sum_range_add, add_sub_cancel_left]

/-- The coefficients of `Z_F(T) (1 - c T ^ δ)`, for `δ` the index: `A_n - c A_{n - δ}`, with
`A_{n - δ}` read as zero for `n < δ`. -/
private theorem coeff_zetaSeries_mul_one_sub_C_mul_X_pow (c : ℤ) (n : ℕ) :
    coeff n (zetaSeries k F * (1 - C c * X ^ index k F)) =
      effectiveDivisorCount k F n -
        if index k F ≤ n then c * effectiveDivisorCount k F (n - index k F) else 0 := by
  rw [mul_sub, mul_one, map_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_zetaSeries]
  split_ifs <;> simp

/-- The coefficients of `Z_F(T) (1 - c T ^ δ)` vanish in degrees that the index `δ` does not
divide. -/
private theorem coeff_zetaSeries_mul_one_sub_C_mul_X_pow_of_not_dvd (hF : IsFunctionField k F)
    (c : ℤ) {n : ℕ} (hn : ¬ index k F ∣ n) :
    coeff n (zetaSeries k F * (1 - C c * X ^ index k F)) = 0 := by
  rw [coeff_zetaSeries_mul_one_sub_C_mul_X_pow, effectiveDivisorCount_eq_zero_of_not_dvd hF hn]
  split_ifs with h
  · rw [effectiveDivisorCount_eq_zero_of_not_dvd hF fun hd ↦ hn (by
      simpa [Nat.sub_add_cancel h] using hd.add (dvd_refl _))]
    simp
  · simp

/-- Above degree `δ (2g + 1)`, in degrees divisible by the index `δ`, the coefficients of
`Z_F(T) (1 - q ^ δ T ^ δ)` are constant: `(q - 1)` times each is `h (q ^ δ - 1)`. -/
private theorem natCard_sub_one_mul_coeff_zetaSeries_mul_one_sub_C_mul_X_pow
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k] {n : ℕ}
    (hd : index k F ∣ n) (hn : index k F * (2 * genus k F) + index k F ≤ n) :
    ((Nat.card k : ℤ) - 1) *
        coeff n (zetaSeries k F * (1 - C ((Nat.card k : ℤ) ^ index k F) * X ^ index k F)) =
      classNumber hF * ((Nat.card k : ℤ) ^ index k F - 1) := by
  set δ := index k F
  have hM : 2 * genus k F ≤ δ * (2 * genus k F) := Nat.le_mul_of_pos_left _ (index_pos hF)
  -- `(q - 1) A_m = h (q ^ (m + 1 - g) - 1)` in degrees `m ≥ 2g` divisible by `δ`.
  have hlarge {m : ℕ} (hdm : δ ∣ m) (hm : δ * (2 * genus k F) ≤ m) :
      ((Nat.card k : ℤ) - 1) * effectiveDivisorCount k F m =
        classNumber hF * ((Nat.card k : ℤ) ^ (m + 1 - genus k F) - 1) := by
    have h := natCard_sub_one_mul_effectiveDivisorCount_of_index_dvd hF hex (n := m)
      (by omega) hdm
    have hq : 1 ≤ Nat.card k := Finite.one_lt_card.le
    have h1 : 1 ≤ Nat.card k ^ (m + 1 - genus k F) := Nat.one_le_pow _ _ (by omega)
    zify [hq, h1] at h
    exact h
  rw [coeff_zetaSeries_mul_one_sub_C_mul_X_pow, ite_eq_left (by omega)]
  have h₁ := hlarge hd (by omega)
  have h₂ := hlarge (Nat.dvd_sub hd (dvd_refl δ)) (by omega)
  rw [show n + 1 - genus k F = δ + (n - δ + 1 - genus k F) by omega, pow_add] at h₁
  linear_combination h₁ - (Nat.card k : ℤ) ^ δ * h₂

/-- **The zeta series is rational, in terms of the index**: over an exact constant field with
`q` elements, with index `δ` and class number `h`,

`Z_F(T) (1 - T ^ δ) (1 - q ^ δ T ^ δ) = R(T)`

for a polynomial `R ∈ ℤ[T]` with `(q - 1) R(1) = h (q ^ δ - 1)`. In particular `R(1) ≠ 0`, so
`Z_F` has a simple pole at `T = 1`. -/
theorem exists_zetaSeries_mul_eq_coe (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] :
    ∃ R : Polynomial ℤ, zetaSeries k F * ((1 - X ^ index k F) *
        (1 - C ((Nat.card k : ℤ) ^ index k F) * X ^ index k F)) = (R : ℤ⟦X⟧) ∧
      ((Nat.card k : ℤ) - 1) * R.eval 1 =
        classNumber hF * ((Nat.card k : ℤ) ^ index k F - 1) := by
  classical
  set δ := index k F
  have hδ : 0 < δ := index_pos hF
  have hq0 : (Nat.card k : ℤ) - 1 ≠ 0 := by
    have : 1 < Nat.card k := Finite.one_lt_card
    omega
  set M := δ * (2 * genus k F)
  set Y := zetaSeries k F * (1 - C ((Nat.card k : ℤ) ^ δ) * X ^ δ) with hYdef
  have hY0 {n : ℕ} (hn : ¬ δ ∣ n) : coeff n Y = 0 :=
    coeff_zetaSeries_mul_one_sub_C_mul_X_pow_of_not_dvd hF _ hn
  have hYc {n : ℕ} (hd : δ ∣ n) (hn : M + δ ≤ n) :=
    natCard_sub_one_mul_coeff_zetaSeries_mul_one_sub_C_mul_X_pow hF hex hd hn
  -- Multiplying by `1 - T ^ δ` kills every coefficient from `M + 2δ` on.
  set B := zetaSeries k F * ((1 - X ^ δ) * (1 - C ((Nat.card k : ℤ) ^ δ) * X ^ δ)) with hBdef
  have hB (n : ℕ) : coeff n B = coeff n Y - if δ ≤ n then coeff (n - δ) Y else 0 := by
    rw [hBdef, mul_comm (1 - X ^ δ), ← mul_assoc, ← hYdef, mul_sub, mul_one, map_sub,
      coeff_mul_X_pow']
  have hB0 {n : ℕ} (hn : M + δ + δ ≤ n) : coeff n B = 0 := by
    have hδn : δ ≤ n := by omega
    have hdvd : δ ∣ n - δ ↔ δ ∣ n := by
      rw [← Nat.dvd_add_left (dvd_refl δ), Nat.sub_add_cancel hδn]
    rw [hB, ite_eq_left hδn]
    by_cases hd : δ ∣ n
    · refine (mul_right_inj' hq0).mp ?_
      rw [mul_sub, hYc hd (by omega), hYc (hdvd.mpr hd) (by omega), sub_self, mul_zero]
    · rw [hY0 hd, hY0 (hdvd.not.mpr hd), sub_zero]
  refine ⟨trunc (M + δ + δ) B, ?_, ?_⟩
  · ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · exact hB0 (by omega)
  · -- `R(1)` telescopes to the coefficient of `Y` in degree `M + δ`.
    have hMδ : δ ∣ M + δ := dvd_add (dvd_mul_right δ _) (dvd_refl δ)
    have heval : (trunc (M + δ + δ) B).eval 1 = coeff (M + δ) Y := by
      rw [Polynomial.eval, eval₂_trunc_eq_sum_range]
      simp only [RingHom.id_apply, one_pow, mul_one, hB]
      rw [sum_range_sub_ite_eq, Finset.sum_eq_single 0 (fun i hi hi0 ↦ hY0 fun hd ↦
          hi0 (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right hMδ).mp hd) (Finset.mem_range.mp hi)))
        fun h ↦ absurd (Finset.mem_range.mpr hδ) h, add_zero]
    rw [heval]
    exact hYc hMδ le_rfl

/-! ### Constant field extensions of degree dividing the index -/

section ConstantExtension

variable {k' : Type u'} {F' : Type v'} [Field k'] [Field F']
variable [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [Finite k']

/-- **The zeta series of a constant field extension of degree dividing the index**: if `k` is
finite and the exact constant field of `F`, and `F' = F · k'` for an extension `k' / k` whose
degree `r` divides the index of `F`, then `Z_{F'}(T ^ r) = Z_F(T) ^ r`.

This is the Euler product read through the splitting law: every place of `F` of degree `d` splits
into `r` places of degree `d / r` of `F'`. -/
theorem expand_zetaSeries_eq_pow_of_constantCompositum_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤)
    (hr : Module.finrank k k' ∣ index k F) :
    expand (Module.finrank k k') Module.finrank_pos.ne' (zetaSeries k' F') =
      zetaSeries k F ^ Module.finrank k k' := by
  set r := Module.finrank k k' with hrdef
  have hr0 : r ≠ 0 := Module.finrank_pos.ne'
  have : Finite k := Finite.of_injective _ (algebraMap k k').injective
  have hF' := hF.of_constantCompositum_eq_top h
  set S := mk fun n ↦ (pointCount k F n : ℤ) with hSdef
  -- The point counts of `F'` are those of `F` in degrees divisible by `r`, and the others vanish.
  have hS : expand r hr0 (mk fun n ↦ (pointCount k' F' n : ℤ)) = S := by
    ext n
    simp only [coeff_expand, hSdef, coeff_mk]
    split_ifs with hn
    · obtain ⟨m, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hr0),
        pointCount_eq_pointCount_finrank_mul_of_constantCompositum_eq_top hF hex h]
    · rw [pointCount_eq_zero_of_not_dvd hF fun hd ↦ hn (hr.trans hd), Nat.cast_zero]
  refine eq_of_X_mul_derivative_eq_mul (P := (r : ℤ⟦X⟧) * S) ?_ ?_ ?_ ?_
  · rw [map_mul, hSdef, ← coeff_zero_eq_constantCoeff_apply (mk _), coeff_mk, pointCount_zero,
      Nat.cast_zero, mul_zero]
  · rw [X_mul_derivative_expand, X_mul_derivative_zetaSeries hF', map_mul, hS]
    ring
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero hr0
    rw [Derivation.leibniz_pow, ← hrdef, hs, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    linear_combination ((s + 1 : ℕ) : ℤ⟦X⟧) * zetaSeries k F ^ s *
      X_mul_derivative_zetaSeries hF
  · rw [constantCoeff_expand, constantCoeff_zetaSeries hF', map_pow, constantCoeff_zetaSeries hF,
      one_pow]

end ConstantExtension

/-! ### F. K. Schmidt's theorem -/

/-- `(1 - T ^ m) (1 - c T ^ m) = (1 - T) · w(T)` with `w(1) = m (1 - c)`, for the denominators of
zeta series. -/
private theorem one_sub_X_pow_mul_eq (m : ℕ) (c : ℤ) :
    ((1 - Polynomial.X ^ m) * (1 - Polynomial.C c * Polynomial.X ^ m) : Polynomial ℤ) =
      (1 - Polynomial.X) * ((∑ i ∈ Finset.range m, Polynomial.X ^ i) *
        (1 - Polynomial.C c * Polynomial.X ^ m)) ∧
      ((∑ i ∈ Finset.range m, Polynomial.X ^ i) *
        (1 - Polynomial.C c * Polynomial.X ^ m) : Polynomial ℤ).eval 1 = m * (1 - c) := by
  refine ⟨?_, by simp⟩
  rw [← mul_assoc, mul_comm (1 - Polynomial.X), geom_sum_mul_neg]

/-- Comparing the multiplicity of the root `T = 1`: if `R(1) ≠ 0`, `m' ≠ 0`, `c' ≠ 1` and
`R ^ δ (1 - T ^ m') (1 - c' T ^ m') = R₁ ((1 - T ^ m) (1 - c T ^ m)) ^ δ`, then `δ ≤ 1`, since
the root is simple on the left and has multiplicity at least `δ` on the right. -/
private theorem le_one_of_pow_mul_eq {δ m m' : ℕ} {c c' : ℤ} {R R₁ : Polynomial ℤ}
    (hm' : m' ≠ 0) (hc' : c' ≠ 1) (hR : R.eval 1 ≠ 0)
    (h : R ^ δ * ((1 - Polynomial.X ^ m') * (1 - Polynomial.C c' * Polynomial.X ^ m')) =
      R₁ * ((1 - Polynomial.X ^ m) * (1 - Polynomial.C c * Polynomial.X ^ m)) ^ δ) :
    δ ≤ 1 := by
  obtain ⟨hD, -⟩ := one_sub_X_pow_mul_eq m c
  obtain ⟨hD', hw'⟩ := one_sub_X_pow_mul_eq m' c'
  rw [hD, hD'] at h
  set w := (∑ i ∈ Finset.range m, Polynomial.X ^ i) * (1 - Polynomial.C c * Polynomial.X ^ m)
  set w' := (∑ i ∈ Finset.range m', Polynomial.X ^ i) *
    (1 - Polynomial.C c' * Polynomial.X ^ m')
  set u : Polynomial ℤ := 1 - Polynomial.X with hudef
  have hu : u ≠ 0 := sub_ne_zero.mpr (Polynomial.X_ne_C 1).symm
  have hu1 : u.eval 1 = 0 := by rw [hudef, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, sub_self]
  clear_value u w w'
  by_contra! hδ
  obtain ⟨s, rfl⟩ : ∃ s, δ = s + 2 := ⟨δ - 2, by omega⟩
  -- Cancel one factor `1 - T` and evaluate at `T = 1`.
  have hcancel : R ^ (s + 2) * w' = R₁ * (u ^ (s + 1) * w ^ (s + 2)) :=
    mul_left_cancel₀ hu (by linear_combination h)
  have h1 := congrArg (Polynomial.eval 1) hcancel
  rw [Polynomial.eval_mul, Polynomial.eval_pow, hw', Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, hu1, zero_pow (Nat.succ_ne_zero s), zero_mul, mul_zero] at h1
  have hm'0 : (m' : ℤ) ≠ 0 := by exact_mod_cast hm'
  exact mul_ne_zero (pow_ne_zero _ hR) (mul_ne_zero hm'0 (sub_ne_zero.mpr hc'.symm)) h1

/-- **F. K. Schmidt's theorem**: an algebraic function field over a finite exact constant field
has index one. -/
theorem index_eq_one_of_finite (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] : index k F = 1 := by
  set δ := index k F with hδdef
  have hδ : 0 < δ := index_pos hF
  -- The constant field extension `F' = F · k'` of degree `δ`; its constant field `k'` is exact.
  obtain ⟨F', k', _, -, -, hsf, htop⟩ :=
    exists_finiteDimensional_normal_splits_constantCompositum_eq_top F
      (Polynomial.X ^ Nat.card k ^ δ - Polynomial.X : Polynomial k)
  have hr : Module.finrank k k' = δ :=
    (Polynomial.IsSplittingField.algEquiv k' _).toLinearEquiv.finrank_eq.trans
      (finrank_splittingField_X_pow_card_pow_sub_X hδ.ne')
  have : Finite k' := Module.finite_of_finite k
  have hF' := hF.of_constantCompositum_eq_top htop
  have hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex htop
  -- `Z_F (1 - T ^ δ) (1 - q ^ δ T ^ δ) = R` with `R(1) ≠ 0`, and similarly for `F'`.
  obtain ⟨R, hR, hR1⟩ := exists_zetaSeries_mul_eq_coe hF hex
  obtain ⟨R', hR', -⟩ := exists_zetaSeries_mul_eq_coe hF' hex'
  rw [← hδdef] at hR hR1
  have hq : 1 < (Nat.card k : ℤ) := by exact_mod_cast Finite.one_lt_card
  have hR10 : R.eval 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR1
    have hc : 1 < (Nat.card k : ℤ) ^ δ := one_lt_pow₀ hq hδ.ne'
    have hh : (0 : ℤ) < classNumber hF := by exact_mod_cast classNumber_pos hF
    nlinarith
  -- Expanding the identity for `F'` by `T ↦ T ^ δ` gives one for `Z_F ^ δ = Z_{F'}(T ^ δ)`.
  have hZ : expand δ hδ.ne' (zetaSeries k' F') = zetaSeries k F ^ δ := by
    have key := expand_zetaSeries_eq_pow_of_constantCompositum_eq_top hF hex htop (hr ▸ dvd_rfl)
    simp only [hr] at key
    exact key
  have hexp := congrArg (expand δ hδ.ne') hR'
  rw [map_mul, hZ, expand_coe] at hexp
  -- As integer polynomials, `R ^ δ D'(T ^ δ) = R'(T ^ δ) D ^ δ`: compare the roots at `T = 1`.
  refine le_antisymm (le_one_of_pow_mul_eq (R₁ := Polynomial.expand ℤ δ R')
    (m := δ) (c := (Nat.card k : ℤ) ^ δ) (m' := δ * index k' F')
    (c' := (Nat.card k' : ℤ) ^ index k' F') (Nat.mul_ne_zero hδ.ne' (index_pos hF').ne')
    (one_lt_pow₀ (by exact_mod_cast Finite.one_lt_card) (index_pos hF').ne').ne' hR10 ?_) hδ
  refine Polynomial.coe_injective (R := ℤ) ?_
  push_cast
  rw [← hR, ← hexp, mul_pow]
  simp only [map_mul, map_sub, map_one, map_pow, expand_X, expand_C, ← pow_mul]
  ring

/-- **A function field over a finite field has a divisor of degree one** (F. K. Schmidt), when
`k` is its exact constant field. This is not a place of degree one: in genus at least two there
need not be one. Exactness of constants is needed: every place, hence every divisor, has degree
divisible by the degree over `k` of the full constant field. -/
theorem exists_divisor_degree_eq_one (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] : ∃ D : Divisor k F, Divisor.degree D = 1 :=
  index_eq_one_iff.mp (index_eq_one_of_finite hF hex)

/-- **The degree map of a function field over a finite exact constant field is onto `ℤ`.** -/
theorem Divisor.degree_surjective (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] : Function.Surjective (Divisor.degree (k := k) (F := F)) := by
  obtain ⟨D, hD⟩ := exists_divisor_degree_eq_one hF hex
  exact fun n ↦ ⟨n • D, by rw [map_zsmul, hD, zsmul_one, Int.cast_id]⟩

end TauCeti
