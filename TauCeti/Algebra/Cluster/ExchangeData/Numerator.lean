/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Basic
public import TauCeti.Algebra.Cluster.ExponentLattice
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Order.Ring.PosPart.Int

/-!
# Formal exchange exponents and numerators

From exchange data `d : ExchangeData 𝕂 row` and a coefficient system `c : CoefficientSystem 𝕂 R`,
each mutable direction `k : K` determines formal Laurent exponents `d.exchangeExponent k l : I →₀ ℤ`
(`0 ≤ l ≤ r_k`) and the formal exchange numerator
$$P_k = \sum_{l = 0}^{r_k} \varphi(h_{k,l}) (M_k^+)^l (M_k^-)^{r_k - l}$$
in `LaurentRing R {i : I // i ≠ row k}` prior to any choice of ambient field or cluster chart.

Under `d.mutation c k`, reversing `H_k` and negating `β_k` swaps `M_k^+` and `M_k^-`, leaving
`d.exchangeNumerator c k` invariant (`exchangeNumerator_mutation_self`). On nonzero columns the
exponents `d.exchangeExponent k l` for `l ≤ r_k` are pairwise distinct, so `P_k ≠ 0` over any
nontrivial `R`; on zero columns `P_k` reduces to the scalar `d.valueAtOne c k`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  §2 and §4.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2.
* L. Chekhov and M. Shapiro, *Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*, Int. Math. Res. Not. 2014 (2014), §2.1, (2.4).
* T. Nakanishi, *Structure of seeds in generalized cluster algebras*, Pacific J. Math. 277 (2015),
  §2, (2.5).
-/

public section

namespace TauCeti

namespace ExchangeData

section Exponents

variable {𝕂 𝕂' : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
  {I K : Type*} {row : K ↪ I}

/-- The formal Laurent exponent `α_{k,l} ∈ I →₀ ℤ` of the `l`-th term of the exchange relation in
direction `k`: `-1` at `row k`, and `l * (β_k i)⁺ + (r_k - l) * (β_k i)⁻` at every `i ≠ row k`. -/
noncomputable def exchangeExponent [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) (l : ℕ) : I →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦
    l * (d.dividedColumn k i)⁺ + ((d.polynomial k).degree - l : ℕ) * (d.dividedColumn k i)⁻) +
    Finsupp.single (row k) (-1)

@[simp]
theorem exchangeExponent_apply_row_self [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) (l : ℕ) : d.exchangeExponent k l (row k) = -1 := by
  simp [exchangeExponent, Finsupp.coe_equivFunOnFinite_symm]

theorem exchangeExponent_apply_of_ne [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) (l : ℕ) {i : I} (hi : i ≠ row k) :
    d.exchangeExponent k l i =
      l * (d.dividedColumn k i)⁺ + ((d.polynomial k).degree - l : ℕ) * (d.dividedColumn k i)⁻ := by
  simp [exchangeExponent, Finsupp.coe_equivFunOnFinite_symm, hi]

theorem exchangeExponent_apply [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) (l : ℕ) (i : I) [Decidable (i = row k)] :
    d.exchangeExponent k l i =
      if i = row k then -1
      else l * (d.dividedColumn k i)⁺ +
        ((d.polynomial k).degree - l : ℕ) * (d.dividedColumn k i)⁻ := by
  by_cases hi : i = row k <;> simp [hi, exchangeExponent_apply_of_ne]

/-- Every coordinate other than the selected one has a nonnegative exchange exponent. -/
theorem exchangeExponent_nonneg_of_ne [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) (l : ℕ) {i : I} (hi : i ≠ row k) : 0 ≤ d.exchangeExponent k l i := by
  rw [d.exchangeExponent_apply_of_ne k l hi]
  exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (posPart_nonneg _))
    (mul_nonneg (Int.natCast_nonneg _) (negPart_nonneg _))

/-- Below the leading degree, the exchange exponent is at least one at every row where
the selected divided column is negative. -/
theorem one_le_exchangeExponent_apply_of_dividedColumn_neg [Finite I]
    (d : ExchangeData 𝕂 row) {k : K} {i : I} (hi : d.dividedColumn k i < 0)
    {l : ℕ} (hl : l < (d.polynomial k).degree) :
    1 ≤ d.exchangeExponent k l i := by
  have hne : i ≠ row k := fun he ↦ hi.ne (he ▸ d.dividedColumn_row_self k)
  rw [d.exchangeExponent_apply_of_ne k l hne, posPart_eq_zero.mpr hi.le, mul_zero, zero_add,
    negPart_eq_neg.mpr hi.le]
  exact Int.add_one_le_of_lt (mul_pos (Int.natCast_pos.mpr (Nat.sub_pos_of_lt hl)) (neg_pos.mpr hi))

/-- At a negative divided-column entry, a below-leading exchange exponent stays in the
pair halfspace after clearing its mutable denominator and subtracting one from that entry. -/
theorem neg_single_add_exchangeExponent_add_single_mem_pairHalfspace [Finite I]
    (d : ExchangeData 𝕂 row) {k j : K} (h : d.dividedColumn k (row j) < 0)
    {l : ℕ} (hl : l < (d.polynomial k).degree) :
    -Finsupp.single (row j) 1 + (d.exchangeExponent k l + Finsupp.single (row k) 1) ∈
      pairHalfspace (row k) (row j) := by
  have hjk : row j ≠ row k := fun he ↦ h.ne (he ▸ d.dividedColumn_row_self k)
  refine mem_pairHalfspace.mpr ⟨by simp [hjk.symm], ?_⟩
  simpa [hjk, neg_add_eq_sub, sub_nonneg] using
    d.one_le_exchangeExponent_apply_of_dividedColumn_neg h hl

/-- Adding the selected coordinate's unit exponent makes every entry of an exchange exponent
nonnegative. -/
theorem exchangeExponent_add_single_nonneg [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) (l : ℕ) (i : I) :
    0 ≤ (d.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) i := by
  obtain rfl | hi := eq_or_ne i (row k)
  · simp
  · simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero] using
      d.exchangeExponent_nonneg_of_ne k l hi

/-- Successive exchange exponents are spaced by the divided column. -/
theorem exchangeExponent_eq_add_smul_dividedColumnVector [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) {l : ℕ} (hl : l ≤ (d.polynomial k).degree) :
    d.exchangeExponent k l = d.exchangeExponent k 0 + (l : ℤ) • d.dividedColumnVector k := by
  ext i
  by_cases hi : i = row k
  · subst i
    simp
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, dividedColumnVector_apply,
      exchangeExponent_apply_of_ne d k _ hi, Nat.cast_sub hl, Nat.sub_zero, Nat.cast_zero, zero_mul,
      zero_add]
    have h := posPart_sub_negPart (d.dividedColumn k i)
    linear_combination (l : ℤ) * h

/-- The constant-term monomial, after restoring the old coordinate, is supported on the
divided column. -/
theorem support_exchangeExponent_zero_add_single_subset [Finite I]
    (d : ExchangeData 𝕂 row) (k : K) :
    (d.exchangeExponent k 0 + Finsupp.single (row k) 1).support ⊆
      (d.dividedColumnVector k).support := by
  classical
  intro i hi
  rw [Finsupp.mem_support_iff] at hi ⊢
  intro hβ
  apply hi
  by_cases h : i = row k
  · subst i
    simp
  · simp [Finsupp.single_eq_of_ne h, exchangeExponent_apply_of_ne d k 0 h,
      d.dividedColumnVector_apply k i ▸ hβ]

/-- Each exchange exponent is the selected column of the left mutation factor plus
its term index times the divided exchange column. -/
theorem exchangeExponent_eq_matrixMutationLeft_col_add [Finite I] [DecidableEq I]
    (d : ExchangeData 𝕂 row) (k : K) {l : ℕ} (hl : l ≤ (d.polynomial k).degree) :
    d.exchangeExponent k l =
      Finsupp.equivFunOnFinite.symm ((matrixMutationLeft row d.exchange.matrix k 1).col (row k)) +
        (l : ℤ) • Finsupp.equivFunOnFinite.symm (d.dividedColumn k) := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm,
    smul_eq_mul, Matrix.col_apply, matrixMutationLeft_apply_col, neg_one_mul, posPart_neg]
  by_cases hi : i = row k
  · subst i
    simp
  · rw [d.exchangeExponent_apply_of_ne k l hi, ite_eq_right hi, Nat.cast_sub hl,
      negPart_eq_mul_ediv (d.degree_pos_int k).le (d.degree_dvd i k), ← d.dividedColumn_def]
    linear_combination (l : ℤ) * posPart_sub_negPart (d.dividedColumn k i)

/-- Equal exchange matrices and equal degrees in direction `k` give equal exchange exponents. -/
theorem exchangeExponent_congr [Finite I] (d : ExchangeData 𝕂 row) {d' : ExchangeData 𝕂' row}
    {k : K} (hm : d.exchange.matrix = d'.exchange.matrix)
    (hd : (d.polynomial k).degree = (d'.polynomial k).degree) (l : ℕ) :
    d.exchangeExponent k l = d'.exchangeExponent k l := by
  classical
  ext i
  simp only [exchangeExponent_apply, hd, d.dividedColumn_congr hm hd]

/-- The `l`-th exchange exponent plus the unit vector at `row k` equals `l` times the divided
column plus the degree times its negative part. -/
theorem exchangeExponent_add_single [Finite I] (d : ExchangeData 𝕂 row) (k : K) {l : ℕ}
    (hl : l ≤ (d.polynomial k).degree) :
    d.exchangeExponent k l + Finsupp.single (row k) 1 =
      (l : ℤ) • d.dividedColumnVector k +
        ((d.polynomial k).degree : ℤ) •
          Finsupp.equivFunOnFinite.symm (fun i ↦ (d.dividedColumn k i)⁻) := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm,
    dividedColumnVector_apply, smul_eq_mul]
  obtain rfl | hi := eq_or_ne i (row k)
  · simp
  · rw [d.exchangeExponent_apply_of_ne k l hi, Finsupp.single_eq_of_ne hi, Nat.cast_sub hl]
    linear_combination (l : ℤ) * posPart_sub_negPart (d.dividedColumn k i)

/-- At the leading term of the exchange polynomial, the off-row exponent equals the positive part
of the exchange matrix entry. -/
@[simp]
theorem exchangeExponent_degree_apply_of_ne [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) {i : I} (hi : i ≠ row k) :
    d.exchangeExponent k (d.polynomial k).degree i = (d.exchange.matrix i k)⁺ := by
  rw [d.exchangeExponent_apply_of_ne _ _ hi, ← d.mul_dividedColumn]
  simp [posPart_def, mul_max_of_nonneg _ _ (d.degree_pos_int k).le]

/-- When column `k` has a nonzero entry, the formal Laurent exponents `d.exchangeExponent k l` for
`0 ≤ l ≤ r_k` are pairwise distinct. -/
theorem injOn_exchangeExponent_of_matrix_ne_zero [Finite I] (d : ExchangeData 𝕂 row)
    {k : K} {i : I} (hi : d.exchange.matrix i k ≠ 0) :
    Set.InjOn (d.exchangeExponent k) {l | l ≤ (d.polynomial k).degree} := by
  intro l₁ hl₁ l₂ hl₂ h
  have hβ : d.dividedColumn k i ≠ 0 := (d.dividedColumn_eq_zero_iff k i).not.mpr hi
  have hi' : i ≠ row k := fun heq ↦ hβ (heq ▸ d.dividedColumn_row_self k)
  have eval_i := DFunLike.congr_fun h i
  rw [exchangeExponent_apply_of_ne d k l₁ hi', exchangeExponent_apply_of_ne d k l₂ hi',
    Nat.cast_sub hl₁, Nat.cast_sub hl₂] at eval_i
  have hsub : ((l₁ : ℤ) - l₂) * ((d.dividedColumn k i)⁺ - (d.dividedColumn k i)⁻) = 0 := by
    linear_combination eval_i
  simpa [posPart_sub_negPart, hβ, sub_eq_zero] using hsub

theorem exchangeExponent_val_injective_of_matrix_ne_zero [Finite I]
    (d : ExchangeData 𝕂 row) {k : K} {i : I} (hi : d.exchange.matrix i k ≠ 0) :
    Function.Injective (fun l : Fin ((d.polynomial k).degree + 1) ↦
      d.exchangeExponent k l.val) := fun l₁ l₂ h ↦
  Fin.ext <| d.injOn_exchangeExponent_of_matrix_ne_zero hi (Nat.lt_succ_iff.mp l₁.isLt)
    (Nat.lt_succ_iff.mp l₂.isLt) h

theorem exchangeExponent_mutation_self {R : Type*} [CommSemiring R] [Finite I]
    [DecidableEq I] [DecidableEq K] (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row)
    {k : K} {l : ℕ} (hl : l ≤ (d.polynomial k).degree) :
    (d.mutation c k).exchangeExponent k l =
      d.exchangeExponent k ((d.polynomial k).degree - l) := by
  ext i
  by_cases hi : i = row k <;>
    simp [hi, exchangeExponent_apply_of_ne, posPart_neg, negPart_neg, Nat.sub_sub_self hl, add_comm]

/-- Erasing the changed row from a different mutated divided column leaves the old column
plus a shift along the constant-term exponent and the divided column of direction `k`. -/
theorem dividedColumn_mutation_erase {R : Type*} [CommSemiring R] [Finite I]
    [DecidableEq I] [DecidableEq K] (d : ExchangeData 𝕂 row) (c : CoefficientSystem 𝕂 R)
    {k j : K} (hj : j ≠ k) :
    let b := d.dividedColumn j (row k)
    (Finsupp.equivFunOnFinite.symm ((d.mutation c k).dividedColumn j)).erase (row k) =
      Finsupp.equivFunOnFinite.symm (d.dividedColumn j) + b • d.exchangeExponent k 0 +
        ((d.polynomial k).degree * b⁺ : ℤ) • Finsupp.equivFunOnFinite.symm (d.dividedColumn k) := by
  dsimp only
  ext i
  by_cases hi : i = row k
  · simp [hi, Finsupp.coe_equivFunOnFinite_symm]
  · simp only [Finsupp.erase_ne hi, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.coe_equivFunOnFinite_symm, dividedColumn_mutation, hi, hj, or_self,
      ite_false, d.exchangeExponent_apply_of_ne k 0 hi, Nat.cast_zero, zero_mul,
      Nat.sub_zero, zero_add, smul_eq_mul]
    have h₁ := posPart_sub_negPart (d.dividedColumn k i)
    have h₂ := posPart_sub_negPart (d.dividedColumn j (row k))
    linear_combination ((d.polynomial k).degree : ℤ) * (d.dividedColumn j (row k))⁺ * h₁ +
      ((d.polynomial k).degree : ℤ) * (d.dividedColumn k i)⁻ * h₂

/-- Mutating in a different direction with zero entry in the selected column fixes its
formal exchange exponents. -/
theorem exchangeExponent_mutation_of_matrix_row_eq_zero {R : Type*} [CommSemiring R] [Finite I]
    [DecidableEq I] [DecidableEq K] (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row)
    {k j : K} (hj : j ≠ k) (h0 : d.exchange.matrix (row k) j = 0) (l : ℕ) :
    (d.mutation c k).exchangeExponent j l = d.exchangeExponent j l := by
  have hβ : d.dividedColumn j (row k) = 0 := (d.dividedColumn_eq_zero_iff j (row k)).mpr h0
  have hcol (i : I) : (d.mutation c k).dividedColumn j i = d.dividedColumn j i := by
    by_cases hi : i = row k
    · subst i
      simp [hβ]
    · simp [dividedColumn_mutation, hi, hj, hβ]
  ext i
  by_cases hi : i = row j
  · subst i
    simp
  · rw [exchangeExponent_apply_of_ne _ _ _ hi, exchangeExponent_apply_of_ne _ _ _ hi,
      hcol, mutation_polynomial, degree_mutatedPolynomial]

/-- For a positive interaction, transporting the mutated exchange exponents by the signed
lattice map with sign `-1` shifts all exponents of the second exchange by the same vector. -/
theorem latticeMutation_exchangeExponent_mutation_sub_eq {R : Type*} [CommSemiring R] [Fintype I]
    [DecidableEq I] [DecidableEq K] {d : ExchangeData 𝕂 row} (c : CoefficientSystem 𝕂 R)
    {k j : K} (h : 0 < d.dividedColumn j (row k))
    {l : ℕ} (hl : l ≤ (d.polynomial j).degree) :
    latticeMutation row d.exchange.matrix k (-1) ((d.mutation c k).exchangeExponent j l) -
        d.exchangeExponent j l =
      latticeMutation row d.exchange.matrix k (-1) ((d.mutation c k).exchangeExponent j 0) -
        d.exchangeExponent j 0 := by
  have hj := d.ne_of_dividedColumn_row_ne_zero h.ne'
  have hl' : l ≤ ((d.mutation c k).polynomial j).degree := by simpa using hl
  have hexponent (e : ExchangeData 𝕂 row) (he : l ≤ (e.polynomial j).degree) (i : I) :
      e.exchangeExponent j l i = e.exchangeExponent j 0 i + (l : ℤ) * e.dividedColumn j i := by
    simpa using DFunLike.congr_fun (e.exchangeExponent_eq_add_smul_dividedColumnVector j he) i
  -- Substitution changes the exponent in the selected row to the negative of its new value.
  -- In each other row its added term cancels the slope change from matrix mutation.
  ext i
  simp only [Finsupp.sub_apply]
  by_cases hi : i = row k
  · subst i
    simp only [latticeMutation_apply_row, hexponent d hl, hexponent _ hl',
      dividedColumn_mutation_row]
    ring
  · have hscale : ((d.polynomial k).degree : ℤ) * (d.dividedColumn k i)⁺ =
        (d.exchange.matrix i k)⁺ := by
      simpa only [exchangeExponent_apply_of_ne _ _ _ hi, Nat.sub_self, Nat.cast_zero,
        zero_mul, add_zero] using d.exchangeExponent_degree_apply_of_ne k hi
    have hcol : (d.mutation c k).dividedColumn j i = d.dividedColumn j i +
        (d.exchange.matrix i k)⁺ * d.dividedColumn j (row k) := by
      simp [dividedColumn_mutation, hi, hj, posPart_eq_self.mpr h.le,
        negPart_eq_zero.mpr h.le, hscale]
    rw [latticeMutation_apply, latticeMutation_apply]
    simp only [ite_eq_right hi, neg_neg, one_mul, hexponent d hl, hexponent _ hl',
      dividedColumn_mutation_row, hcol]
    ring

/-- The common shift of the transported exchange exponents vanishes at the row of the second
exchange. -/
theorem latticeMutation_exchangeExponent_mutation_sub_apply_row_eq_zero {R : Type*}
    [CommSemiring R] [Fintype I] [DecidableEq I] [DecidableEq K] {d : ExchangeData 𝕂 row}
    (c : CoefficientSystem 𝕂 R) {k j : K} (h : 0 < d.dividedColumn j (row k)) :
    (latticeMutation row d.exchange.matrix k (-1) ((d.mutation c k).exchangeExponent j 0) -
      d.exchangeExponent j 0) (row j) = 0 := by
  have hj := d.ne_of_dividedColumn_row_ne_zero h.ne'
  have hneg := (d.dividedColumn_row_pos_iff j k).mp h
  have hz := posPart_eq_zero.mpr ((d.dividedColumn_neg_iff k (row j)).mp hneg).le
  simp [latticeMutation_apply, row.injective.ne hj, hz]

theorem exchangeExponent_of_column_eq_zero [Finite I] (d : ExchangeData 𝕂 row) {k : K}
    (h0 : ∀ i, d.exchange.matrix i k = 0) (l : ℕ) :
    d.exchangeExponent k l = Finsupp.single (row k) (-1) := by
  ext i
  by_cases hi : i = row k <;>
    simp [hi, exchangeExponent_apply_of_ne, (d.dividedColumn_eq_zero_iff k i).mpr (h0 i)]

@[simp]
theorem exchangeExponent_map [Finite I] (ψ : 𝕂 →*₀ 𝕂')
    (d : ExchangeData 𝕂 row) (k : K) (l : ℕ) :
    (d.map ψ).exchangeExponent k l = d.exchangeExponent k l := by
  ext i
  by_cases hi : i = row k <;> simp [hi, exchangeExponent_apply_of_ne]

/-- Equality of mapped exchange data identifies the degrees of the original polynomials. -/
theorem degree_eq_of_map_eq {L : Type*} [CommMonoidWithZero L]
    {φ : 𝕂 →*₀ L} {ψ : 𝕂' →*₀ L} {d : ExchangeData 𝕂 row} {d' : ExchangeData 𝕂' row}
    (h : d.map φ = d'.map ψ) (k : K) :
    (d.polynomial k).degree = (d'.polynomial k).degree := by
  simpa only [map_polynomial, ExchangePolynomial.degree_map] using
    congrArg (fun e ↦ (e.polynomial k).degree) h

/-- Equality of mapped exchange data identifies the images of their polynomial coefficients. -/
theorem coeff_eq_of_map_eq {L : Type*} [CommMonoidWithZero L]
    {φ : 𝕂 →*₀ L} {ψ : 𝕂' →*₀ L} {d : ExchangeData 𝕂 row} {d' : ExchangeData 𝕂' row}
    (h : d.map φ = d'.map ψ) (k : K) (l : ℕ) :
    φ ((d.polynomial k).coeff l) = ψ ((d'.polynomial k).coeff l) := by
  simpa only [map_polynomial, ExchangePolynomial.coeff_map] using
    congrArg (fun e ↦ (e.polynomial k).coeff l) h

/-- Equality of mapped exchange data identifies their original exchange exponents. -/
theorem exchangeExponent_eq_of_map_eq [Finite I] {L : Type*} [CommMonoidWithZero L]
    {φ : 𝕂 →*₀ L} {ψ : 𝕂' →*₀ L} {d : ExchangeData 𝕂 row} {d' : ExchangeData 𝕂' row}
    (h : d.map φ = d'.map ψ) (k : K) (l : ℕ) :
    d.exchangeExponent k l = d'.exchangeExponent k l := by
  simpa only [exchangeExponent_map] using congrArg (fun e ↦ e.exchangeExponent k l) h

@[simp]
theorem exchangeExponent_reindex {I' K' : Type*} {row' : K' ↪ I'} [Finite I] [Finite I']
    (eI : I ≃ I') (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k))
    (d : ExchangeData 𝕂 row) (k' : K') (l : ℕ) :
    (reindex eI eK h d).exchangeExponent k' l =
      Finsupp.mapDomain eI (d.exchangeExponent (eK.symm k') l) := by
  classical
  ext i'
  simp [exchangeExponent_apply, Equiv.symm_apply_eq, h]

/-- Restricting an exchange exponent to the retained rows gives the exponent of the restricted
datum. -/
@[simp]
theorem comapDomain_exchangeExponent_restrictRows {I' : Type*} [Finite I] [Finite I']
    (e : I ↪ I') (d : ExchangeData 𝕂 (row.trans e)) (k : K) (l : ℕ) :
    Finsupp.comapDomain e (d.exchangeExponent k l) e.injective.injOn =
      (d.restrictRows e).exchangeExponent k l := by
  classical
  ext i
  simp only [Finsupp.comapDomain_apply, exchangeExponent_apply,
    restrictRows_dividedColumn, restrictRows_polynomial, Function.Embedding.trans_apply,
    e.injective.eq_iff]

end Exponents

/-! ### Formal exchange monomials and numerators -/

section Numerator

variable {𝕂 𝕂' : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
  {I K : Type*} {row : K ↪ I}

/-- The positive-part divided-column exponent `i ↦ (β_k i)⁺` on `{i : I // i ≠ row k}`. -/
noncomputable def posExponent [Finite I] (d : ExchangeData 𝕂 row) (k : K) :
    {i : I // i ≠ row k} →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (d.dividedColumn k i.val)⁺

/-- The negative-part divided-column exponent `i ↦ (β_k i)⁻` on `{i : I // i ≠ row k}`. -/
noncomputable def negExponent [Finite I] (d : ExchangeData 𝕂 row) (k : K) :
    {i : I // i ≠ row k} →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (d.dividedColumn k i.val)⁻

@[simp] theorem posExponent_apply [Finite I] (d : ExchangeData 𝕂 row) (k : K)
    (i : {i : I // i ≠ row k}) : d.posExponent k i = (d.dividedColumn k i.val)⁺ := (rfl)

@[simp] theorem negExponent_apply [Finite I] (d : ExchangeData 𝕂 row) (k : K)
    (i : {i : I // i ≠ row k}) : d.negExponent k i = (d.dividedColumn k i.val)⁻ := (rfl)

@[simp]
theorem posExponent_mutation_self {R : Type*} [CommSemiring R] [Finite I] [DecidableEq I]
    [DecidableEq K] (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    (d.mutation c k).posExponent k = d.negExponent k := by ext i; simp [posPart_neg]

@[simp]
theorem negExponent_mutation_self {R : Type*} [CommSemiring R] [Finite I] [DecidableEq I]
    [DecidableEq K] (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    (d.mutation c k).negExponent k = d.posExponent k := by ext i; simp [negPart_neg]

@[simp] theorem posExponent_map [Finite I] (ψ : 𝕂 →*₀ 𝕂') (d : ExchangeData 𝕂 row) (k : K) :
    (d.map ψ).posExponent k = d.posExponent k := by ext; simp

@[simp] theorem negExponent_map [Finite I] (ψ : 𝕂 →*₀ 𝕂') (d : ExchangeData 𝕂 row) (k : K) :
    (d.map ψ).negExponent k = d.negExponent k := by ext; simp

theorem posExponent_of_column_eq_zero [Finite I] (d : ExchangeData 𝕂 row) {k : K}
    (h0 : ∀ i, d.exchange.matrix i k = 0) : d.posExponent k = 0 := by
  ext i; simp [(d.dividedColumn_eq_zero_iff k i.val).mpr (h0 i.val)]

theorem negExponent_of_column_eq_zero [Finite I] (d : ExchangeData 𝕂 row) {k : K}
    (h0 : ∀ i, d.exchange.matrix i k = 0) : d.negExponent k = 0 := by
  ext i; simp [(d.dividedColumn_eq_zero_iff k i.val).mpr (h0 i.val)]

/-- Pushing `l • posExponent + (r_k - l) • negExponent` forward to `I →₀ ℤ` and subtracting the
`row k` basis vector recovers `d.exchangeExponent k l`. -/
theorem mapDomain_posExponent_add_negExponent [Finite I]
    (d : ExchangeData 𝕂 row) (k : K) (l : ℕ) :
    Finsupp.mapDomain (Subtype.val : {i : I // i ≠ row k} → I)
        (l • d.posExponent k + ((d.polynomial k).degree - l) • d.negExponent k) +
      Finsupp.single (row k) (-1) = d.exchangeExponent k l := by
  ext i
  by_cases hi : i = row k
  · subst hi
    simp [Finsupp.mapDomain_of_notMem_range (f := Subtype.val (p := (· ≠ row k))) _ (row k)
      (by simp)]
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨i, hi⟩]
    simp [exchangeExponent_apply_of_ne d k l hi, hi, nsmul_eq_mul]

/-- The positive-part monomial `M_k^+ = ∏_{i ≠ row k} X_i^{(β_k i)⁺}` in
`LaurentRing R {i : I // i ≠ row k}`. -/
noncomputable def posMonomial (R : Type*) [Semiring R] [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) : LaurentRing R {i : I // i ≠ row k} :=
  AddMonoidAlgebra.single (d.posExponent k) 1

/-- The negative-part monomial `M_k^- = ∏_{i ≠ row k} X_i^{(β_k i)⁻}` in
`LaurentRing R {i : I // i ≠ row k}`. -/
noncomputable def negMonomial (R : Type*) [Semiring R] [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) : LaurentRing R {i : I // i ≠ row k} :=
  AddMonoidAlgebra.single (d.negExponent k) 1

theorem posMonomial_def (R : Type*) [Semiring R] [Finite I] (d : ExchangeData 𝕂 row) (k : K) :
    d.posMonomial R k = AddMonoidAlgebra.single (d.posExponent k) 1 := (rfl)

theorem negMonomial_def (R : Type*) [Semiring R] [Finite I] (d : ExchangeData 𝕂 row) (k : K) :
    d.negMonomial R k = AddMonoidAlgebra.single (d.negExponent k) 1 := (rfl)

@[simp]
theorem posMonomial_mutation_self (R : Type*) {R₀ : Type*} [Semiring R] [CommSemiring R₀]
    [Finite I] [DecidableEq I] [DecidableEq K] (c : CoefficientSystem 𝕂 R₀)
    (d : ExchangeData 𝕂 row) (k : K) : (d.mutation c k).posMonomial R k = d.negMonomial R k := by
  simp [posMonomial_def, negMonomial_def]

@[simp]
theorem negMonomial_mutation_self (R : Type*) {R₀ : Type*} [Semiring R] [CommSemiring R₀]
    [Finite I] [DecidableEq I] [DecidableEq K] (c : CoefficientSystem 𝕂 R₀)
    (d : ExchangeData 𝕂 row) (k : K) : (d.mutation c k).negMonomial R k = d.posMonomial R k := by
  simp [posMonomial_def, negMonomial_def]

@[simp] theorem posMonomial_map (R : Type*) [Semiring R] [Finite I] (ψ : 𝕂 →*₀ 𝕂')
    (d : ExchangeData 𝕂 row) (k : K) : (d.map ψ).posMonomial R k = d.posMonomial R k := by
  simp [posMonomial_def]

@[simp] theorem negMonomial_map (R : Type*) [Semiring R] [Finite I] (ψ : 𝕂 →*₀ 𝕂')
    (d : ExchangeData 𝕂 row) (k : K) : (d.map ψ).negMonomial R k = d.negMonomial R k := by
  simp [negMonomial_def]

theorem posMonomial_of_column_eq_zero (R : Type*) [Semiring R] [Finite I]
    (d : ExchangeData 𝕂 row) {k : K} (h0 : ∀ i, d.exchange.matrix i k = 0) :
    d.posMonomial R k = 1 := by
  rw [posMonomial_def, posExponent_of_column_eq_zero d h0, ← AddMonoidAlgebra.one_def]

theorem negMonomial_of_column_eq_zero (R : Type*) [Semiring R] [Finite I]
    (d : ExchangeData 𝕂 row) {k : K} (h0 : ∀ i, d.exchange.matrix i k = 0) :
    d.negMonomial R k = 1 := by
  rw [negMonomial_def, negExponent_of_column_eq_zero d h0, ← AddMonoidAlgebra.one_def]

/-- The formal exchange numerator
`P_k = ∑_{l=0}^{r_k} φ(h_{k,l}) (M_k^+)^l (M_k^-)^{r_k - l}` in
`LaurentRing R {i : I // i ≠ row k}`. -/
noncomputable def exchangeNumerator {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    LaurentRing R {i : I // i ≠ row k} :=
  ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
    c.toScalar ((d.polynomial k).coeff l) •
      (d.posMonomial R k ^ l * d.negMonomial R k ^ ((d.polynomial k).degree - l))

theorem exchangeNumerator_def {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    d.exchangeNumerator c k =
      ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
        c.toScalar ((d.polynomial k).coeff l) •
          (d.posMonomial R k ^ l * d.negMonomial R k ^ ((d.polynomial k).degree - l)) :=
  (rfl)

theorem exchangeNumerator_eq_sum_single {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    d.exchangeNumerator c k =
      ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
        AddMonoidAlgebra.single
          (l • d.posExponent k + ((d.polynomial k).degree - l) • d.negExponent k)
          (c.toScalar ((d.polynomial k).coeff l)) :=
  Finset.sum_congr rfl fun _ _ ↦ by simp [posMonomial_def, negMonomial_def]

/-- The formal exchange numerator in direction `k` is invariant under state mutation at `k`. -/
@[simp]
theorem exchangeNumerator_mutation_self {R : Type*} [CommSemiring R] [Finite I] [DecidableEq I]
    [DecidableEq K] (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    (d.mutation c k).exchangeNumerator c k = d.exchangeNumerator c k := by
  rw [exchangeNumerator_def, exchangeNumerator_def, mutation_polynomial, mutatedPolynomial_self,
    ExchangePolynomial.degree_reverse, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl : l ≤ (d.polynomial k).degree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp [Nat.sub_sub_self hl, mul_comm]

/-- Embedding the formal exchange numerator into `LaurentRing R I` and multiplying by
`(unitX (row k))⁻¹` produces `∑_{l=0}^{r_k} single (d.exchangeExponent k l) (φ(h_{k,l}))`. -/
theorem rename_exchangeNumerator_mul_inv_unitX {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    LaurentRing.rename Subtype.val (d.exchangeNumerator c k) *
      (((LaurentRing.unitX (row k))⁻¹ : (LaurentRing R I)ˣ) : LaurentRing R I) =
      ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
        AddMonoidAlgebra.single (d.exchangeExponent k l)
          (c.toScalar ((d.polynomial k).coeff l)) := by
  rw [exchangeNumerator_eq_sum_single, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LaurentRing.rename_single, LaurentRing.val_inv_unitX, AddMonoidAlgebra.single_mul_single,
    mul_one, mapDomain_posExponent_add_negExponent]

/-- The formal exchange numerator as an ordinary polynomial in the chart variables. -/
noncomputable def exchangeNumeratorPolynomial {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) : MvPolynomial I R :=
  ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
    MvPolynomial.monomial
      ((d.exchangeExponent k l + Finsupp.single (row k) 1).mapRange Int.toNat rfl)
      (c.toScalar ((d.polynomial k).coeff l))

/-- The ordinary exchange numerator embeds as the formal Laurent numerator. -/
theorem toLaurent_exchangeNumeratorPolynomial {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) (k : K) :
    MvPolynomial.toLaurent (d.exchangeNumeratorPolynomial c k) =
      LaurentRing.rename Subtype.val (d.exchangeNumerator c k) := by
  have h := congrArg (· * LaurentRing.X (R := R) (row k))
    (d.rename_exchangeNumerator_mul_inv_unitX c k)
  rw [← LaurentRing.val_unitX, mul_assoc, Units.inv_mul, mul_one, Finset.sum_mul] at h
  rw [h, exchangeNumeratorPolynomial, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MvPolynomial.toLaurent_monomial, LaurentRing.val_unitX, LaurentRing.X_def,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  ext i
  exact Int.toNat_of_nonneg (d.exchangeExponent_add_single_nonneg k l i)

/-- Mapping the coefficients of an ordinary exchange numerator agrees with mapping the exchange
data when the scalar maps commute. -/
theorem map_exchangeNumeratorPolynomial {R R' : Type*} [CommSemiring R] [CommSemiring R']
    [Finite I] {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R'}
    {ψ : 𝕂 →*₀ 𝕂'} (φ : R →+* R')
    (hψ : φ.toMonoidWithZeroHom.comp c.toScalar = c'.toScalar.comp ψ)
    (d : ExchangeData 𝕂 row) (k : K) :
    MvPolynomial.map φ (d.exchangeNumeratorPolynomial c k) =
      (d.map ψ).exchangeNumeratorPolynomial c' k := by
  simp only [exchangeNumeratorPolynomial, map_sum, map_polynomial, ExchangePolynomial.degree_map,
    ExchangePolynomial.coeff_map, exchangeExponent_map, MvPolynomial.map_monomial]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact congrArg (MvPolynomial.monomial _) (DFunLike.congr_fun hψ ((d.polynomial k).coeff l))

/-- When column `k` is nonzero, the `l`-th coefficient of the formal exchange right-hand side at
`d.exchangeExponent k l` is `φ(h_{k,l})` with no cancellation between terms. -/
theorem coeff_rename_exchangeNumerator_mul_inv_unitX_of_matrix_ne_zero {R : Type*} [CommSemiring R]
    [Finite I] (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row)
    {k : K} {i : I} (hi : d.exchange.matrix i k ≠ 0) {l : ℕ} (hl : l ≤ (d.polynomial k).degree) :
    (LaurentRing.rename Subtype.val (d.exchangeNumerator c k) *
        (((LaurentRing.unitX (row k))⁻¹ : (LaurentRing R I)ˣ) : LaurentRing R I)).coeff
      (d.exchangeExponent k l) = c.toScalar ((d.polynomial k).coeff l) := by
  rw [rename_exchangeNumerator_mul_inv_unitX, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem l (by simp; omega)]
  · simp
  · refine fun m hm hml ↦ ?_
    have hm : m ≤ (d.polynomial k).degree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [(d.injOn_exchangeExponent_of_matrix_ne_zero hi).ne hm hl hml]

/-- Over any nontrivial commutative semiring `R`, a nonzero column has nonzero formal exchange
numerator. -/
theorem exchangeNumerator_ne_zero_of_matrix_ne_zero {R : Type*} [CommSemiring R] [Nontrivial R]
    [Finite I] (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row)
    {k : K} {i : I} (hi : d.exchange.matrix i k ≠ 0) :
    d.exchangeNumerator c k ≠ 0 := by
  intro hzero
  refine ((d.polynomial k).isUnit_coeff_zero.map c.toScalar).ne_zero ?_
  simpa [hzero] using
    (d.coeff_rename_exchangeNumerator_mul_inv_unitX_of_matrix_ne_zero c hi (Nat.zero_le _)).symm

/-- On a zero column, the formal exchange numerator collapses to the scalar `H_k(1)`. -/
theorem exchangeNumerator_of_column_eq_zero {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) {k : K}
    (h0 : ∀ i, d.exchange.matrix i k = 0) :
    d.exchangeNumerator c k =
      algebraMap R (LaurentRing R {i : I // i ≠ row k}) (d.valueAtOne c k) := by
  simp [exchangeNumerator_def, posMonomial_of_column_eq_zero R d h0,
    negMonomial_of_column_eq_zero R d h0, ← Algebra.algebraMap_eq_smul_one, valueAtOne_def]

/-- On a zero column, the formal exchange numerator is a unit in the Laurent ring if and only if
`d.valueAtOne c k` is a unit in `R`. -/
theorem isUnit_exchangeNumerator_iff_of_column_eq_zero {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) {k : K}
    (h0 : ∀ i, d.exchange.matrix i k = 0) :
    IsUnit (d.exchangeNumerator c k) ↔ IsUnit (d.valueAtOne c k) := by
  rw [exchangeNumerator_of_column_eq_zero c d h0]
  simpa using isUnit_map_iff
    (AddMonoidAlgebra.singleZeroRingHom (R := R) (M := {i : I // i ≠ row k} →₀ ℤ))
    (d.valueAtOne c k)

/-- For a scaled binomial exchange polynomial `a (1 + y T)`, the formal exchange numerator
reduces to `φ(a) • (M_k^- + φ(y) • M_k^+)`. -/
theorem exchangeNumerator_of_scale_binomial {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) {k : K} (y a : 𝕂ˣ)
    (hk : d.polynomial k = (ExchangePolynomial.binomial y).scale a) :
    d.exchangeNumerator c k =
      c.toScalar (a : 𝕂) • (d.negMonomial R k + c.toScalar (y : 𝕂) • d.posMonomial R k) := by
  rw [exchangeNumerator_def, hk]
  simp [Finset.sum_range_succ, smul_add, smul_smul]

/-- For a binomial exchange polynomial `1 + y T`, the formal exchange numerator reduces to
`M_k^- + φ(y) • M_k^+`. -/
theorem exchangeNumerator_of_binomial {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) {k : K} (y : 𝕂ˣ)
    (hk : d.polynomial k = ExchangePolynomial.binomial y) :
    d.exchangeNumerator c k = d.negMonomial R k + c.toScalar (y : 𝕂) • d.posMonomial R k := by
  simpa using d.exchangeNumerator_of_scale_binomial c y 1 (by simpa using hk)

/-- For a binary exchange polynomial `1 + T`, the formal exchange numerator is `M_k^- + M_k^+`. -/
theorem exchangeNumerator_of_binary {R : Type*} [CommSemiring R] [Finite I]
    (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row) {k : K}
    (hk : d.polynomial k = ExchangePolynomial.binary) :
    d.exchangeNumerator c k = d.negMonomial R k + d.posMonomial R k := by
  simpa using d.exchangeNumerator_of_binomial c 1 (hk.trans ExchangePolynomial.binomial_one.symm)

theorem exchangeNumerator_map_of_toScalar_comp {R : Type*} [CommSemiring R] [Finite I]
    {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R} {ψ : 𝕂 →*₀ 𝕂'}
    (hψ : c'.toScalar.comp ψ = c.toScalar) (d : ExchangeData 𝕂 row) (k : K) :
    (d.map ψ).exchangeNumerator c' k = d.exchangeNumerator c k := by
  simp only [exchangeNumerator_eq_sum_single, map_polynomial, ExchangePolynomial.degree_map,
    ExchangePolynomial.coeff_map]
  exact Finset.sum_congr rfl fun l _ ↦ by simpa using DFunLike.congr_fun hψ _

/-- Coefficient-system homomorphisms preserve the formal exchange numerator. -/
@[simp]
theorem exchangeNumerator_map {R : Type*} [CommSemiring R] [Finite I]
    {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R} (f : c.Hom c')
    (d : ExchangeData 𝕂 row) (k : K) :
    (d.map f.toMonoidWithZeroHom).exchangeNumerator c' k = d.exchangeNumerator c k :=
  d.exchangeNumerator_map_of_toScalar_comp f.toScalar_comp k

end Numerator

end ExchangeData

end TauCeti
