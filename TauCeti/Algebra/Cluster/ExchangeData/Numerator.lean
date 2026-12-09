/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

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

/-- Adding the selected coordinate's unit exponent makes every entry of an exchange exponent
nonnegative. -/
theorem exchangeExponent_add_single_nonneg [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) (l : ℕ) (i : I) :
    0 ≤ (d.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) i := by
  obtain rfl | hi := eq_or_ne i (row k)
  · simp
  · simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero] using
      d.exchangeExponent_nonneg_of_ne k l hi

/-- The `l`-th exchange exponent plus the unit vector at `row k` equals `l` times the divided
column plus the degree times its negative part. -/
theorem exchangeExponent_add_single [Finite I] (d : ExchangeData 𝕂 row) (k : K) {l : ℕ}
    (hl : l ≤ (d.polynomial k).degree) :
    d.exchangeExponent k l + Finsupp.single (row k) 1 =
      (l : ℤ) • Finsupp.equivFunOnFinite.symm (d.dividedColumn k) +
        ((d.polynomial k).degree : ℤ) •
          Finsupp.equivFunOnFinite.symm (fun i ↦ (d.dividedColumn k i)⁻) := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm,
    smul_eq_mul]
  obtain rfl | hi := eq_or_ne i (row k)
  · simp
  · rw [d.exchangeExponent_apply_of_ne k l hi, Finsupp.single_eq_of_ne hi, Nat.cast_sub hl]
    linear_combination (l : ℤ) * posPart_sub_negPart (d.dividedColumn k i)

/-- An exchange exponent varies affinely with the term index along the divided column. -/
theorem exchangeExponent_apply_eq_zero_add [Finite I] (d : ExchangeData 𝕂 row)
    (k : K) {l : ℕ} (hl : l ≤ (d.polynomial k).degree) (i : I) :
    d.exchangeExponent k l i =
      d.exchangeExponent k 0 i + (l : ℤ) * d.dividedColumn k i := by
  have h1 := DFunLike.congr_fun (d.exchangeExponent_add_single k hl) i
  have h0 := DFunLike.congr_fun (d.exchangeExponent_add_single k (Nat.zero_le _)) i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm,
    Nat.cast_zero, smul_eq_mul, zero_mul, zero_add] at h1 h0
  linear_combination h1 - h0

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
theorem exchangeExponent_replacement_shift {R : Type*} [CommSemiring R] [Fintype I]
    [DecidableEq I] [DecidableEq K] {d : ExchangeData 𝕂 row} (c : CoefficientSystem 𝕂 R)
    {k j : K} (hj : j ≠ k) (h : 0 < d.dividedColumn j (row k))
    {l : ℕ} (hl : l ≤ (d.polynomial j).degree) :
    latticeMutation row d.exchange.matrix k (-1) ((d.mutation c k).exchangeExponent j l) -
        d.exchangeExponent j l =
      latticeMutation row d.exchange.matrix k (-1) ((d.mutation c k).exchangeExponent j 0) -
        d.exchangeExponent j 0 := by
  have hl' : l ≤ ((d.mutation c k).polynomial j).degree := by simpa using hl
  -- Substitution changes the exponent in the selected row to the negative of its new value.
  -- In each other row its added term cancels the slope change from matrix mutation.
  ext i
  simp only [Finsupp.sub_apply]
  by_cases hi : i = row k
  · subst i
    simp only [latticeMutation_apply, ite_true, exchangeExponent_apply_eq_zero_add _ _ hl,
      exchangeExponent_apply_eq_zero_add _ _ hl', dividedColumn_mutation_row]
    ring
  · have hrow := (d.dividedColumn_pos_iff j (row k)).mp h
    have hcol : (d.mutation c k).dividedColumn j i = d.dividedColumn j i +
        (d.exchange.matrix i k)⁺ * d.dividedColumn j (row k) := by
      rw [← mul_right_inj' (d.degree_ne_zero_int j)]
      have hmut := (d.mutation c k).mul_dividedColumn j i
      simp only [mutation_polynomial, degree_mutatedPolynomial, mutation_exchange,
        ExchangeMatrix.mutation_matrix, matrixMutation_apply_of_ne hi hj, posPart_eq_self.mpr
        hrow.le, negPart_eq_zero.mpr hrow.le, mul_zero, sub_zero] at hmut
      rw [hmut, mul_add, d.mul_dividedColumn, mul_left_comm, d.mul_dividedColumn]
    simp only [latticeMutation_apply, ite_eq_right hi, neg_neg, one_mul,
      exchangeExponent_apply_eq_zero_add _ _ hl, exchangeExponent_apply_eq_zero_add _ _ hl',
      dividedColumn_mutation_row, hcol]
    ring

/-- The common shift of the transported exchange exponents vanishes at the row of the second
exchange. -/
theorem exchangeExponent_replacement_shift_apply_row {R : Type*} [CommSemiring R] [Fintype I]
    [DecidableEq I] [DecidableEq K] {d : ExchangeData 𝕂 row} (c : CoefficientSystem 𝕂 R)
    {k j : K} (hj : j ≠ k) (h : 0 < d.dividedColumn j (row k)) :
    (latticeMutation row d.exchange.matrix k (-1) ((d.mutation c k).exchangeExponent j 0) -
      d.exchangeExponent j 0) (row j) = 0 := by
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
