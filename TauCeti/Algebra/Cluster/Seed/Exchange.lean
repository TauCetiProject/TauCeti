/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Mutation
public import TauCeti.Algebra.Cluster.BasedChart.Exchange

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Constructing and reversing seed mutation

When the exchange element of a seed in direction `k` is a unit of the ambient algebra, the
mutated seed exists (`Seed.mutation`), and it is the only seed related to the original one by
mutation in direction `k` (`Seed.existsUnique_isMutation`). Its form is the pullback of the
original form along the lattice involution `a ↦ a + a_k ([-b_k]₊ - 2 e_k)`, whose matrix
congruence is `formMutation`. Its chart exchanges the coordinate at `row k` for the exchange
element (`BasedChart.exchange`): column compatibility makes the exchange element quasi-commute
with the monomials in the other coordinates (`Seed.exchangeElement_mul_monomial`), and the
faithfulness of the new chart is a consequence, not an assumption. No commutativity, division
ring or rank hypothesis is needed.

When the matrix entry at `(row k, j)` is zero for distinct directions, mutation in direction
`k` leaves the exchange element in direction `j` unchanged. The exchange exponents for `j`
avoid the changed coordinate, so this applies to the normalized chart in an arbitrary
ambient semiring.

Conversely, the exchange relation reverses in an arbitrary ambient semiring: the target chart
already supplies the unit needed to cancel the mutated coordinate, so mutating twice in the same
direction recovers the seed. Reversal of the selected polynomial matches its reflected
coefficients with the original exchange terms one by one.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), Propositions 4.9 and 4.10, for the mutated toric frame and the
  involutivity of quantum seed mutation, which this extends to polynomial exchange and
  arbitrary ambient semirings.
* T. Nakanishi, *Structure of seeds in generalized cluster algebras*, Pacific Journal of
  Mathematics 277 (2015), §2, for polynomial exchange.
* S. Fomin, L. Williams and A. Zelevinsky, *Introduction to Cluster Algebras*, Chapter 3,
  for the exchange relation in commuting directions. See also AxiomMath's
  [formalization](https://github.com/AxiomMath/ClusterAlgebras/blob/c597eceb9b394614005208ea9c62fd4cfff7b589/ClusterAlgebras/LaurentPhenomenon/StepOne.lean).
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t : Seed c row u B} {k : K}

private noncomputable def latticeMutation (s : Seed c row u B) (k : K) :
    (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) :=
  Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne
    (matrixMutationLeft row s.state.exchange.matrix k 1)

omit [DecidableEq K] in
private theorem latticeMutation_apply (s : Seed c row u B) (k : K) (a : I →₀ ℤ) :
    latticeMutation s k a = a + a (row k) •
      (Finsupp.equivFunOnFinite.symm (fun i ↦ (-s.state.exchange.matrix i k)⁺) -
        (2 : ℤ) • Finsupp.single (row k) 1) := by
  classical
  ext i
  have h := congrFun (Matrix.repr_toLin Finsupp.basisSingleOne Finsupp.basisSingleOne
    (matrixMutationLeft row s.state.exchange.matrix k 1) a) i
  simp only [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply] at h
  have hcol := congrArg (fun M : Matrix I Unit ℤ ↦ M i ())
    (Matrix.replicateCol_mulVec (ι := Unit)
      (matrixMutationLeft row s.state.exchange.matrix k 1) (a : I → ℤ))
  simp only [Matrix.replicateCol_apply] at hcol
  rw [latticeMutation, h, hcol, matrixMutationLeft_mul_apply]
  by_cases hi : i = row k
  · subst i
    simp [s.state.exchange.matrix_row_self k]
    ring
  · simp [hi, Finsupp.single_eq_of_ne hi, mul_comm]

omit [DecidableEq K] in
private theorem toMatrix_comp_latticeMutation (s : Seed c row u B) (k : K) :
    LinearMap.BilinForm.toMatrix Finsupp.basisSingleOne
        (s.form.comp (latticeMutation s k) (latticeMutation s k)) =
      formMutation row s.state.exchange.matrix s.formMatrix k := by
  rw [LinearMap.BilinForm.toMatrix_comp Finsupp.basisSingleOne Finsupp.basisSingleOne]
  simp only [← formMatrix_def, latticeMutation, LinearMap.toMatrix_toLin, formMutation_def]

private theorem mutation_form (h : s.IsMutation k t) :
    t.form = s.form.comp (latticeMutation s k) (latticeMutation s k) := by
  apply (LinearMap.BilinForm.toMatrix Finsupp.basisSingleOne).injective
  rw [toMatrix_comp_latticeMutation, ← formMatrix_def, h.formMatrix_eq]

omit [DecidableEq K] in
private theorem comp_latticeMutation_apply_of_apply_eq_zero (s : Seed c row u B) (k : K)
    {a b : I →₀ ℤ} (ha : a (row k) = 0) (hb : b (row k) = 0) :
    s.form.comp (latticeMutation s k) (latticeMutation s k) a b = s.form a b := by
  rw [LinearMap.BilinForm.comp_apply, latticeMutation_apply, latticeMutation_apply, ha, hb]
  simp

private theorem mutation_form_off (h : s.IsMutation k t) {a b : I →₀ ℤ}
    (ha : a (row k) = 0) (hb : b (row k) = 0) : t.form a b = s.form a b := by
  rw [mutation_form h]
  exact comp_latticeMutation_apply_of_apply_eq_zero s k ha hb

/-- Seed mutation fixes every normalized monomial whose exponent avoids the changed coordinate. -/
theorem IsMutation.monomial_eq_of_apply_eq_zero (h : s.IsMutation k t) {a : I →₀ ℤ}
    (ha : a (row k) = 0) : t.chart.monomial a = s.chart.monomial a := by
  let f := Finsupp.lmapDomain ℤ ℤ (Subtype.val : {i : I // i ≠ row k} → I)
  have hf : Function.Injective f := Finsupp.mapDomain_injective Subtype.val_injective
  have hzero (b : {i : I // i ≠ row k} →₀ ℤ) : f b (row k) = 0 := by
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have he : ∀ a b, t.form (f a) (f b) = (s.form.comp f f) a b :=
    fun a b ↦ mutation_form_off h (hzero a) (hzero b)
  have hs : ∀ a b, s.form (f a) (f b) = (s.form.comp f f) a b := by
    intro a b
    rw [LinearMap.BilinForm.comp_apply]
  have hh : t.chart.comap f hf he = s.chart.comap f hf hs := by
    apply BasedChart.ext_coordinate Finsupp.basisSingleOne
    intro i
    rw [BasedChart.coordinate_def, BasedChart.coordinate_def, BasedChart.comap_monomial,
      BasedChart.comap_monomial]
    simpa only [Finsupp.coe_basisSingleOne,
      BasedChart.comap_monomial, f, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] using h.coordinate_eq_of_ne i.val i.property
  obtain ⟨b, hb⟩ := (Finsupp.mem_range_mapDomain_iff
    (Subtype.val : {i : I // i ≠ row k} → I) Subtype.val_injective a).mpr fun i hi ↦ by
      have hrow : i = row k := by simpa using hi
      exact hrow ▸ ha
  have hmon := congrArg (fun M ↦ M.monomial b) hh
  simpa only [BasedChart.comap_monomial, f, Finsupp.lmapDomain_apply, hb] using hmon

/-- Seed mutation fixes the chart subalgebra on any set of exponents vanishing at the mutated
coordinate. -/
theorem IsMutation.subalgebra_eq_of_apply_eq_zero (h : s.IsMutation k t)
    {E : Type*} [SetLike E (I →₀ ℤ)] (N : E) (hN : ∀ a ∈ N, a (row k) = 0) :
    t.chart.subalgebra N = s.chart.subalgebra N := by
  rw [BasedChart.subalgebra_eq_adjoin, BasedChart.subalgebra_eq_adjoin]
  congr 1
  exact Set.image_congr fun a ha ↦ congrArg Units.val (h.monomial_eq_of_apply_eq_zero (hN a ha))

/-- Mutation in direction `k` leaves the exchange element in direction `j ≠ k` unchanged
when the corresponding matrix entry is zero. -/
theorem IsMutation.exchangeElement_eq_of_matrix_row_eq_zero (h : s.IsMutation k t)
    {j : K} (hj : j ≠ k) (h0 : s.state.exchange.matrix (row k) j = 0) :
    t.exchangeElement j = s.exchangeElement j := by
  have hpoly : (s.state.mutation c k).polynomial j = s.state.polynomial j := by
    rw [ExchangeData.mutation_polynomial,
      s.state.mutatedPolynomial_of_matrix_row_eq_zero c hj h0,
      c.normalize_eq_self_iff.mpr (ExchangeData.isNormalized_iff.mp s.isNormalized j)]
  have hβ : s.state.dividedColumn j (row k) = 0 :=
    (s.state.dividedColumn_eq_zero_iff j (row k)).mpr h0
  have hrow : row k ≠ row j := row.injective.ne hj.symm
  rw [t.exchangeElement_def, s.exchangeElement_def, h.state_eq, hpoly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [s.state.exchangeExponent_mutation_of_matrix_row_eq_zero c hj h0,
    h.monomial_eq_of_apply_eq_zero]
  simp [s.state.exchangeExponent_apply_of_ne j l hrow, hβ]

private noncomputable def dividedVector (s : Seed c row u B) (k : K) : I →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)

private noncomputable def negativeVector (s : Seed c row u B) (k : K) : I →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (s.state.dividedColumn k i)⁻)

omit [DecidableEq K] in
private theorem negative_matrix (s : Seed c row u B) (k : K) :
    Finsupp.equivFunOnFinite.symm (fun i ↦ (-s.state.exchange.matrix i k)⁺) =
      ((s.state.polynomial k).degree : ℤ) • negativeVector s k := by
  ext i
  simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_apply, smul_eq_mul,
    negativeVector]
  rw [← s.state.mul_dividedColumn k i]
  simp only [posPart_def, negPart_def, ← mul_neg]
  simpa only [mul_zero] using
    (mul_max_of_nonneg (-s.state.dividedColumn k i) 0 (s.state.degree_pos_int k).le).symm

omit [DecidableEq K] in
private theorem numerator_vector (s : Seed c row u B) (k : K) {l : ℕ}
    (hl : l ≤ (s.state.polynomial k).degree) :
    s.state.exchangeExponent k l + Finsupp.single (row k) 1 =
      (l : ℤ) • dividedVector s k +
        ((s.state.polynomial k).degree : ℤ) • negativeVector s k := by
  ext i
  simp only [dividedVector, negativeVector, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
  by_cases hi : i = row k
  · subst i
    simp
  · rw [s.state.exchangeExponent_apply_of_ne k l hi, Finsupp.single_eq_of_ne hi,
      Nat.cast_sub hl]
    have hp := posPart_sub_negPart (s.state.dividedColumn k i)
    linear_combination (l : ℤ) * hp

omit [DecidableEq K] in
private theorem dividedVector_pair (s : Seed c row u B) (k : K) {a : I →₀ ℤ}
    (ha : a (row k) = 0) : s.form (dividedVector s k) a = 0 := by
  have hb (i : I) (hi : i ≠ row k) :
      s.form (dividedVector s k) (Finsupp.single i 1) = 0 := by
    have hsum : s.form (dividedVector s k) (Finsupp.single i 1) =
        ∑ j, dividedVector s k j * s.form (Finsupp.single j 1) (Finsupp.single i 1) := by
      conv_lhs => rw [← Finsupp.univ_sum_single (dividedVector s k)]
      simp only [map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finsupp.smul_single_one j (dividedVector s k j), map_smul, LinearMap.smul_apply,
        smul_eq_mul]
    apply (mul_left_cancel₀ (s.state.degree_ne_zero_int k))
    rw [mul_zero, hsum, Finset.mul_sum]
    simp only [dividedVector, Finsupp.coe_equivFunOnFinite_symm, ← mul_assoc,
      s.state.mul_dividedColumn, ← s.formMatrix_apply]
    have hc := Matrix.isColumnCompatible_iff.mp s.compatibility k i
    simpa only [ite_eq_right (Ne.symm hi), ← s.formMatrix_def] using hc
  rw [← Finsupp.univ_sum_single a, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = row k
  · subst i
    simp [ha]
  · rw [← Finsupp.smul_single_one i (a i), map_smul, hb i hi, smul_zero]

omit [DecidableEq K] in
private theorem numerator_pair (s : Seed c row u B) (k : K) {l : ℕ}
    (hl : l ≤ (s.state.polynomial k).degree) :
    s.form (s.state.exchangeExponent k l + Finsupp.single (row k) 1)
      (negativeVector s k) = 0 := by
  rw [numerator_vector s k hl, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    s.isAlt.self_eq_zero, dividedVector_pair s k, smul_zero, smul_zero, add_zero]
  simp [negativeVector]

private theorem mutation_numerator_pair (h : s.IsMutation k t) {l : ℕ}
    (hl : l ≤ (s.state.polynomial k).degree) :
    t.form (s.state.exchangeExponent k l + Finsupp.single (row k) 1)
        (Finsupp.single (row k) 1) =
      s.form (Finsupp.single (row k) 1)
        (s.state.exchangeExponent k l + Finsupp.single (row k) 1) := by
  have hn : (s.state.exchangeExponent k l + Finsupp.single (row k) 1 : I →₀ ℤ)
      (row k) = 0 := by
    simp
  rw [mutation_form h, LinearMap.BilinForm.comp_apply,
    latticeMutation_apply, latticeMutation_apply, hn, zero_smul, add_zero,
    Finsupp.single_eq_same, one_smul, negative_matrix]
  have he : Finsupp.single (row k) 1 +
      (((s.state.polynomial k).degree : ℤ) • negativeVector s k -
        (2 : ℤ) • Finsupp.single (row k) 1) =
      -Finsupp.single (row k) 1 +
        ((s.state.polynomial k).degree : ℤ) • negativeVector s k := by module
  rw [he, map_add, map_neg, map_smul, numerator_pair s k hl, smul_zero, add_zero]
  exact s.isAlt.neg_eq _ _

private theorem mutation_exchange_term (h : s.IsMutation k t) {l : ℕ}
    (hl : l ≤ (s.state.polynomial k).degree) :
    (t.chart.monomial (s.state.exchangeExponent k l) : B) *
        t.chart.monomial (Finsupp.single (row k) 1) =
      (s.chart.monomial (Finsupp.single (row k) 1) : B) *
        s.chart.monomial (s.state.exchangeExponent k l) := by
  rw [t.chart.val_monomial_mul, s.chart.val_monomial_mul]
  have hp := mutation_numerator_pair h hl
  simp only [map_add, LinearMap.add_apply, s.isAlt.self_eq_zero,
    t.isAlt.self_eq_zero, add_zero] at hp
  rw [hp, h.monomial_eq_of_apply_eq_zero (by simp), add_comm]

private theorem mutation_exchangeElement_mul_coordinate (h : s.IsMutation k t) :
    t.exchangeElement k * (t.chart.monomial (Finsupp.single (row k) 1) : B) =
      (s.chart.monomial (Finsupp.single (row k) 1) : B) * s.exchangeElement k := by
  rw [t.exchangeElement_def, s.exchangeElement_def, Finset.sum_mul, Finset.mul_sum]
  simp only [h.state_eq, ExchangeData.mutation_polynomial,
    ExchangeData.mutatedPolynomial_self, ExchangePolynomial.degree_reverse]
  have hterm (l : ℕ) (hl : l ∈ Finset.range ((s.state.polynomial k).degree + 1)) :
      c.toScalar (((s.state.polynomial k).reverse).coeff l) •
          (t.chart.monomial ((s.state.mutation c k).exchangeExponent k l) : B) *
          t.chart.monomial (Finsupp.single (row k) 1) =
        (s.chart.monomial (Finsupp.single (row k) 1) : B) *
          (c.toScalar ((s.state.polynomial k).coeff ((s.state.polynomial k).degree - l)) •
            (s.chart.monomial (s.state.exchangeExponent k
              ((s.state.polynomial k).degree - l)) : B)) := by
    have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [ExchangePolynomial.coeff_reverse, ite_eq_left hl',
      ExchangeData.exchangeExponent_mutation_self c s.state hl', smul_mul_assoc,
      Algebra.mul_smul_comm, mutation_exchange_term h (Nat.sub_le _ _)]
  rw [Finset.sum_congr rfl hterm]
  simpa only [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun l ↦
      (s.chart.monomial (Finsupp.single (row k) 1) : B) *
        c.toScalar ((s.state.polynomial k).coeff l) •
          (s.chart.monomial (s.state.exchangeExponent k l) : B))
      ((s.state.polynomial k).degree + 1))

/-- Mutating a based seed reverses the exchange relation in every ambient semiring. -/
theorem IsMutation.exchangeElement_eq_coordinate (h : s.IsMutation k t) :
    t.exchangeElement k = (s.chart.monomial (Finsupp.single (row k) 1) : B) := by
  apply (t.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel
  rw [mutation_exchangeElement_mul_coordinate h, h.coordinate_eq]

/-- One-step mutation is symmetric, including zero columns and zero compatibility weights. -/
theorem IsMutation.symm (h : s.IsMutation k t) : t.IsMutation k s := by
  refine ⟨?_, ?_, h.exchangeElement_eq_coordinate.symm, fun i hi ↦
    (h.coordinate_eq_of_ne i hi).symm⟩
  · rw [h.state_eq, ExchangeData.mutation_mutation s.isNormalized]
  · rw [h.state_eq, ExchangeData.mutation_exchange, ExchangeMatrix.mutation_matrix,
      h.formMatrix_eq]
    exact (formMutation_formMutation row s.state.exchange.matrix s.isAlt_formMatrix k
      (s.state.exchange.matrix_row_self k) (fun j hj ↦ by
        have hc := Matrix.isColumnCompatible_iff.mp s.compatibility k j
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, s.formMatrix_def,
          ite_eq_right (Ne.symm hj)] using hc)).symm

/-! ### Existence of mutation -/

omit [DecidableEq K] in
private theorem latticeMutation_single_row_self (s : Seed c row u B) (k : K) :
    latticeMutation s k (Finsupp.single (row k) 1) = s.state.exchangeExponent k 0 := by
  have h := numerator_vector s k (Nat.zero_le _)
  rw [latticeMutation_apply, negative_matrix, Finsupp.single_eq_same, one_smul]
  linear_combination (norm := module) -h

omit [DecidableEq K] in
/-- The pairing of an exchange exponent with an exponent in the other coordinates does not
depend on the summand. -/
private theorem form_exchangeExponent_of_apply_eq_zero (s : Seed c row u B) (k : K) {l : ℕ}
    (hl : l ≤ (s.state.polynomial k).degree) {a : I →₀ ℤ} (ha : a (row k) = 0) :
    s.form (s.state.exchangeExponent k l) a = s.form (s.state.exchangeExponent k 0) a := by
  have hl' := numerator_vector s k hl
  have h0 := numerator_vector s k (Nat.zero_le _)
  have hsub : s.state.exchangeExponent k l =
      s.state.exchangeExponent k 0 + (l : ℤ) • dividedVector s k := by
    linear_combination (norm := module) hl' - h0
  rw [hsub, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    dividedVector_pair s k ha, smul_zero, add_zero]

omit [DecidableEq K] in
/-- The exchange element quasi-commutes with every monomial in the coordinates other
than `row k`. -/
theorem exchangeElement_mul_monomial (s : Seed c row u B) (k : K) {a : I →₀ ℤ}
    (ha : a (row k) = 0) :
    s.exchangeElement k * s.chart.monomial a =
      ((u ^ (2 * s.form (s.state.exchangeExponent k 0) a) : Rˣ) : R) •
        ((s.chart.monomial a : B) * s.exchangeElement k) := by
  rw [exchangeElement_def, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [smul_mul_assoc, s.chart.val_monomial_mul_monomial_eq_smul_mul s.isAlt,
    form_exchangeExponent_of_apply_eq_zero s k hl' ha, Algebra.mul_smul_comm, smul_comm]

omit [DecidableEq K] in
/-- The right exchange numerator lies in the chart subalgebra on `N` whenever
`N` contains all the exponents obtained by clearing the mutated coordinate. -/
theorem exchangeElement_mul_monomial_mem_subalgebra (s : Seed c row u B) (k : K)
    {S : Type*} [SetLike S (I →₀ ℤ)] {N : S}
    (hN : ∀ l ∈ Finset.range ((s.state.polynomial k).degree + 1),
      s.state.exchangeExponent k l + Finsupp.single (row k) 1 ∈ N) :
    s.exchangeElement k * s.chart.monomial (Finsupp.single (row k) 1) ∈ s.chart.subalgebra N := by
  rw [exchangeElement_def, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun l hl ↦ ?_
  rw [smul_mul_assoc, BasedChart.val_monomial_mul]
  exact Subalgebra.smul_mem _
    (Subalgebra.smul_mem _ (s.chart.monomial_mem_subalgebra (hN l hl)) _) _

omit [DecidableEq K] in
private theorem unit_mul_coordinate_mem (s : Seed c row u B) (k : K)
    (hE : IsUnit (s.exchangeElement k)) :
    ((hE.unit * s.chart.monomial (Finsupp.single (row k) 1) : Bˣ) : B) ∈
      s.chart.subalgebra (Finsupp.applyAddHom (row k)).ker := by
  rw [Units.val_mul, IsUnit.unit_spec]
  exact s.exchangeElement_mul_monomial_mem_subalgebra k (fun _ _ ↦ by simp)

omit [DecidableEq K] in
private theorem comp_latticeMutation_single_row_self (s : Seed c row u B) (k : K) {a : I →₀ ℤ}
    (ha : a (row k) = 0) :
    s.form.comp (latticeMutation s k) (latticeMutation s k) (Finsupp.single (row k) 1) a =
      s.form (s.state.exchangeExponent k 0) a := by
  rw [LinearMap.BilinForm.comp_apply, latticeMutation_single_row_self, latticeMutation_apply, ha,
    zero_smul, add_zero]

omit [DecidableEq K] in
private theorem isAlt_comp_latticeMutation (s : Seed c row u B) (k : K) :
    (s.form.comp (latticeMutation s k) (latticeMutation s k)).IsAlt := by
  intro a
  rw [LinearMap.BilinForm.comp_apply]
  exact s.isAlt _

omit [DecidableEq K] in
private theorem unit_mul_monomial (s : Seed c row u B) (k : K)
    (hE : IsUnit (s.exchangeElement k)) {a : I →₀ ℤ} (ha : a (row k) = 0) :
    hE.unit * s.chart.monomial a =
      Units.map (algebraMap R B)
        (u ^ (2 * s.form.comp (latticeMutation s k) (latticeMutation s k)
          (Finsupp.single (row k) 1) a)) * (s.chart.monomial a * hE.unit) := by
  apply Units.ext
  simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def,
    comp_latticeMutation_single_row_self s k ha, IsUnit.unit_spec] using
    s.exchangeElement_mul_monomial k ha

/-- The mutation of a seed in a direction whose exchange element is a unit. It has the
mutated state and form and the same weights; its chart replaces the coordinate at `row k`
by the exchange element and keeps the other coordinates. -/
noncomputable def mutation (s : Seed c row u B) (k : K) (hE : IsUnit (s.exchangeElement k)) :
    Seed c row u B where
  state := s.state.mutation c k
  isNormalized := s.isNormalized.mutation k
  form := s.form.comp (latticeMutation s k) (latticeMutation s k)
  isAlt := isAlt_comp_latticeMutation s k
  weights := s.weights
  compatibility := by
    rw [toMatrix_comp_latticeMutation, ExchangeData.mutation_exchange,
      ExchangeMatrix.mutation_matrix]
    exact s.isColumnCompatible_formMutation k
  chart := s.chart.exchange (row k) (isAlt_comp_latticeMutation s k)
    (fun _ _ ha hb ↦ comp_latticeMutation_apply_of_apply_eq_zero s k ha hb) hE.unit
    (fun _ ↦ unit_mul_monomial s k hE) (unit_mul_coordinate_mem s k hE)

section Mutation

variable (s : Seed c row u B) (k : K)

/-- The chart of the mutated seed exchanges the coordinate at `row k` for the exchange
element. -/
private theorem mutation_chart (hE : IsUnit (s.exchangeElement k)) :
    (s.mutation k hE).chart =
      s.chart.exchange (row k) (isAlt_comp_latticeMutation s k)
        (fun _ _ ha hb ↦ comp_latticeMutation_apply_of_apply_eq_zero s k ha hb) hE.unit
        (fun _ ↦ unit_mul_monomial s k hE)
        (unit_mul_coordinate_mem s k hE) :=
  (rfl)

@[simp]
theorem mutation_state (hE : IsUnit (s.exchangeElement k)) :
    (s.mutation k hE).state = s.state.mutation c k :=
  (rfl)

@[simp]
theorem mutation_weights (hE : IsUnit (s.exchangeElement k)) :
    (s.mutation k hE).weights = s.weights :=
  (rfl)

@[simp]
theorem formMatrix_mutation (hE : IsUnit (s.exchangeElement k)) :
    (s.mutation k hE).formMatrix = formMutation row s.state.exchange.matrix s.formMatrix k := by
  rw [formMatrix_def]
  exact toMatrix_comp_latticeMutation s k

/-- The mutated form evaluates the original form after replacing the `row k` component of
each exponent by the exchange exponent at index zero. -/
theorem mutation_form_apply (hE : IsUnit (s.exchangeElement k)) (a b : I →₀ ℤ) :
    (s.mutation k hE).form a b =
      s.form (a.erase (row k) + a (row k) • s.state.exchangeExponent k 0)
        (b.erase (row k) + b (row k) • s.state.exchangeExponent k 0) := by
  have h (x : I →₀ ℤ) : latticeMutation s k x =
      x.erase (row k) + x (row k) • s.state.exchangeExponent k 0 := by
    have hx : x.erase (row k) + x (row k) • Finsupp.single (row k) (1 : ℤ) = x := by
      simp [Finsupp.smul_single, ← Finsupp.update_eq_erase_add_single]
    calc
      latticeMutation s k x =
          latticeMutation s k (x.erase (row k) + x (row k) • Finsupp.single (row k) 1) :=
        congrArg (latticeMutation s k) hx.symm
      _ = _ := by
        rw [map_add, map_smul, latticeMutation_single_row_self,
          latticeMutation_apply s k (x.erase _)]
        simp
  rw [mutation, LinearMap.BilinForm.comp_apply, h, h]

/-- An exponent in the left radical remains there after mutation if its coordinate in the
mutated row is zero. -/
theorem mutation_form_eq_zero_of_radical (hE : IsUnit (s.exchangeElement k)) {a : I →₀ ℤ}
    (ha : a (row k) = 0) (h : ∀ b, s.form a b = 0) (b : I →₀ ℤ) :
    (s.mutation k hE).form a b = 0 := by
  rw [mutation_form_apply, ha, zero_smul, add_zero,
    Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr ha)]
  exact h _

/-- The monomials of the mutated seed: with `a° = a.erase (row k)`, the monomial at `a` is
`u ^ (-(a (row k) * Λ (α_{k,0}, a°))) • X'_k ^ (a (row k)) * M a°`, where `X'_k` is the
exchange element and `α_{k,0}` its exponent of index zero. -/
theorem mutation_chart_monomial (hE : IsUnit (s.exchangeElement k)) (a : I →₀ ℤ) :
    (s.mutation k hE).chart.monomial a =
      Units.map (algebraMap R B)
          (u ^ (-(a (row k) * s.form (s.state.exchangeExponent k 0) (a.erase (row k))))) *
        hE.unit ^ a (row k) * s.chart.monomial (a.erase (row k)) := by
  rw [mutation_chart, BasedChart.exchange_monomial,
    comp_latticeMutation_single_row_self s k Finsupp.erase_same]

/-- The coordinate of the mutated seed at `row k` is the exchange element. -/
@[simp]
theorem mutation_chart_monomial_single_self (hE : IsUnit (s.exchangeElement k)) :
    (s.mutation k hE).chart.monomial (Finsupp.single (row k) 1) = hE.unit := by
  rw [mutation_chart, BasedChart.exchange_monomial_single_self]

/-- Mutation keeps every monomial in the coordinates other than `row k`. -/
@[simp]
theorem mutation_chart_monomial_of_apply_eq_zero (hE : IsUnit (s.exchangeElement k))
    {a : I →₀ ℤ} (ha : a (row k) = 0) :
    (s.mutation k hE).chart.monomial a = s.chart.monomial a := by
  rw [mutation_chart, BasedChart.exchange_monomial_of_apply_eq_zero (ha := ha)]

/-- The constructed seed is a mutation of `s` in direction `k`. -/
theorem isMutation_mutation (hE : IsUnit (s.exchangeElement k)) :
    s.IsMutation k (s.mutation k hE) where
  state_eq := (rfl)
  formMatrix_eq := formMatrix_mutation s k hE
  coordinate_eq := by simp
  coordinate_eq_of_ne i hi := by simp [Finsupp.single_eq_of_ne hi.symm]

/-- **Seed mutation**: if the exchange element in direction `k` is a unit, then exactly one
seed is a mutation of `s` in direction `k`. The faithfulness of its chart is part of the
conclusion, not an assumption. -/
theorem existsUnique_isMutation (hE : IsUnit (s.exchangeElement k)) : ∃! t, s.IsMutation k t :=
  ⟨s.mutation k hE, s.isMutation_mutation k hE, fun _ ht ↦ ht.eq (s.isMutation_mutation k hE)⟩

end Mutation

/-- The exchange element of the mutated seed in the same direction is the old coordinate, so
the reverse exchange is defined. -/
@[simp]
theorem exchangeElement_mutation (s : Seed c row u B) (k : K)
    (hE : IsUnit (s.exchangeElement k)) :
    (s.mutation k hE).exchangeElement k = s.chart.monomial (Finsupp.single (row k) 1) :=
  (s.isMutation_mutation k hE).exchangeElement_eq_coordinate

/-- The reverse exchange of a mutation is defined. -/
theorem isUnit_exchangeElement_mutation (s : Seed c row u B) (k : K)
    (hE : IsUnit (s.exchangeElement k)) : IsUnit ((s.mutation k hE).exchangeElement k) :=
  (s.isMutation_mutation k hE).symm.isUnit_exchangeElement

/-- Mutating twice in the same direction recovers the seed. -/
@[simp]
theorem mutation_mutation (s : Seed c row u B) (k : K) (hE : IsUnit (s.exchangeElement k))
    (hE' : IsUnit ((s.mutation k hE).exchangeElement k)) :
    (s.mutation k hE).mutation k hE' = s :=
  ((s.isMutation_mutation k hE).symm.eq ((s.mutation k hE).isMutation_mutation k hE')).symm

/-- A seed has a mutation in direction `k` exactly when its exchange element is a unit. -/
theorem exists_isMutation_iff (s : Seed c row u B) (k : K) :
    (∃ t, s.IsMutation k t) ↔ IsUnit (s.exchangeElement k) :=
  ⟨fun ⟨_, h⟩ ↦ h.isUnit_exchangeElement, fun hE ↦ ⟨_, s.isMutation_mutation k hE⟩⟩

/-- Every mutation of `s` in direction `k` is the constructed one. -/
theorem IsMutation.eq_mutation (h : s.IsMutation k t) :
    t = s.mutation k h.isUnit_exchangeElement :=
  h.eq (s.isMutation_mutation k _)

end TauCeti.Seed
