/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Data.Matrix.Marginals

/-!
# Bidegree and total degree of natural-number matrices

For finite types `m` and `n`, this file attaches to each matrix `M : Matrix m n ℕ` its row- and
column-sum pair `Matrix.bidegree M : (m → ℕ) × (n → ℕ)` and its total degree `Matrix.degree M : ℕ`,
relating `Matrix.bidegree` to `Matrix.HasMarginals` (`Matrix.bidegree_eq_iff_hasMarginals`).

It also provides the equivalence `Matrix.degreeEquivFinsupp` between matrices of total degree `r`
and degree-`r` finitely supported functions on `m × n`, together with the resulting `Fintype` and
`Finite` instances on degree and bidegree fibers.

## Main definitions

* `Matrix.bidegree`: the pair `(rowSums, colSums)` of a matrix over `ℕ`.
* `Matrix.degree`: the sum of all entries of a matrix over `ℕ`.
* `Matrix.degreeEquivFinsupp`: the equivalence between `{M : Matrix m n ℕ // M.degree = r}` and
  `{d : (m × n) →₀ ℕ // d.degree = r}`.

## Main results

* `Matrix.bidegree_eq_iff_hasMarginals`: `M.bidegree = (a, b) ↔ M.HasMarginals a b`.
* `Matrix.sum_bidegree_fst` and `Matrix.sum_bidegree_snd`: the row sums and column sums each total
  `M.degree`.
-/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The bidegree `(rowSums, colSums)` of an exponent matrix `M : Matrix m n ℕ`. -/
def bidegree (M : Matrix m n ℕ) : (m → ℕ) × (n → ℕ) :=
  (fun i => ∑ j, M i j, fun j => ∑ i, M i j)

/-- The total degree (sum of all entries) of an exponent matrix `M : Matrix m n ℕ`. -/
def degree (M : Matrix m n ℕ) : ℕ :=
  ∑ i, ∑ j, M i j

/-- The `i`-th entry of the first component of `M.bidegree` is the `i`-th row sum of `M`. -/
@[simp]
theorem bidegree_fst_apply (M : Matrix m n ℕ) (i : m) : M.bidegree.1 i = ∑ j, M i j := (rfl)

/-- The `j`-th entry of the second component of `M.bidegree` is the `j`-th column sum of `M`. -/
@[simp]
theorem bidegree_snd_apply (M : Matrix m n ℕ) (j : n) : M.bidegree.2 j = ∑ i, M i j := (rfl)

/-- Unfolding formula for `Matrix.degree`. -/
theorem degree_def (M : Matrix m n ℕ) : M.degree = ∑ i, ∑ j, M i j := (rfl)

/-- Having bidegree `(a, b)` is equivalent to having row sums `a` and column sums `b`. -/
theorem bidegree_eq_iff_hasMarginals (M : Matrix m n ℕ) (a : m → ℕ) (b : n → ℕ) :
    M.bidegree = (a, b) ↔ M.HasMarginals a b := by
  simp [bidegree, Prod.ext_iff, funext_iff, hasMarginals_def]

/-- Every matrix has its own bidegree components as marginals. -/
theorem hasMarginals_bidegree (M : Matrix m n ℕ) :
    M.HasMarginals M.bidegree.1 M.bidegree.2 :=
  (bidegree_eq_iff_hasMarginals M M.bidegree.1 M.bidegree.2).mp Prod.mk.eta.symm

/-- The zero matrix has bidegree `0`. -/
@[simp]
theorem bidegree_zero : (0 : Matrix m n ℕ).bidegree = 0 := by
  ext <;> simp

/-- Matrix bidegree is additive. -/
@[simp]
theorem bidegree_add (M N : Matrix m n ℕ) :
    (M + N).bidegree = M.bidegree + N.bidegree := by
  ext <;> simp [Finset.sum_add_distrib]

/-- The bidegree of `Matrix.single i j k` is `(Pi.single i k, Pi.single j k)`. -/
@[simp]
theorem bidegree_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) (k : ℕ) :
    (Matrix.single i j k).bidegree = (Pi.single i k, Pi.single j k) := by
  ext a
  · by_cases ha : i = a <;> simp [Matrix.single_apply, ha, eq_comm]
  · by_cases ha : j = a <;> simp [Matrix.single_apply, ha, eq_comm]

/-- The zero matrix has total degree `0`. -/
@[simp]
theorem degree_zero : (0 : Matrix m n ℕ).degree = 0 := by
  simp [degree_def]

/-- Matrix total degree is additive. -/
@[simp]
theorem degree_add (M N : Matrix m n ℕ) :
    (M + N).degree = M.degree + N.degree := by
  simp [degree_def, Finset.sum_add_distrib]

/-- The total degree of `Matrix.single i j k` is `k`. -/
@[simp]
theorem degree_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) (k : ℕ) :
    (Matrix.single i j k).degree = k := by
  simp [degree_def, Matrix.single_apply, ite_and]

/-- The sum of the row sums of `M` equals its total degree. -/
theorem sum_bidegree_fst (M : Matrix m n ℕ) :
    ∑ i, M.bidegree.1 i = M.degree := (rfl)

/-- The sum of the column sums of `M` equals its total degree. -/
theorem sum_bidegree_snd (M : Matrix m n ℕ) :
    ∑ j, M.bidegree.2 j = M.degree :=
  (hasMarginals_bidegree M).sum_eq.symm

/-- Exponent matrices of total degree `r` correspond to degree-`r` finitely supported functions on
`m × n`. -/
noncomputable def degreeEquivFinsupp (r : ℕ) :
    {M : Matrix m n ℕ // M.degree = r} ≃ {d : (m × n) →₀ ℕ // d.degree = r} :=
  (Matrix.of.symm.trans ((Equiv.curry m n ℕ).symm.trans Finsupp.equivFunOnFinite.symm)).subtypeEquiv
    fun M => by
      simp only [Equiv.trans_apply, Finsupp.degree_eq_sum, Fintype.sum_prod_type,
        Finsupp.coe_equivFunOnFinite_symm, Equiv.curry_symm_apply, Function.uncurry_apply_pair,
        Matrix.of_symm_apply, degree_def]

/-- Applying `degreeEquivFinsupp` returns `Finsupp.equivFunOnFinite.symm` on the uncurried matrix
entries. -/
@[simp]
theorem degreeEquivFinsupp_apply_coe (r : ℕ) (M : {M : Matrix m n ℕ // M.degree = r}) :
    (degreeEquivFinsupp r M).val = Finsupp.equivFunOnFinite.symm (Function.uncurry M.val) :=
  (rfl)

/-- Applying the inverse of `degreeEquivFinsupp` returns the matrix with entries `d (i, j)`. -/
@[simp]
theorem degreeEquivFinsupp_symm_apply_coe (r : ℕ) (d : {d : (m × n) →₀ ℕ // d.degree = r}) :
    ((degreeEquivFinsupp r).symm d).val = Matrix.of fun i j => d.val (i, j) :=
  (rfl)

noncomputable instance [DecidableEq m] [DecidableEq n] (r : ℕ) :
    Fintype {M : Matrix m n ℕ // M.degree = r} :=
  Fintype.ofEquiv {d : (m × n) →₀ ℕ // d.degree = r} (degreeEquivFinsupp r).symm

instance (r : ℕ) : Finite {M : Matrix m n ℕ // M.degree = r} := by
  classical exact inferInstance

instance (d : (m → ℕ) × (n → ℕ)) : Finite {M : Matrix m n ℕ // M.bidegree = d} :=
  Finite.of_injective
    (fun M : {M : Matrix m n ℕ // M.bidegree = d} =>
      (⟨M.val, by rw [← sum_bidegree_fst, M.property]⟩ :
        {M : Matrix m n ℕ // M.degree = ∑ i, d.1 i}))
    fun _ _ h => Subtype.ext
      (congrArg (Subtype.val : {M : Matrix m n ℕ // M.degree = ∑ i, d.1 i} → _) h)

end Matrix

end
