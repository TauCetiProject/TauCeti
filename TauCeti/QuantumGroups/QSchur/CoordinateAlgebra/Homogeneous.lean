/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.Basis
public import TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.Bialgebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# Grading and homogeneous subcoalgebras of `O_q(ι)`

For a commutative ring `R`, a unit `q : Rˣ`, and a finite linearly ordered type `ι`, this file
equips Manin's quantized coordinate algebra `TauCeti.QuantizedCoordinateAlgebra q ι` with its
bidegree grading and total-degree grading, and constructs its finite-rank homogeneous subcoalgebras
`O_q(ι, r)`. Base change compatibility is in
`TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.BaseChange`.

To each exponent matrix `M : Matrix ι ι ℕ` we attach its row-and-column sum pair
`Matrix.bidegree M` and its total degree `Matrix.degree M`. The spans of the normally ordered
monomials in each bidegree fiber and each total-degree fiber define the submodules
`bidegreeSubmodule q d` and `homogeneousSubmodule q ι r`.

To prove that multiplication adds bidegrees without straightening words, we construct a bidegree
scaling algebra map `O_q(ι) →ₐ[R] MvPolynomial (ι ⊕ ι) R ⊗[R] O_q(ι)` sending
`x_(i, j) ↦ (X (inl i) * X (inr j)) ⊗ₜ x_(i, j)`. Using the normally ordered monomial basis,
`a ∈ bidegreeSubmodule q d` holds if and only if `a` is an eigenvector of this map with eigenvalue
the corresponding monomial in `MvPolynomial (ι ⊕ ι) R`. Multiplicativity of both gradings follows
immediately, yielding `GradedAlgebra` instances for both bidegree and total degree.

Comultiplication carries `bidegreeSubmodule q (λ, ν)` into
`⨆ μ, Submodule.map₂ TensorProduct.mk (bidegreeSubmodule q (λ, μ)) (bidegreeSubmodule q (μ, ν))`,
and hence carries `homogeneousSubmodule q ι r` into its tensor square, producing the finite-rank
free subcoalgebra `TauCeti.QuantizedCoordinateAlgebra.homogeneousSubcoalgebra q ι r` of rank
`(Fintype.card ι * Fintype.card ι).multichoose r` together with its internal direct-sum
decomposition into bidegree pieces.

## Main definitions

* `Matrix.bidegree`, `Matrix.degree`: row/column sums and total degree of an exponent matrix.
* `TauCeti.QuantizedCoordinateAlgebra.bidegreeSubmodule`,
  `TauCeti.QuantizedCoordinateAlgebra.bidegreeBasis`: the bidegree-`(λ, μ)` submodule `O_q[λ, μ]`
  and its basis of normally ordered monomials.
* `TauCeti.QuantizedCoordinateAlgebra.homogeneousSubmodule`,
  `TauCeti.QuantizedCoordinateAlgebra.homogeneousBasis`: the degree-`r` submodule `O_q(ι, r)` and
  its finite basis of normally ordered monomials.
* `TauCeti.QuantizedCoordinateAlgebra.homogeneousSubcoalgebra`: `O_q(ι, r)` as a finite-rank free
  subcoalgebra of `O_q(ι)`.

## Main results

* `TauCeti.QuantizedCoordinateAlgebra.instGradedAlgebraBidegree`,
  `TauCeti.QuantizedCoordinateAlgebra.instGradedAlgebraHomogeneous`: bidegree and total-degree
  `GradedAlgebra` structures on `O_q(ι)`.
* `TauCeti.QuantizedCoordinateAlgebra.comul_mem_iSup_bidegree_tensor`,
  `TauCeti.QuantizedCoordinateAlgebra.comul_mem_homogeneous_tensorSquare`: comultiplication
  preserves bidegree and total degree.
* `TauCeti.QuantizedCoordinateAlgebra.isInternal_bidegree_homogeneousSubmodule`:
  `O_q(ι, r) = ⨁_{λ, μ} O_q[λ, μ]`.
* `TauCeti.QuantizedCoordinateAlgebra.finrank_homogeneousSubmodule`:
  `Module.finrank R (homogeneousSubmodule q ι r) = (Fintype.card ι * Fintype.card ι).multichoose r`.

## References

* J. Brundan, *The q-Schur category and polynomial tilting modules for quantum `GL_n`*,
  Pacific J. Math. 336 (2025), 63–112, §3, (3-7)–(3-10), (3-14).
-/

public section

open scoped DirectSum TensorProduct

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The bidegree `(rowSums, colSums)` of an exponent matrix `M : Matrix ι ι ℕ`. -/
def bidegree (M : Matrix ι ι ℕ) : (ι → ℕ) × (ι → ℕ) :=
  (fun i => ∑ j, M i j, fun j => ∑ i, M i j)

/-- The total degree (sum of all entries) of an exponent matrix `M : Matrix ι ι ℕ`. -/
def degree (M : Matrix ι ι ℕ) : ℕ :=
  ∑ i, ∑ j, M i j

/-- The `i`-th entry of the first component of `M.bidegree` is the `i`-th row sum of `M`. -/
@[simp]
theorem bidegree_fst_apply (M : Matrix ι ι ℕ) (i : ι) : M.bidegree.1 i = ∑ j, M i j := (rfl)

/-- The `j`-th entry of the second component of `M.bidegree` is the `j`-th column sum of `M`. -/
@[simp]
theorem bidegree_snd_apply (M : Matrix ι ι ℕ) (j : ι) : M.bidegree.2 j = ∑ i, M i j := (rfl)

/-- Unfolding formula for `Matrix.degree`. -/
theorem degree_def (M : Matrix ι ι ℕ) : M.degree = ∑ i, ∑ j, M i j := (rfl)

/-- The zero matrix has bidegree `0`. -/
@[simp]
theorem bidegree_zero : (0 : Matrix ι ι ℕ).bidegree = 0 := by
  ext <;> simp

/-- Matrix bidegree is additive. -/
@[simp]
theorem bidegree_add (M N : Matrix ι ι ℕ) :
    (M + N).bidegree = M.bidegree + N.bidegree := by
  ext <;> simp [Finset.sum_add_distrib]

/-- The bidegree of `Matrix.single i j k` is `(Pi.single i k, Pi.single j k)`. -/
@[simp]
theorem bidegree_single [DecidableEq ι] (i j : ι) (k : ℕ) :
    (Matrix.single i j k).bidegree = (Pi.single i k, Pi.single j k) := by
  ext a
  · by_cases ha : i = a <;> simp [Matrix.single_apply, ha, eq_comm]
  · by_cases ha : j = a <;> simp [Matrix.single_apply, ha, eq_comm]

/-- The zero matrix has total degree `0`. -/
@[simp]
theorem degree_zero : (0 : Matrix ι ι ℕ).degree = 0 := by
  simp [degree_def]

/-- Matrix total degree is additive. -/
@[simp]
theorem degree_add (M N : Matrix ι ι ℕ) :
    (M + N).degree = M.degree + N.degree := by
  simp [degree_def, Finset.sum_add_distrib]

/-- The total degree of `Matrix.single i j k` is `k`. -/
@[simp]
theorem degree_single [DecidableEq ι] (i j : ι) (k : ℕ) :
    (Matrix.single i j k).degree = k := by
  simp [degree_def, Matrix.single_apply, ite_and]

/-- The sum of the row sums of `M` equals its total degree. -/
theorem sum_bidegree_fst (M : Matrix ι ι ℕ) :
    ∑ i, M.bidegree.1 i = M.degree := (rfl)

/-- The sum of the column sums of `M` equals its total degree. -/
theorem sum_bidegree_snd (M : Matrix ι ι ℕ) :
    ∑ j, M.bidegree.2 j = M.degree :=
  Finset.sum_comm

/-- Exponent matrices of total degree `r` correspond to degree-`r` finitely supported functions on
`ι × ι`. -/
noncomputable def degreeEquivFinsupp (r : ℕ) :
    {M : Matrix ι ι ℕ // M.degree = r} ≃ {d : (ι × ι) →₀ ℕ // d.degree = r} where
  toFun M := ⟨Finsupp.equivFunOnFinite.symm (Function.uncurry M.val), by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    exact M.property⟩
  invFun d := ⟨Matrix.of fun i j => d.val (i, j), by
    have hd := d.property
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type] at hd
    simpa [degree_def] using hd⟩
  left_inv M := Subtype.ext (Matrix.ext fun _ _ => rfl)
  right_inv d := Subtype.ext (Finsupp.ext fun ⟨_, _⟩ => rfl)

noncomputable instance [DecidableEq ι] (r : ℕ) :
    Fintype {M : Matrix ι ι ℕ // M.degree = r} :=
  Fintype.ofEquiv {d : (ι × ι) →₀ ℕ // d.degree = r} (degreeEquivFinsupp r).symm

instance (r : ℕ) : Finite {M : Matrix ι ι ℕ // M.degree = r} := by
  classical exact inferInstance

instance (d : (ι → ℕ) × (ι → ℕ)) : Finite {M : Matrix ι ι ℕ // M.bidegree = d} :=
  Finite.of_injective
    (fun M : {M : Matrix ι ι ℕ // M.bidegree = d} =>
      (⟨M.val, by rw [← sum_bidegree_fst, M.property]⟩ :
        {M : Matrix ι ι ℕ // M.degree = ∑ i, d.1 i}))
    fun _ _ h => Subtype.ext
      (congrArg (Subtype.val : {M : Matrix ι ι ℕ // M.degree = ∑ i, d.1 i} → _) h)

end Matrix

namespace TauCeti.QuantizedCoordinateAlgebra

section Bidegree

variable {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The bidegree-`d` component `O_q[λ, μ]` of `O_q(ι)`, spanned by the normally ordered monomials
whose exponent matrix has bidegree `d = (λ, μ)`. -/
noncomputable def bidegreeSubmodule (d : (ι → ℕ) × (ι → ℕ)) :
    Submodule R (QuantizedCoordinateAlgebra q ι) :=
  Submodule.span R (normalMonomial q '' {M : Matrix ι ι ℕ | M.bidegree = d})

private theorem bidegreeSubmodule_eq_span_basis (d : (ι → ℕ) × (ι → ℕ)) :
    bidegreeSubmodule q d =
      Submodule.span R (normalMonomialBasis q '' {M : Matrix ι ι ℕ | M.bidegree = d}) := by
  rw [bidegreeSubmodule, coe_normalMonomialBasis]

/-- Membership in `bidegreeSubmodule q d` means that every nonzero monomial coordinate has
bidegree `d`. -/
theorem mem_bidegreeSubmodule_iff (d : (ι → ℕ) × (ι → ℕ))
    (a : QuantizedCoordinateAlgebra q ι) :
    a ∈ bidegreeSubmodule q d ↔
      ∀ M, (normalMonomialBasis q).repr a M ≠ 0 → M.bidegree = d := by
  rw [bidegreeSubmodule_eq_span_basis, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]

/-- Every normally ordered monomial lies in its bidegree component. -/
theorem normalMonomial_mem_bidegreeSubmodule (M : Matrix ι ι ℕ) :
    normalMonomial q M ∈ bidegreeSubmodule q M.bidegree :=
  Submodule.subset_span ⟨M, rfl, rfl⟩

/-- The generator `x_(i, j)` has bidegree `(Pi.single i 1, Pi.single j 1)`. -/
theorem fundamentalMatrix_mem_bidegreeSubmodule (i j : ι) :
    fundamentalMatrix q i j ∈ bidegreeSubmodule q (Pi.single i 1, Pi.single j 1) := by
  have h := normalMonomial_mem_bidegreeSubmodule q (Matrix.single i j 1)
  simpa only [normalMonomial_single, pow_one, Matrix.bidegree_single] using h

/-- The normally ordered monomial basis of the bidegree component `O_q[λ, μ]`. -/
noncomputable def bidegreeBasis (d : (ι → ℕ) × (ι → ℕ)) :
    Module.Basis {M : Matrix ι ι ℕ // M.bidegree = d} R (bidegreeSubmodule q d) :=
  ((normalMonomialBasis q).spanImageFiber Matrix.bidegree d).map
    (LinearEquiv.ofEq _ _ (bidegreeSubmodule_eq_span_basis q d).symm)

/-- The basis vector of `bidegreeBasis` indexed by `M` is `normalMonomial q M`. -/
@[simp]
theorem coe_bidegreeBasis (d : (ι → ℕ) × (ι → ℕ))
    (M : {M : Matrix ι ι ℕ // M.bidegree = d}) :
    (bidegreeBasis q d M : QuantizedCoordinateAlgebra q ι) = normalMonomial q M.val := by
  simp [bidegreeBasis]

/-- Coordinates in `bidegreeBasis` agree with coordinates in `normalMonomialBasis`. -/
@[simp]
theorem bidegreeBasis_repr_apply (d : (ι → ℕ) × (ι → ℕ)) (a : bidegreeSubmodule q d)
    (M : {M : Matrix ι ι ℕ // M.bidegree = d}) :
    (bidegreeBasis q d).repr a M = (normalMonomialBasis q).repr (a : QuantizedCoordinateAlgebra q ι)
      M.val := by
  simp [bidegreeBasis]

instance (d : (ι → ℕ) × (ι → ℕ)) : Module.Free R (bidegreeSubmodule q d) :=
  Module.Free.of_basis (bidegreeBasis q d)

instance (d : (ι → ℕ) × (ι → ℕ)) : Module.Finite R (bidegreeSubmodule q d) :=
  Module.Finite.of_basis (bidegreeBasis q d)

/-- `O_q(ι)` decomposes as the internal direct sum of its bidegree components. -/
theorem isInternal_bidegreeSubmodule :
    DirectSum.IsInternal (bidegreeSubmodule q (ι := ι)) := by
  have h : bidegreeSubmodule q (ι := ι) =
      fun d => Submodule.span R
        (normalMonomialBasis q '' {M : Matrix ι ι ℕ | M.bidegree = d}) :=
    funext (bidegreeSubmodule_eq_span_basis q)
  rw [h]
  exact (normalMonomialBasis q).isInternal_span_image_fiber Matrix.bidegree

private noncomputable def pairFinsupp {ι : Type*} [Fintype ι] :
    ((ι → ℕ) × (ι → ℕ)) ≃ₗ[ℕ] ((ι ⊕ ι) →₀ ℕ) :=
  (LinearEquiv.sumArrowLequivProdArrow ι ι ℕ ℕ).symm.trans
    (Finsupp.linearEquivFunOnFinite ℕ ℕ (ι ⊕ ι)).symm

@[to_additive]
private theorem prod_map_normalOrderList {M : Type*} [CommMonoid M] {ι : Type*} [LinearOrder ι]
    [Fintype ι] (g : ι × ι → M) :
    (((Finset.univ.sort (· ≤ ·) : List ι).flatMap fun j =>
      (Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun i => (i, j)).map g).prod =
      ∏ j : ι, ∏ i : ι, g (i, j) := by
  rw [List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map]
  simp only [Function.comp_def, List.map_map]
  have hsort (h : ι → M) :
      ((Finset.univ.sort (· ≤ ·) : List ι).map h).prod = ∏ x, h x := by
    rw [← List.prod_toFinset h (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hrev (h : ι → M) :
      ((Finset.univ.sort (· ≤ ·) : List ι).reverse.map h).prod = ∏ x, h x := by
    rw [List.map_reverse, List.prod_reverse]; exact hsort h
  simp_rw [hrev, hsort]

private noncomputable def bidegreeScale :
    QuantizedCoordinateAlgebra q ι →ₐ[R]
      MvPolynomial (ι ⊕ ι) R ⊗[R] QuantizedCoordinateAlgebra q ι :=
  lift
    (Matrix.of fun i j =>
      (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) ⊗ₜ[R]
        fundamentalMatrix q i j)
    { commute_of_lt_of_lt := fun i j k l hik hlj => by
        simp only [Matrix.of_apply, Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]
        rw [((isQuantum_fundamentalMatrix q).commute_of_lt_of_lt hik hlj).eq]
        congr 1; ring
      mul_eq_mul_sub_of_lt_of_lt := fun i j k l hki hlj => by
        simp only [Matrix.of_apply, Algebra.TensorProduct.tmul_mul_tmul,
          (isQuantum_fundamentalMatrix q).mul_eq_mul_sub_of_lt_of_lt hki hlj,
          TensorProduct.tmul_sub, TensorProduct.tmul_smul]
        have h1 : (MvPolynomial.X (R := R) (Sum.inl i) * MvPolynomial.X (Sum.inr j)) *
            (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr l)) =
            (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr l)) *
              (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) := by ring
        have h2 : (MvPolynomial.X (R := R) (Sum.inl i) * MvPolynomial.X (Sum.inr j)) *
            (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr l)) =
            (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr l)) *
              (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j)) := by ring
        rw [← h1, ← h2]
      mul_eq_inv_smul_mul_of_lt := fun i j l hlj => by
        simp only [Matrix.of_apply, Algebra.TensorProduct.tmul_mul_tmul,
          (isQuantum_fundamentalMatrix q).mul_eq_inv_smul_mul_of_lt hlj, TensorProduct.tmul_smul]
        congr 2; ring
      mul_eq_smul_mul_of_lt := fun i k j hik => by
        simp only [Matrix.of_apply, Algebra.TensorProduct.tmul_mul_tmul,
          (isQuantum_fundamentalMatrix q).mul_eq_smul_mul_of_lt hik, TensorProduct.tmul_smul]
        congr 2; ring }

private theorem bidegreeScale_normalMonomial (M : Matrix ι ι ℕ) :
    bidegreeScale q (normalMonomial q M) =
      MvPolynomial.monomial (pairFinsupp M.bidegree) (1 : R) ⊗ₜ[R]
        normalMonomial q M := by
  rw [normalMonomial_eq_prod_map, map_list_prod, List.map_map]
  have hstep :
      (fun p : ι × ι => bidegreeScale q (fundamentalMatrix q p.1 p.2 ^ M p.1 p.2)) =
      fun p : ι × ι =>
        ((MvPolynomial.X (R := R) (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) ^ M p.1 p.2) ⊗ₜ[R]
          (fundamentalMatrix q p.1 p.2 ^ M p.1 p.2) := by
    funext p
    simp only [map_pow, bidegreeScale, lift_fundamentalMatrix, Matrix.of_apply,
      Algebra.TensorProduct.tmul_pow]
  simp only [Function.comp_def] at *
  rw [hstep, List.prod_map_tmul]
  congr 1
  rw [prod_map_normalOrderList]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  have h1 : (∏ j : ι, ∏ i : ι, (MvPolynomial.X (R := R) (Sum.inl i : ι ⊕ ι)) ^ M i j) =
      ∏ i : ι, (MvPolynomial.X (R := R) (Sum.inl i : ι ⊕ ι)) ^ M.bidegree.1 i := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ =>
      Finset.prod_pow_eq_pow_sum Finset.univ (fun j => M i j) _
  have h2 : (∏ j : ι, ∏ i : ι, (MvPolynomial.X (R := R) (Sum.inr j : ι ⊕ ι)) ^ M i j) =
      ∏ j : ι, (MvPolynomial.X (R := R) (Sum.inr j : ι ⊕ ι)) ^ M.bidegree.2 j :=
    Finset.prod_congr rfl fun j _ =>
      Finset.prod_pow_eq_pow_sum Finset.univ (fun i => M i j) _
  rw [h1, h2, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type]
  simp only [pairFinsupp, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_symm_apply]
  congr 1

private theorem bidegreeScale_eq_of_mem {d : (ι → ℕ) × (ι → ℕ)}
    {a : QuantizedCoordinateAlgebra q ι} (ha : a ∈ bidegreeSubmodule q d) :
    bidegreeScale q a = MvPolynomial.monomial (pairFinsupp d) (1 : R) ⊗ₜ[R] a := by
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
    simp only [map_add, hx, hy, TensorProduct.tmul_add]) (fun r x _ hx => by
    simp only [map_smul, hx, TensorProduct.tmul_smul]) ha
  rintro _ ⟨M, hM, rfl⟩
  rw [bidegreeScale_normalMonomial, hM]

private theorem mem_bidegreeSubmodule_of_bidegreeScale_eq {d : (ι → ℕ) × (ι → ℕ)}
    {a : QuantizedCoordinateAlgebra q ι}
    (h : bidegreeScale q a = MvPolynomial.monomial (pairFinsupp d) (1 : R) ⊗ₜ[R] a) :
    a ∈ bidegreeSubmodule q d := by
  rw [mem_bidegreeSubmodule_iff]
  intro M₀ hM₀
  by_contra hne
  let proj : MvPolynomial (ι ⊕ ι) R ⊗[R] QuantizedCoordinateAlgebra q ι →ₗ[R]
      QuantizedCoordinateAlgebra q ι :=
    (TensorProduct.lid R (QuantizedCoordinateAlgebra q ι)).toLinearMap ∘ₗ
      (MvPolynomial.lcoeff R (pairFinsupp M₀.bidegree)).rTensor _
  have hproj_tmul (p : MvPolynomial (ι ⊕ ι) R) (x : QuantizedCoordinateAlgebra q ι) :
      proj (p ⊗ₜ[R] x) = p.coeff (pairFinsupp M₀.bidegree) • x := by
    simp [proj]
  have hL : proj (bidegreeScale q a) =
      ∑ M ∈ ((normalMonomialBasis q).repr a).support,
        ((normalMonomialBasis q).repr a M *
          (MvPolynomial.monomial (pairFinsupp M.bidegree) (1 : R)).coeff
            (pairFinsupp M₀.bidegree)) • normalMonomial q M := by
    conv_lhs =>
      rw [← (normalMonomialBasis q).linearCombination_repr a, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, map_sum, map_smul, normalMonomialBasis_apply,
      bidegreeScale_normalMonomial, hproj_tmul, smul_smul]
  have hR : proj (MvPolynomial.monomial (pairFinsupp d) (1 : R) ⊗ₜ[R] a) = 0 := by
    rw [hproj_tmul, MvPolynomial.coeff_monomial]
    have hne' : pairFinsupp M₀.bidegree ≠ pairFinsupp d :=
      fun heq => hne (pairFinsupp.injective heq)
    simp [hne']
  let evalM₀ : QuantizedCoordinateAlgebra q ι →ₗ[R] R :=
    FunLike.evalLinearMap R (Matrix ι ι ℕ →₀ R) M₀ ∘ₗ (normalMonomialBasis q).repr.toLinearMap
  have hcoord := congrArg evalM₀ (hL.symm.trans (h.symm ▸ hR))
  simp only [map_sum, map_smul, map_zero, evalM₀, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    normalMonomialBasis_repr_normalMonomial, Finsupp.single_apply] at hcoord
  rw [Finset.sum_eq_single M₀ (fun M _ hM => by simp [hM.symm])
    (fun hnot => absurd (Finsupp.mem_support_iff.mpr hM₀) hnot)] at hcoord
  simp only [MvPolynomial.coeff_monomial, ite_true, smul_eq_mul, mul_one] at hcoord
  exact hM₀ hcoord

/-- Multiplication adds bidegrees in `O_q(ι)`. -/
theorem mul_mem_bidegreeSubmodule {d₁ d₂ : (ι → ℕ) × (ι → ℕ)}
    {a b : QuantizedCoordinateAlgebra q ι}
    (ha : a ∈ bidegreeSubmodule q d₁) (hb : b ∈ bidegreeSubmodule q d₂) :
    a * b ∈ bidegreeSubmodule q (d₁ + d₂) := by
  refine mem_bidegreeSubmodule_of_bidegreeScale_eq q ?_
  rw [map_mul, bidegreeScale_eq_of_mem q ha, bidegreeScale_eq_of_mem q hb,
    Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul_monomial, mul_one,
    ← map_add pairFinsupp]

/-- The bidegree grading on Manin's quantized coordinate algebra `O_q(ι)`. -/
noncomputable instance instGradedAlgebraBidegree : GradedAlgebra (bidegreeSubmodule q (ι := ι))
    where
  one_mem := by
    simpa only [normalMonomial_zero, Matrix.bidegree_zero] using
      normalMonomial_mem_bidegreeSubmodule q (0 : Matrix ι ι ℕ)
  mul_mem _ _ _ _ ha hb := mul_mem_bidegreeSubmodule q ha hb
  toDecomposition := (isInternal_bidegreeSubmodule q).chooseDecomposition

/-- The bidegree decomposition places a normally ordered monomial in its bidegree summand. -/
@[simp]
theorem decompose_bidegree_normalMonomial (M : Matrix ι ι ℕ) :
    DirectSum.decompose (bidegreeSubmodule q) (normalMonomial q M) =
      DirectSum.of (fun d => bidegreeSubmodule q d) M.bidegree
        ⟨normalMonomial q M, normalMonomial_mem_bidegreeSubmodule q M⟩ :=
  DirectSum.decompose_of_mem _ (normalMonomial_mem_bidegreeSubmodule q M)

end Bidegree

section Homogeneous

variable {R : Type*} [CommRing R] (q : Rˣ) (ι : Type*) [LinearOrder ι] [Fintype ι]

/-- The homogeneous component `O_q(ι, r)` of total degree `r` in `O_q(ι)`, spanned by the normally
ordered monomials of total degree `r`. -/
noncomputable def homogeneousSubmodule (r : ℕ) : Submodule R (QuantizedCoordinateAlgebra q ι) :=
  Submodule.span R (normalMonomial q '' {M : Matrix ι ι ℕ | M.degree = r})

private theorem homogeneousSubmodule_eq_span_basis (r : ℕ) :
    homogeneousSubmodule q ι r =
      Submodule.span R (normalMonomialBasis q '' {M : Matrix ι ι ℕ | M.degree = r}) := by
  rw [homogeneousSubmodule, coe_normalMonomialBasis]

/-- Membership in `homogeneousSubmodule q ι r` means that every nonzero monomial coordinate has
total degree `r`. -/
theorem mem_homogeneousSubmodule_iff (r : ℕ) (a : QuantizedCoordinateAlgebra q ι) :
    a ∈ homogeneousSubmodule q ι r ↔
      ∀ M, (normalMonomialBasis q).repr a M ≠ 0 → M.degree = r := by
  rw [homogeneousSubmodule_eq_span_basis, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]

/-- Every normally ordered monomial lies in the homogeneous component of its total degree. -/
theorem normalMonomial_mem_homogeneousSubmodule {ι : Type*} [LinearOrder ι] [Fintype ι]
    (M : Matrix ι ι ℕ) :
    normalMonomial q M ∈ homogeneousSubmodule q ι M.degree :=
  Submodule.subset_span ⟨M, rfl, rfl⟩

/-- Every generator `x_(i, j)` is homogeneous of degree `1`. -/
theorem fundamentalMatrix_mem_homogeneousSubmodule {ι : Type*} [LinearOrder ι] [Fintype ι]
    (i j : ι) :
    fundamentalMatrix q i j ∈ homogeneousSubmodule q ι 1 := by
  have h := normalMonomial_mem_homogeneousSubmodule q (Matrix.single i j 1)
  simpa only [normalMonomial_single, pow_one, Matrix.degree_single] using h

/-- Every bidegree component `O_q[λ, μ]` lies in the total-degree component of `∑ i, λ i`. -/
theorem bidegreeSubmodule_le_homogeneousSubmodule_fst {ι : Type*} [LinearOrder ι] [Fintype ι]
    (d : (ι → ℕ) × (ι → ℕ)) :
    bidegreeSubmodule q d ≤ homogeneousSubmodule q ι (∑ i, d.1 i) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hM, rfl⟩
  have hdeg : M.degree = ∑ i, d.1 i := by rw [← Matrix.sum_bidegree_fst, hM]
  exact hdeg ▸ normalMonomial_mem_homogeneousSubmodule q M

/-- Every bidegree component `O_q[λ, μ]` lies in the total-degree component of `∑ j, μ j`. -/
theorem bidegreeSubmodule_le_homogeneousSubmodule_snd {ι : Type*} [LinearOrder ι] [Fintype ι]
    (d : (ι → ℕ) × (ι → ℕ)) :
    bidegreeSubmodule q d ≤ homogeneousSubmodule q ι (∑ j, d.2 j) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hM, rfl⟩
  have hdeg : M.degree = ∑ j, d.2 j := by rw [← Matrix.sum_bidegree_snd, hM]
  exact hdeg ▸ normalMonomial_mem_homogeneousSubmodule q M

/-- Multiplication adds total degrees in `O_q(ι)`. -/
theorem mul_mem_homogeneousSubmodule {ι : Type*} [LinearOrder ι] [Fintype ι]
    {r s : ℕ} {a b : QuantizedCoordinateAlgebra q ι}
    (ha : a ∈ homogeneousSubmodule q ι r) (hb : b ∈ homogeneousSubmodule q ι s) :
    a * b ∈ homogeneousSubmodule q ι (r + s) := by
  have hmul : homogeneousSubmodule q ι r * homogeneousSubmodule q ι s ≤
      homogeneousSubmodule q ι (r + s) := by
    rw [homogeneousSubmodule, homogeneousSubmodule, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨M, hM, rfl⟩, _, ⟨N, hN, rfl⟩, rfl⟩
    have hprod := mul_mem_bidegreeSubmodule q (normalMonomial_mem_bidegreeSubmodule q M)
      (normalMonomial_mem_bidegreeSubmodule q N)
    have hdeg : ∑ i, (M.bidegree + N.bidegree).1 i = r + s := by
      simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib, Matrix.sum_bidegree_fst]
      exact congrArg₂ (· + ·) hM hN
    exact hdeg ▸ bidegreeSubmodule_le_homogeneousSubmodule_fst q _ hprod
  exact hmul (Submodule.mul_mem_mul ha hb)

/-- `O_q(ι)` decomposes as the internal direct sum of its total-degree homogeneous components. -/
theorem isInternal_homogeneousSubmodule :
    DirectSum.IsInternal (homogeneousSubmodule q ι) := by
  have h : homogeneousSubmodule q ι =
      fun r => Submodule.span R
        (normalMonomialBasis q '' {M : Matrix ι ι ℕ | M.degree = r}) :=
    funext (homogeneousSubmodule_eq_span_basis q ι)
  rw [h]
  exact (normalMonomialBasis q).isInternal_span_image_fiber Matrix.degree

/-- The total-degree grading on Manin's quantized coordinate algebra `O_q(ι)`. -/
noncomputable instance instGradedAlgebraHomogeneous :
    GradedAlgebra (homogeneousSubmodule q ι) where
  one_mem := by
    simpa only [normalMonomial_zero, Matrix.degree_zero] using
      normalMonomial_mem_homogeneousSubmodule q (0 : Matrix ι ι ℕ)
  mul_mem _ _ _ _ ha hb := mul_mem_homogeneousSubmodule q ha hb
  toDecomposition := (isInternal_homogeneousSubmodule q ι).chooseDecomposition

/-- The total-degree decomposition places a normally ordered monomial in its degree summand. -/
@[simp]
theorem decompose_homogeneous_normalMonomial {ι : Type*} [LinearOrder ι] [Fintype ι]
    (M : Matrix ι ι ℕ) :
    DirectSum.decompose (homogeneousSubmodule q ι) (normalMonomial q M) =
      DirectSum.of (fun r => homogeneousSubmodule q ι r) M.degree
        ⟨normalMonomial q M, normalMonomial_mem_homogeneousSubmodule q M⟩ :=
  DirectSum.decompose_of_mem _ (normalMonomial_mem_homogeneousSubmodule q M)

/-- The normally ordered monomial basis of the degree-`r` homogeneous component `O_q(ι, r)`. -/
noncomputable def homogeneousBasis (r : ℕ) :
    Module.Basis {M : Matrix ι ι ℕ // M.degree = r} R (homogeneousSubmodule q ι r) :=
  ((normalMonomialBasis q).spanImageFiber Matrix.degree r).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_span_basis q ι r).symm)

/-- The basis vector of `homogeneousBasis` indexed by `M` is `normalMonomial q M`. -/
@[simp]
theorem coe_homogeneousBasis (r : ℕ) (M : {M : Matrix ι ι ℕ // M.degree = r}) :
    (homogeneousBasis q ι r M : QuantizedCoordinateAlgebra q ι) = normalMonomial q M.val := by
  simp [homogeneousBasis]

/-- Coordinates in `homogeneousBasis` agree with coordinates in `normalMonomialBasis`. -/
@[simp]
theorem homogeneousBasis_repr_apply (r : ℕ) (a : homogeneousSubmodule q ι r)
    (M : {M : Matrix ι ι ℕ // M.degree = r}) :
    (homogeneousBasis q ι r).repr a M =
      (normalMonomialBasis q).repr (a : QuantizedCoordinateAlgebra q ι) M.val := by
  simp [homogeneousBasis]

instance (r : ℕ) : Module.Free R (homogeneousSubmodule q ι r) :=
  Module.Free.of_basis (homogeneousBasis q ι r)

instance (r : ℕ) : Module.Finite R (homogeneousSubmodule q ι r) :=
  Module.Finite.of_basis (homogeneousBasis q ι r)

/-- The degree-`r` homogeneous component `O_q(ι, r)` decomposes as the internal direct sum of the
bidegree pieces `O_q[λ, μ]` with `∑ i, λ i = r` and `∑ j, μ j = r` (Brundan (3-8)). -/
theorem isInternal_bidegree_homogeneousSubmodule (r : ℕ) :
    DirectSum.IsInternal
      (fun d : {d : (ι → ℕ) × (ι → ℕ) // ∑ i, d.1 i = r ∧ ∑ j, d.2 j = r} =>
        (bidegreeSubmodule q d.val).comap (homogeneousSubmodule q ι r).subtype) := by
  let w : {M : Matrix ι ι ℕ // M.degree = r} →
      {d : (ι → ℕ) × (ι → ℕ) // ∑ i, d.1 i = r ∧ ∑ j, d.2 j = r} :=
    fun M => ⟨M.val.bidegree,
      ⟨(Matrix.sum_bidegree_fst M.val).trans M.property,
        (Matrix.sum_bidegree_snd M.val).trans M.property⟩⟩
  have hfib (d : {d : (ι → ℕ) × (ι → ℕ) // ∑ i, d.1 i = r ∧ ∑ j, d.2 j = r}) :
      Submodule.span R (homogeneousBasis q ι r '' {M | w M = d}) =
        (bidegreeSubmodule q d.val).comap (homogeneousSubmodule q ι r).subtype := by
    ext a
    rw [Module.Basis.mem_span_image, Submodule.mem_comap, Submodule.coe_subtype,
      mem_bidegreeSubmodule_iff]
    constructor
    · intro ha M hM
      have hdeg : M.degree = r :=
        (mem_homogeneousSubmodule_iff q ι r a.val).mp a.property M hM
      have hmem : (⟨M, hdeg⟩ : {M : Matrix ι ι ℕ // M.degree = r}) ∈
          ((homogeneousBasis q ι r).repr a).support := by
        simpa [Finsupp.mem_support_iff] using hM
      exact congrArg Subtype.val (ha hmem)
    · intro ha M hM
      exact Subtype.ext (ha M.val (by simpa [Finsupp.mem_support_iff] using hM))
  have h := (homogeneousBasis q ι r).isInternal_span_image_fiber w
  simpa only [hfib] using h

/-- The rank of `O_q(ι, r)` is the number of degree-`r` monomials in `(Fintype.card ι)^2`
variables. -/
@[simp]
theorem finrank_homogeneousSubmodule [StrongRankCondition R] (r : ℕ) :
    Module.finrank R (homogeneousSubmodule q ι r) =
      (Fintype.card ι * Fintype.card ι).multichoose r := by
  rw [Module.finrank_eq_nat_card_basis (homogeneousBasis q ι r),
    Nat.card_congr (Matrix.degreeEquivFinsupp r)]
  -- Identify the subtype `{d // d.degree = r}` with the set coercion `↥{d | d.degree = r}`.
  change Nat.card ↥{d : (ι × ι) →₀ ℕ | d.degree = r} = _
  rw [Nat.card_coe_set_eq, Finsupp.ncard_setOf_degree_eq, Fintype.card_prod]

section Comul

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private noncomputable def bidegreeTensorTarget (lam nu : ι → ℕ) :
    Submodule R (QuantizedCoordinateAlgebra q ι ⊗[R] QuantizedCoordinateAlgebra q ι) :=
  ⨆ mu : ι → ℕ, Submodule.map₂
    (TensorProduct.mk R (QuantizedCoordinateAlgebra q ι) (QuantizedCoordinateAlgebra q ι))
    (bidegreeSubmodule q (lam, mu)) (bidegreeSubmodule q (mu, nu))

private theorem comul_mul_mem_bidegreeTensorTarget {lam₁ nu₁ lam₂ nu₂ : ι → ℕ}
    {a b : QuantizedCoordinateAlgebra q ι}
    (ha : Coalgebra.comul (R := R) a ∈ bidegreeTensorTarget q lam₁ nu₁)
    (hb : Coalgebra.comul (R := R) b ∈ bidegreeTensorTarget q lam₂ nu₂) :
    Coalgebra.comul (R := R) (a * b) ∈ bidegreeTensorTarget q (lam₁ + lam₂) (nu₁ + nu₂) := by
  have hpair (mu₁ mu₂ : ι → ℕ) :
      Submodule.map₂ (TensorProduct.mk R _ _) (bidegreeSubmodule q (lam₁, mu₁))
          (bidegreeSubmodule q (mu₁, nu₁)) *
        Submodule.map₂ (TensorProduct.mk R _ _) (bidegreeSubmodule q (lam₂, mu₂))
          (bidegreeSubmodule q (mu₂, nu₂)) ≤
        bidegreeTensorTarget q (lam₁ + lam₂) (nu₁ + nu₂) := by
    refine (Submodule.map₂_mk_mul_map₂_mk _ _ _ _).le.trans ?_
    refine (Submodule.map₂_le_map₂
      (Submodule.mul_le.mpr fun _ ha' _ hb' => mul_mem_bidegreeSubmodule q ha' hb')
      (Submodule.mul_le.mpr fun _ ha' _ hb' => mul_mem_bidegreeSubmodule q ha' hb')).trans ?_
    exact le_iSup (fun mu : ι → ℕ => Submodule.map₂ (TensorProduct.mk R _ _)
      (bidegreeSubmodule q (lam₁ + lam₂, mu)) (bidegreeSubmodule q (mu, nu₁ + nu₂))) (mu₁ + mu₂)
  have hmul : bidegreeTensorTarget q lam₁ nu₁ * bidegreeTensorTarget q lam₂ nu₂ ≤
      bidegreeTensorTarget q (lam₁ + lam₂) (nu₁ + nu₂) := by
    unfold bidegreeTensorTarget
    rw [Submodule.iSup_mul, iSup_le_iff]
    intro mu₁
    rw [Submodule.mul_iSup, iSup_le_iff]
    intro mu₂
    exact hpair mu₁ mu₂
  rw [← comul_apply, map_mul, comul_apply, comul_apply]
  exact hmul (Submodule.mul_mem_mul ha hb)

private theorem comul_one_mem_bidegreeTensorTarget :
    Coalgebra.comul (R := R) (1 : QuantizedCoordinateAlgebra q ι) ∈
      bidegreeTensorTarget q 0 0 := by
  rw [← comul_apply, map_one, Algebra.TensorProduct.one_def]
  have hone :
      (1 : QuantizedCoordinateAlgebra q ι) ∈ bidegreeSubmodule q ((0 : ι → ℕ), (0 : ι → ℕ)) := by
    have h0 := normalMonomial_mem_bidegreeSubmodule q (0 : Matrix ι ι ℕ)
    rw [normalMonomial_zero, Matrix.bidegree_zero] at h0
    exact h0
  exact Submodule.mem_iSup_of_mem 0 (Submodule.apply_mem_map₂ _ hone hone)

private theorem comul_pow_fundamentalMatrix_mem (i k : ι) (m : ℕ) :
    Coalgebra.comul (R := R) (fundamentalMatrix q i k ^ m) ∈
      bidegreeTensorTarget q (Pi.single i m) (Pi.single k m) := by
  induction m with
  | zero =>
    simpa only [pow_zero, Pi.single_zero] using comul_one_mem_bidegreeTensorTarget q (ι := ι)
  | succ m ih =>
    have hgen : Coalgebra.comul (R := R) (fundamentalMatrix q i k) ∈
        bidegreeTensorTarget q (Pi.single i 1) (Pi.single k 1) := by
      rw [comul_fundamentalMatrix]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.mem_iSup_of_mem (Pi.single j 1) (Submodule.apply_mem_map₂ _
          (fundamentalMatrix_mem_bidegreeSubmodule q i j)
          (fundamentalMatrix_mem_bidegreeSubmodule q j k))
    have hadd : Pi.single (M := fun _ => ℕ) i m + Pi.single i 1 = Pi.single i (m + 1) := by
      ext x; by_cases hx : x = i <;> simp [hx]
    have hadd' : Pi.single (M := fun _ => ℕ) k m + Pi.single k 1 = Pi.single k (m + 1) := by
      ext x; by_cases hx : x = k <;> simp [hx]
    rw [pow_succ, ← hadd, ← hadd']
    exact comul_mul_mem_bidegreeTensorTarget q ih hgen

private theorem comul_list_prod_mem {α : Type*} (l : List α)
    (f : α → QuantizedCoordinateAlgebra q ι) (lam nu : α → ι → ℕ)
    (hf : ∀ a ∈ l, Coalgebra.comul (R := R) (f a) ∈ bidegreeTensorTarget q (lam a) (nu a)) :
    Coalgebra.comul (R := R) (l.map f).prod ∈
      bidegreeTensorTarget q (l.map lam).sum (l.map nu).sum := by
  induction l with
  | nil => simpa using comul_one_mem_bidegreeTensorTarget q (ι := ι)
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact comul_mul_mem_bidegreeTensorTarget q (hf a List.mem_cons_self)
      (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

/-- Comultiplication maps `O_q[λ, ν]` into `⨆ μ, O_q[λ, μ] ⊗ O_q[μ, ν]`. -/
theorem comul_mem_iSup_bidegree_tensor {lam nu : ι → ℕ} {a : QuantizedCoordinateAlgebra q ι}
    (ha : a ∈ bidegreeSubmodule q (lam, nu)) :
    Coalgebra.comul (R := R) a ∈
      ⨆ mu : ι → ℕ, Submodule.map₂
        (TensorProduct.mk R (QuantizedCoordinateAlgebra q ι) (QuantizedCoordinateAlgebra q ι))
        (bidegreeSubmodule q (lam, mu)) (bidegreeSubmodule q (mu, nu)) := by
  -- Fold the `iSup` target into the private abbreviation `bidegreeTensorTarget`.
  change Coalgebra.comul (R := R) a ∈ bidegreeTensorTarget q lam nu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun r x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ r hx) ha
  rintro _ ⟨M, hM, rfl⟩
  let L : List (ι × ι) := (Finset.univ.sort (· ≤ ·) : List ι).flatMap fun j =>
    (Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun i => (i, j)
  have hlam : (L.map fun p => Pi.single p.1 (M p.1 p.2)).sum = lam := by
    rw [sum_map_normalOrderList]
    ext i
    have h1 : ∑ j, M i j = lam i := by rw [← Matrix.bidegree_fst_apply, hM]
    simp [Finset.sum_apply, Pi.single_apply, h1]
  have hnu : (L.map fun p => Pi.single p.2 (M p.1 p.2)).sum = nu := by
    rw [sum_map_normalOrderList]
    ext j
    have h2 : ∑ i, M i j = nu j := by rw [← Matrix.bidegree_snd_apply, hM]
    simp [Finset.sum_apply, Pi.single_apply, h2]
  rw [normalMonomial_eq_prod_map, ← hlam, ← hnu]
  exact comul_list_prod_mem q L (fun p => fundamentalMatrix q p.1 p.2 ^ M p.1 p.2)
    (fun p => Pi.single p.1 (M p.1 p.2)) (fun p => Pi.single p.2 (M p.1 p.2))
    fun p _ => comul_pow_fundamentalMatrix_mem q p.1 p.2 (M p.1 p.2)

/-- Comultiplication preserves homogeneous total degree separately in both tensor factors. -/
theorem comul_mem_homogeneous_tensorSquare {r : ℕ} {a : QuantizedCoordinateAlgebra q ι}
    (ha : a ∈ homogeneousSubmodule q ι r) :
    Coalgebra.comul (R := R) a ∈
      Submodule.map₂
        (TensorProduct.mk R (QuantizedCoordinateAlgebra q ι) (QuantizedCoordinateAlgebra q ι))
        (homogeneousSubmodule q ι r) (homogeneousSubmodule q ι r) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) ha
  rintro _ ⟨M, hM, rfl⟩
  have hbi := comul_mem_iSup_bidegree_tensor q (normalMonomial_mem_bidegreeSubmodule q M)
  have hle : (⨆ mu : ι → ℕ, Submodule.map₂ (TensorProduct.mk R _ _)
      (bidegreeSubmodule q (M.bidegree.1, mu))
      (bidegreeSubmodule q (mu, M.bidegree.2))) ≤
      Submodule.map₂ (TensorProduct.mk R _ _) (homogeneousSubmodule q ι r)
        (homogeneousSubmodule q ι r) := by
    refine iSup_le fun mu => Submodule.map₂_le_map₂ ?_ ?_
    · have h1 : ∑ i, M.bidegree.1 i = r := (Matrix.sum_bidegree_fst M).trans hM
      exact h1 ▸ bidegreeSubmodule_le_homogeneousSubmodule_fst q (M.bidegree.1, mu)
    · have h2 : ∑ j, M.bidegree.2 j = r := (Matrix.sum_bidegree_snd M).trans hM
      exact h2 ▸ bidegreeSubmodule_le_homogeneousSubmodule_snd q (mu, M.bidegree.2)
  exact hle hbi

end Comul

/-- The degree-`r` homogeneous subcoalgebra `O_q(ι, r)` of `O_q(ι)`. -/
noncomputable def homogeneousSubcoalgebra (r : ℕ) :
    Subcoalgebra R (QuantizedCoordinateAlgebra q ι) :=
  Subcoalgebra.ofSubmodule (homogeneousSubmodule q ι r) fun _ hx => by
    rw [TensorProduct.range_mapIncl]
    exact comul_mem_homogeneous_tensorSquare q hx

/-- The underlying submodule of `homogeneousSubcoalgebra q ι r` is
`homogeneousSubmodule q ι r`. -/
@[simp]
theorem homogeneousSubcoalgebra_toSubmodule (r : ℕ) :
    (homogeneousSubcoalgebra q ι r).toSubmodule = homogeneousSubmodule q ι r := (rfl)

/-- Membership in `homogeneousSubcoalgebra q ι r` is membership in
`homogeneousSubmodule q ι r`. -/
@[simp]
theorem mem_homogeneousSubcoalgebra (r : ℕ) (a : QuantizedCoordinateAlgebra q ι) :
    a ∈ homogeneousSubcoalgebra q ι r ↔ a ∈ homogeneousSubmodule q ι r := Iff.rfl

instance (r : ℕ) : Module.Free R (homogeneousSubcoalgebra q ι r).toSubmodule :=
  inferInstanceAs (Module.Free R (homogeneousSubmodule q ι r))

instance (r : ℕ) : Module.Finite R (homogeneousSubcoalgebra q ι r).toSubmodule :=
  inferInstanceAs (Module.Finite R (homogeneousSubmodule q ι r))

/-- The coalgebra structure on the degree-`r` homogeneous subcoalgebra `O_q(ι, r)`. -/
noncomputable instance homogeneousSubcoalgebraCoalgebra (r : ℕ) :
    Coalgebra R (homogeneousSubcoalgebra q ι r).toSubmodule :=
  (homogeneousSubcoalgebra q ι r).coalgebra

/-- The rank of the degree-`r` homogeneous subcoalgebra `O_q(ι, r)`. -/
@[simp]
theorem finrank_homogeneousSubcoalgebra [StrongRankCondition R] (r : ℕ) :
    Module.finrank R (homogeneousSubcoalgebra q ι r).toSubmodule =
      (Fintype.card ι * Fintype.card ι).multichoose r := by
  rw [(LinearEquiv.ofEq _ _ (homogeneousSubcoalgebra_toSubmodule q ι r)).finrank_eq,
    finrank_homogeneousSubmodule]

end Homogeneous

end TauCeti.QuantizedCoordinateAlgebra

end
