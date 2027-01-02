/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.Matrix.EntrywiseOpNorm
public import TauCeti.Analysis.Matrix.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Fin.PrefixCount
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Perturbation bounds and rank cutoffs for sorted matrix eigenvalues

For a Hermitian matrix over `RCLike`, an entrywise perturbation of size `ε` changes each
sorted eigenvalue by at most `card ι * ε`. An entrywise bound on the matrix itself gives the
same a-priori bound on the absolute values of its eigenvalues. These estimates connect
coordinatewise error bounds to spectral error bounds for random matrices.

The first and last sorted eigenvalues bound the quadratic form after scaling by the
squared norm. Equality at a uniform upper or lower bound characterizes the corresponding
eigenspace.
For a positive-semidefinite matrix over a real-or-complex field, of size `n ≥ 2`, with a nonzero
kernel vector `v`, the second smallest sorted eigenvalue `λ_{n-2}` is the least Rayleigh quotient
over the nonzero vectors orthogonal to `v`:
`Matrix.PosSemidef.eigenvalues₀_mul_dotProduct_self_le_of_mulVec_eq_zero` gives the lower bound,
and `Matrix.IsHermitian.exists_dotProduct_mulVec_le_eigenvalues₀_mul` a vector attaining it.
The eigenvalues of the linear map `Matrix.toLin' A` of a Hermitian matrix are its sorted
eigenvalues cast into the scalar field (`Matrix.IsHermitian.hasEigenvalue_toLin'_iff`).
For any square matrix, a real number is an eigenvalue of its operator on an `ℓᵖ` space exactly when
it lies in the real spectrum of the matrix (`Matrix.hasEigenvalue_toLpLin_iff`).

A perturbation smaller than the distance of a sorted eigenvalue from a real threshold
preserves its membership in `[c, ∞)`. Thus perturbations smaller than a spectral gap
preserve the number of eigenvalues above the threshold, counted with multiplicity.
This is the rank stability used when selecting a spectral subspace by a fixed threshold.
The norm in these threshold results is the Euclidean operator norm, selected by
`Matrix.Norms.L2Operator`. An interval that contains a sorted eigenvalue but not its neighbours in
the list contains at most one eigenvalue (`Matrix.IsHermitian.card_eigenvalues_mem_le_one`).

The decreasing eigenvalue list is determined by the characteristic polynomial
(`Matrix.IsHermitian.eigenvalues₀_eq_eigenvalues₀_iff`), so it is unchanged by unitary
conjugation (`Matrix.IsHermitian.eigenvalues₀_mul_mul_star`). Conversely, by the spectral theorem,
Hermitian matrices with the same decreasing eigenvalue list are unitarily conjugate
(`Matrix.IsHermitian.exists_unitary_conj_of_eigenvalues₀_eq`). An antitone `μ` with
`A.charpoly = ∏ k, (X - μ k)` is the decreasing eigenvalue list of `A`
(`Matrix.IsHermitian.eigenvalues₀_eq_of_charpoly_eq`); in particular a decreasing list is the
eigenvalue list of its real diagonal matrix (`Matrix.IsHermitian.eigenvalues₀_diagonal`), and a
real symmetric matrix has the same eigenvalue list over `ℝ` as over `𝕜`
(`Matrix.IsHermitian.eigenvalues₀_map_algebraMap`). For
`2 × 2` matrices, `Matrix.IsHermitian.eigenvalues₀_eq_of_charpoly_eq_two` reads off the sorted
eigenvalues `(a, b)` from the factorisation `(X - a)(X - b)`, and
`Matrix.IsHermitian.eigenvalues₀_diagonal_two` and
`Matrix.IsHermitian.eigenvalues₀_diagonal_two_swap` evaluate them on `diag(a, b)` and `diag(b, a)`.
The sorted eigenvalues sum to the real part of the trace
(`Matrix.IsHermitian.sum_eigenvalues₀_eq_re_trace`), their `m`-th powers sum to the real part of
`tr(Aᵐ)` (`Matrix.IsHermitian.sum_eigenvalues₀_pow_eq_re_trace_pow`), their product is the
determinant (`Matrix.IsHermitian.det_eq_prod_eigenvalues₀`), for a real symmetric matrix
the number of them at least `a` is the number of roots of the characteristic polynomial at least
`a` (`Matrix.IsHermitian.countP_roots_charpoly_eq_card`), and shifting `A` by `t • 1` shifts
each of them by `t` (`Matrix.IsHermitian.eigenvalues₀_add_smul_one`). In general the eigenvalue
list of a real diagonal matrix is its diagonal sorted decreasingly
(`Matrix.IsHermitian.eigenvalues₀_diagonal_eq_comp_sortDesc`). An orthonormal eigenbasis can be
ordered as the sorted eigenvalues
(`Matrix.IsHermitian.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul`).
These sorted eigenvalues are by definition those of the Euclidean operator of the matrix
(`Matrix.IsHermitian.eigenvalues₀_eq_eigenvalues`), and those of a difference `A - B` are those of
the difference of the operators (`Matrix.IsHermitian.eigenvalues₀_sub_eq_eigenvalues`).
On the real vector space `selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)` of Hermitian matrices, the
sorted eigenvalues of a real combination `a • A + b • B` are those of the same combination of the
Euclidean operators (`Matrix.eigenvalues₀_smul_add_smul`), so operator statements on
`LinearMap.IsSymmetric.eigenvalues` transfer to matrices.

All statements use Mathlib's decreasing enumeration `Matrix.IsHermitian.eigenvalues₀`,
including multiplicities. For positive-semidefinite matrices its nonzero entries form an
initial segment of length equal to the rank. Thus a rank bound is equivalent to vanishing
of the corresponding sorted tail, and padding a positive-semidefinite `A` to `[[0, 0], [0, A]]`
appends zeros to the list (`Matrix.PosSemidef.eigenvalues₀_fromBlocks_zero₁₁_zero₁₂_zero₂₁`).
A Hermitian matrix is positive (semi)definite exactly when its
sorted eigenvalues are positive (nonnegative), and the shift `c • 1 - A` is positive definite
(semidefinite) exactly when every eigenvalue of `A` is below (at most) `c`
(`Matrix.IsHermitian.posDef_smul_one_sub_iff`, `Matrix.IsHermitian.posSemidef_smul_one_sub_iff`),
since its sorted eigenvalues are `c - λ` in reverse order
(`Matrix.IsHermitian.eigenvalues₀_neg_add_smul_one`). Likewise `A - c • 1` is positive
semidefinite exactly when every eigenvalue of `A` is at least `c`
(`Matrix.IsHermitian.posSemidef_sub_smul_one_iff`).
Arbitrary finite index types, including empty ones, are allowed.

The perturbation estimate combines the operator Weyl inequality in
`TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic` with the entrywise operator bound in
`TauCeti.Analysis.Matrix.EntrywiseOpNorm`. The rank count reindexes Mathlib's
`Matrix.IsHermitian.rank_eq_card_non_zero_eigs` to the sorted enumeration, using
`Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq` from `TauCeti.Analysis.Matrix.Spectrum`.

Weyl's additive inequalities `λₖ(A + B) ≤ λᵢ(A) + λⱼ(B)` for `i + j ≤ k`, and their lower
counterpart, are the matrix forms of the operator inequalities in
`TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic`. If `A - B` has at most `r` positive
eigenvalues, for instance if its rank is at most `r`, they give the interlacing
`λ_{i+r}(A) ≤ λᵢ(B)`. Consequently the numbers of eigenvalues of `A` and `B` in
`(-∞, t]`, counted with multiplicity, differ by at most `rank (A - B)` for every `t`. Divided by
the size, this is the uniform bound on the difference of the distribution functions of the
empirical spectral measures that drives truncation arguments for random matrices. Along a filter, if
the eigenvalues of `B` eventually lie below every `y > b`, if eventually at most `r` eigenvalues of
`A - B` and at most `d` eigenvalues of `B - A` are positive, and if for every `y < b` eventually
more than `r + d` eigenvalues of `B` lie above `y`, then `λ_r(A) → b`
(`Matrix.tendsto_eigenvalues₀_of_card_pos_eigenvalues₀_sub_le`).

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 4.3.1 (Weyl's perturbation inequality).
* R. Bhatia, *Matrix Analysis*, Springer (1997), Theorem III.2.1 (Weyl's inequalities).
* Z. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer (2010), Theorem A.43 (the rank inequality for spectral distribution functions).
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018),
  Chapter 4 (matrix norm bounds and spectral estimates).
-/

public section

namespace Matrix

open scoped ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {A B : Matrix ι ι 𝕜}

/-! ### The sorted enumeration -/

/-- Sorted eigenvalues are congruent along a matrix equality: the enumeration depends only on the
matrix, not on the Hermitian proof. -/
theorem IsHermitian.eigenvalues₀_congr (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h
  rfl

/-- The sorted eigenvalues of a Hermitian matrix are the sorted eigenvalues of its Euclidean
operator. This is how Mathlib defines `Matrix.IsHermitian.eigenvalues₀`; rewriting with this lemma
transfers the operator statements on `LinearMap.IsSymmetric.eigenvalues` to matrices without
unfolding that definition. -/
theorem IsHermitian.eigenvalues₀_eq_eigenvalues (hA : A.IsHermitian) :
    hA.eigenvalues₀ =
      (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace :=
  rfl

/-- The sorted eigenvalues of a difference `A - B` of Hermitian matrices are those of the
difference of their Euclidean operators. This transfers the operator statements on the eigenvalues
of `S - T` to matrices. -/
theorem IsHermitian.eigenvalues₀_sub_eq_eigenvalues (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.sub hB).eigenvalues₀ = ((isSymmetric_toEuclideanLin_iff.mpr hA).sub
      (isSymmetric_toEuclideanLin_iff.mpr hB)).eigenvalues finrank_euclideanSpace := by
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues]
  exact LinearMap.IsSymmetric.eigenvalues_congr (map_sub _ _ _) _ _ _

/-- All sorted eigenvalues of a Hermitian matrix vanish exactly when the matrix is zero. -/
@[simp]
theorem IsHermitian.eigenvalues₀_eq_zero_iff (hA : A.IsHermitian) :
    hA.eigenvalues₀ = 0 ↔ A = 0 := by
  rw [← hA.eigenvalues_eq_zero_iff]
  constructor
  · intro h
    ext i
    rw [← hA.eigenvalues₀_equivOfCardEq_symm, h]
    rfl
  · intro h
    ext i
    rw [← hA.eigenvalues_apply_equivOfCardEq, h]
    rfl

/-! ### Rayleigh bounds -/

open scoped InnerProductSpace in
/-- The real part of the Hermitian quadratic form lies between the smallest and largest sorted
eigenvalues multiplied by the squared Euclidean norm. -/
theorem IsHermitian.re_star_dotProduct_mulVec_mem_Icc (hA : A.IsHermitian) [Nonempty ι]
    (x : ι → 𝕜) :
    RCLike.re (star x ⬝ᵥ A *ᵥ x) ∈
      Set.Icc (hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        RCLike.re (star x ⬝ᵥ x)) (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
        RCLike.re (star x ⬝ᵥ x)) := by
  let y : EuclideanSpace 𝕜 ι := WithLp.toLp 2 x
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hy : y ∈ (hT.eigenvectorBasis finrank_euclideanSpace).spanIndices Set.univ :=
    (OrthonormalBasis.mem_spanIndices_iff _).mpr (by simp)
  have hform := A.re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec y
  have hnorm : ‖y‖ ^ 2 = RCLike.re (star x ⬝ᵥ x) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), EuclideanSpace.inner_eq_star_dotProduct]
    simp [y, dotProduct_comm]
  -- The sorted matrix eigenvalues are those of its symmetric Euclidean operator.
  have hantitone := hA.eigenvalues₀_antitone
  rw [hA.eigenvalues₀_eq_eigenvalues] at hantitone ⊢
  rw [← hform, ← hnorm]
  exact ⟨hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
      (fun i _ ↦ hantitone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))) hy,
    hT.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
      (fun i _ ↦ hantitone (Fin.mk_le_mk.mpr (Nat.zero_le i))) hy⟩

omit [DecidableEq ι] in
/-- Equality at a uniform upper bound on the Hermitian quadratic form holds exactly for vectors
in the corresponding eigenspace. -/
theorem IsHermitian.re_star_dotProduct_mulVec_eq_mul_iff_of_forall_le (hA : A.IsHermitian)
    {c : ℝ} (h : ∀ y, RCLike.re (star y ⬝ᵥ A *ᵥ y) ≤ c * RCLike.re (star y ⬝ᵥ y))
    (x : ι → 𝕜) :
    RCLike.re (star x ⬝ᵥ A *ᵥ x) = c * RCLike.re (star x ⬝ᵥ x) ↔ A *ᵥ x = c • x := by
  classical
  let D : Matrix ι ι 𝕜 := (c : 𝕜) • 1 - A
  have hc : IsSelfAdjoint (c : 𝕜) := RCLike.conj_ofReal c
  have hD : D.IsHermitian := (isHermitian_one.smul hc).sub hA
  have hre (y : ι → 𝕜) : RCLike.re (star y ⬝ᵥ D *ᵥ y) =
      c * RCLike.re (star y ⬝ᵥ y) - RCLike.re (star y ⬝ᵥ A *ᵥ y) := by
    simp [D, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, RCLike.smul_re]
  have hPSD : D.PosSemidef := .of_dotProduct_mulVec_nonneg hD fun y ↦
    RCLike.nonneg_iff.mpr ⟨by rw [hre, sub_nonneg]; exact h y, hD.im_star_dotProduct_mulVec_self y⟩
  calc
    RCLike.re (star x ⬝ᵥ A *ᵥ x) = c * RCLike.re (star x ⬝ᵥ x)
        ↔ RCLike.re (star x ⬝ᵥ D *ᵥ x) = 0 := by rw [hre, sub_eq_zero, eq_comm]
    _ ↔ star x ⬝ᵥ D *ᵥ x = 0 := by
      rw [RCLike.ext_iff (K := 𝕜), hD.im_star_dotProduct_mulVec_self]
      simp
    _ ↔ D *ᵥ x = 0 := hPSD.dotProduct_mulVec_zero_iff
    _ ↔ A *ᵥ x = c • x := by
      simp only [D, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero,
        RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact eq_comm

omit [DecidableEq ι] in
/-- Equality at a uniform lower bound on the Hermitian quadratic form holds exactly for vectors
in the corresponding eigenspace. -/
theorem IsHermitian.re_star_dotProduct_mulVec_eq_mul_iff_of_forall_ge (hA : A.IsHermitian)
    {c : ℝ} (h : ∀ y, c * RCLike.re (star y ⬝ᵥ y) ≤ RCLike.re (star y ⬝ᵥ A *ᵥ y))
    (x : ι → 𝕜) :
    RCLike.re (star x ⬝ᵥ A *ᵥ x) = c * RCLike.re (star x ⬝ᵥ x) ↔ A *ᵥ x = c • x := by
  have hneg (y : ι → 𝕜) :
      RCLike.re (star y ⬝ᵥ (-A) *ᵥ y) ≤ -c * RCLike.re (star y ⬝ᵥ y) := by
    simpa [neg_mulVec, dotProduct_neg] using neg_le_neg (h y)
  simpa [neg_mulVec, dotProduct_neg, neg_smul] using
    hA.neg.re_star_dotProduct_mulVec_eq_mul_iff_of_forall_le hneg x

/-- The sorted eigenvalues of a real combination `a • A + b • B` of Hermitian matrices are those
of the same combination of their Euclidean operators. This transfers the operator statements on
`LinearMap.IsSymmetric.eigenvalues` to the real vector space of Hermitian matrices. -/
theorem eigenvalues₀_smul_add_smul (A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) (a b : ℝ) :
    (a • A + b • B).property.isHermitian.eigenvalues₀ =
      (((isSymmetric_toEuclideanLin_iff.mpr A.property.isHermitian).smul
        (RCLike.conj_ofReal a)).add
        ((isSymmetric_toEuclideanLin_iff.mpr B.property.isHermitian).smul
          (RCLike.conj_ofReal b))).eigenvalues finrank_euclideanSpace := by
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues]
  refine LinearMap.IsSymmetric.eigenvalues_congr ?_ _ _ _
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    RCLike.real_smul_eq_coe_smul (K := 𝕜) a, RCLike.real_smul_eq_coe_smul (K := 𝕜) b, map_add,
    map_smul, map_smul]

/-- **The characteristic polynomial determines the sorted eigenvalues**: two Hermitian matrices
have the same decreasing eigenvalue list exactly when they have the same characteristic
polynomial. -/
theorem IsHermitian.eigenvalues₀_eq_eigenvalues₀_iff (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ ↔ A.charpoly = B.charpoly := by
  refine ⟨fun h ↦ (hA.eigenvalues_eq_eigenvalues_iff hB).1 ?_, fun h ↦ ?_⟩
  · funext i
    simp only [IsHermitian.eigenvalues, h]
  · simp_rw [← List.ofFn_inj, ← sort_roots_charpoly_eq_eigenvalues₀, h]

open Polynomial in
/-- **The characteristic polynomial determines the sorted eigenvalues.** If the characteristic
polynomial of a Hermitian matrix `A` is `∏ k, (X - μ k)` for an antitone real vector `μ`, then
`μ` is the sorted eigenvalue vector of `A`. -/
theorem IsHermitian.eigenvalues₀_eq_of_charpoly_eq (hA : A.IsHermitian)
    {μ : Fin (Fintype.card ι) → ℝ} (hμ : Antitone μ) (h : A.charpoly = ∏ k, (X - C (μ k : 𝕜))) :
    hA.eigenvalues₀ = μ := by
  rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀, h,
    roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero])]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map, Multiset.map_coe,
    List.map_ofFn, Function.comp_def, RCLike.ofReal_re, Multiset.coe_sort]
  -- Sorting the decreasing list `List.ofFn μ` returns it unchanged.
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hμ.sortedGE_ofFn

/-- **Unitary conjugation preserves the sorted eigenvalues** of a Hermitian matrix. -/
theorem IsHermitian.eigenvalues₀_mul_mul_star (hA : A.IsHermitian) {U : Matrix ι ι 𝕜}
    (hU : U ∈ unitaryGroup ι 𝕜) (hUA : (U * A * star U).IsHermitian) :
    hUA.eigenvalues₀ = hA.eigenvalues₀ :=
  (hUA.eigenvalues₀_eq_eigenvalues₀_iff hA).2 <| by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.one_mul]

/-- **Hermitian matrices with the same sorted eigenvalues are unitarily conjugate**, by the
spectral theorem. This is the converse of `Matrix.IsHermitian.eigenvalues₀_mul_mul_star`. -/
theorem IsHermitian.exists_unitary_conj_of_eigenvalues₀_eq (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : hA.eigenvalues₀ = hB.eigenvalues₀) :
    ∃ U ∈ unitaryGroup ι 𝕜, B = U * A * star U := by
  -- Equal sorted eigenvalues give equal matrix-indexed eigenvalues.
  have he := (hA.eigenvalues_eq_eigenvalues_iff hB).2 ((hA.eigenvalues₀_eq_eigenvalues₀_iff hB).1 h)
  -- Both are conjugate to the same real diagonal matrix by the spectral theorem.
  have hBA := hB.spectral_theorem
  rw [← he, ← hA.conjStarAlgAut_star_eigenvectorUnitary, ← Unitary.conjStarAlgAut_mul_apply,
    Unitary.conjStarAlgAut_apply] at hBA
  exact ⟨_, (hB.eigenvectorUnitary * star hA.eigenvectorUnitary).property, hBA⟩

/-- **A decreasing list is the sorted eigenvalue list of its diagonal matrix**, transported to the
index type `ι` along the equivalence used by `Matrix.IsHermitian.eigenvalues`. -/
theorem IsHermitian.eigenvalues₀_diagonal {s : Fin (Fintype.card ι) → ℝ} (hs : Antitone s)
    (h : (diagonal fun k ↦
      (s ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k) : 𝕜)).IsHermitian) :
    h.eigenvalues₀ = s :=
  h.eigenvalues₀_eq_of_charpoly_eq hs <| by
    rw [charpoly_diagonal]
    exact Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      fun k ↦ Polynomial.X - Polynomial.C (s k : 𝕜)

open Polynomial in
/-- A `2 × 2` Hermitian matrix with characteristic polynomial `(X - a)(X - b)`, `b ≤ a`, has
sorted eigenvalues `(a, b)`. -/
theorem IsHermitian.eigenvalues₀_eq_of_charpoly_eq_two {A : Matrix (Fin 2) (Fin 2) 𝕜}
    (h : A.IsHermitian) {a b : ℝ} (hab : b ≤ a)
    (hA : A.charpoly = (X - C (a : 𝕜)) * (X - C (b : 𝕜))) : h.eigenvalues₀ = ![a, b] := by
  refine h.eigenvalues₀_eq_of_charpoly_eq (antitone_vecEmpty.vecCons hab) ?_
  rw [hA]
  -- `Fintype.card (Fin 2)` reduces to `2`, exposing the product to `Fin.prod_univ_two`.
  change _ = ∏ k : Fin 2, _
  simp [Fin.prod_univ_two]

/-- The sorted eigenvalues of `diag(a, b)` with `b ≤ a` are `(a, b)`. -/
theorem IsHermitian.eigenvalues₀_diagonal_two {a b : ℝ} (hab : b ≤ a)
    (h : (diagonal ![(a : 𝕜), b]).IsHermitian) : h.eigenvalues₀ = ![a, b] :=
  h.eigenvalues₀_eq_of_charpoly_eq_two hab (by simp [charpoly_diagonal, Fin.prod_univ_two])

/-- The sorted eigenvalues of `diag(b, a)` with `b ≤ a` are `(a, b)`: sorting reorders the
diagonal. -/
theorem IsHermitian.eigenvalues₀_diagonal_two_swap {a b : ℝ} (hab : b ≤ a)
    (h : (diagonal ![(b : 𝕜), a]).IsHermitian) : h.eigenvalues₀ = ![a, b] :=
  h.eigenvalues₀_eq_of_charpoly_eq_two hab
    (by simp [charpoly_diagonal, Fin.prod_univ_two, mul_comm])

/-- **The trace is the spectral function of the sum**: the sorted eigenvalues of a Hermitian
matrix sum to the real part of its trace. -/
theorem IsHermitian.sum_eigenvalues₀_eq_re_trace (hA : A.IsHermitian) :
    ∑ k, hA.eigenvalues₀ k = RCLike.re A.trace := by
  rw [hA.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]
  exact (hA.sum_comp_eigenvalues fun x ↦ x).symm

/-- **The trace of a power is the spectral function of the power sum**: the `m`-th powers of the
sorted eigenvalues of a Hermitian matrix sum to the real part of `tr(Aᵐ)`. -/
theorem IsHermitian.sum_eigenvalues₀_pow_eq_re_trace_pow (hA : A.IsHermitian) (m : ℕ) :
    ∑ k, hA.eigenvalues₀ k ^ m = RCLike.re (A ^ m).trace := by
  rw [hA.trace_pow_eq_sum_eigenvalues_pow, map_sum]
  simp_rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact (hA.sum_comp_eigenvalues (· ^ m)).symm

/-- **The determinant is the spectral function of the product**: the determinant of a Hermitian
matrix is the product of its sorted eigenvalues. -/
theorem IsHermitian.det_eq_prod_eigenvalues₀ (hA : A.IsHermitian) :
    A.det = ∏ k, (hA.eigenvalues₀ k : 𝕜) := by
  rw [hA.det_eq_prod_eigenvalues]
  exact hA.prod_comp_eigenvalues fun x ↦ (x : 𝕜)

open Polynomial in
/-- The characteristic polynomial of a Hermitian matrix is `∏ k, (X - λ k)` over its sorted
eigenvalues `λ`. -/
theorem IsHermitian.charpoly_eq_prod_eigenvalues₀ (hA : A.IsHermitian) :
    A.charpoly = ∏ k, (X - C (hA.eigenvalues₀ k : 𝕜)) := by
  rw [hA.charpoly_eq]
  exact hA.prod_comp_eigenvalues fun x ↦ X - C (x : 𝕜)

open Polynomial in
/-- For `0 ≤ c`, the decreasingly ordered eigenvalues of `c • A` are `c` times those of `A`. -/
theorem IsHermitian.eigenvalues₀_smul (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hcA : (c • A).IsHermitian) : hcA.eigenvalues₀ = c • hA.eigenvalues₀ := by
  refine hcA.eigenvalues₀_eq_of_charpoly_eq
    (fun i j hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc) ?_
  have h := charpoly_smul_eq_prod_X_sub_C hA.charpoly_eq (c : 𝕜)
  rw [hA.prod_comp_eigenvalues (fun x ↦ X - C ((c : 𝕜) * (x : 𝕜)))] at h
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A]
  simpa only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul] using h

/-- For a real symmetric matrix, the number of roots of the characteristic polynomial at least
`a`, counted with multiplicity, is the number of sorted eigenvalues at least `a`. -/
theorem IsHermitian.countP_roots_charpoly_eq_card {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (a : ℝ) :
    S.charpoly.roots.countP (a ≤ ·) = (Finset.univ.filter (a ≤ hS.eigenvalues₀ ·)).card := by
  rw [hS.roots_charpoly_eq_eigenvalues₀, Multiset.countP_map, Finset.card_def, Finset.filter_val]
  simp

open Polynomial in
/-- A Hermitian matrix `A` over `𝕜` has the same sorted eigenvalues as its image under a real
star-algebra homomorphism `f : 𝕜 →⋆ₐ[ℝ] 𝕜'`: the characteristic polynomial of `A.map f` is that of
`A` mapped by `f`, and `f` fixes the real numbers. -/
theorem IsHermitian.eigenvalues₀_map_starAlgHom {𝕜' : Type*} [RCLike 𝕜'] (hA : A.IsHermitian)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') (hA' : (A.map f).IsHermitian) : hA'.eigenvalues₀ = hA.eigenvalues₀ := by
  refine hA'.eigenvalues₀_eq_of_charpoly_eq hA.eigenvalues₀_antitone ?_
  have hf (r : ℝ) : (f : 𝕜 →+* 𝕜') (r : 𝕜) = r := f.toAlgHom.commutes r
  refine (A.charpoly_map (f : 𝕜 →+* 𝕜')).trans ?_
  rw [hA.charpoly_eq_prod_eigenvalues₀, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, hf]

/-- A Hermitian matrix `A` over `𝕜` has the same eigenvalues as its image under a real star-algebra
homomorphism `f : 𝕜 →⋆ₐ[ℝ] 𝕜'`. -/
theorem IsHermitian.eigenvalues_map_starAlgHom {𝕜' : Type*} [RCLike 𝕜'] (hA : A.IsHermitian)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') (hA' : (A.map f).IsHermitian) : hA'.eigenvalues = hA.eigenvalues := by
  funext i
  rw [← hA'.eigenvalues₀_equivOfCardEq_symm, hA.eigenvalues₀_map_starAlgHom f hA',
    hA.eigenvalues₀_equivOfCardEq_symm]

/-- A real symmetric matrix `S` has the same sorted eigenvalues as its image over `𝕜`. -/
theorem IsHermitian.eigenvalues₀_map_algebraMap {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hS' : (S.map (algebraMap ℝ 𝕜)).IsHermitian) : hS'.eigenvalues₀ = hS.eigenvalues₀ :=
  hS.eigenvalues₀_map_starAlgHom (RCLike.ofRealStarAlgHom 𝕜) hS'

/-- Every Hermitian matrix on `Fin N` is unitarily conjugate to the diagonal matrix of its
sorted eigenvalues `hA.eigenvalues₀`. -/
theorem IsHermitian.exists_unitary_conj_diagonal_eigenvalues₀ {N : ℕ}
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    ∃ U ∈ unitaryGroup (Fin N) 𝕜,
      A = U * diagonal (fun i ↦ (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) : 𝕜)) *
        star U := by
  let D := diagonal fun i : Fin N ↦ (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) : 𝕜)
  have hD : D.IsHermitian := by simp [D, Matrix.IsHermitian]
  have hc : D.charpoly = A.charpoly := by
    rw [Matrix.charpoly_diagonal, hA.charpoly_eq_prod_eigenvalues₀]
    exact (finCongr (Fintype.card_fin N).symm).prod_comp
      (fun i ↦ Polynomial.X - Polynomial.C (hA.eigenvalues₀ i : 𝕜))
  exact hD.exists_unitary_conj_of_eigenvalues₀_eq hA
    ((hD.eigenvalues₀_eq_eigenvalues₀_iff hA).2 hc)

/-- The sorted eigenvalues of `-A` are the negatives of those of `A` in reverse order. -/
theorem IsHermitian.eigenvalues₀_neg (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.neg.eigenvalues₀ i = -hA.eigenvalues₀ i.rev := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  simp only [IsHermitian.eigenvalues₀]
  rw [LinearMap.IsSymmetric.eigenvalues_congr (map_neg toEuclideanLin _) _ hT.neg]
  exact hT.eigenvalues_neg finrank_euclideanSpace i

open Polynomial in
/-- **Scalar shifts.** The sorted eigenvalues of `A + t • 1` are those of `A` shifted by `t`. -/
theorem IsHermitian.eigenvalues₀_add_smul_one (hA : A.IsHermitian) (t : ℝ)
    (hAt : (A + t • (1 : Matrix ι ι 𝕜)).IsHermitian) :
    hAt.eigenvalues₀ = hA.eigenvalues₀ + fun _ ↦ t := by
  refine hAt.eigenvalues₀_eq_of_charpoly_eq
    (hA.eigenvalues₀_antitone.add_const t) ?_
  have hshift : A + t • (1 : Matrix ι ι 𝕜) = A - scalar ι (-(t : 𝕜)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, scalar_apply, RCLike.real_smul_eq_coe_mul]
  rw [hshift, charpoly_sub_scalar, hA.charpoly_eq_prod_eigenvalues₀, prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [sub_comp, X_comp, C_comp, Pi.add_apply, RCLike.ofReal_add, C_add, map_neg]
  ring

/-- **The sorted eigenvalue list of a real diagonal matrix** is its list of diagonal entries,
sorted decreasingly by `Tuple.sortDesc`. The entries are transported to the index type `ι` along
the equivalence used by `Matrix.IsHermitian.eigenvalues`. -/
theorem IsHermitian.eigenvalues₀_diagonal_eq_comp_sortDesc (s : Fin (Fintype.card ι) → ℝ)
    (h : (diagonal fun k ↦
      (s ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k) : 𝕜)).IsHermitian) :
    h.eigenvalues₀ = s ∘ Tuple.sortDesc s := by
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card ι)) (β := ι) (Fintype.card_fin _)
  have h' : (diagonal fun k ↦ ((s ∘ Tuple.sortDesc s) (e.symm k) : 𝕜)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ RCLike.conj_ofReal _)
  rw [(h.eigenvalues₀_eq_eigenvalues₀_iff h').2 ?_,
    eigenvalues₀_diagonal (Tuple.antitone_sortDesc s) h']
  -- Both characteristic polynomials are `∏ⱼ (X - sⱼ)`, reindexed along a bijection.
  rw [charpoly_diagonal, charpoly_diagonal]
  exact (Equiv.prod_comp e.symm fun j ↦ Polynomial.X - Polynomial.C (s j : 𝕜)).trans
    (Equiv.prod_comp (e.symm.trans (Tuple.sortDesc s)) fun j ↦
      Polynomial.X - Polynomial.C (s j : 𝕜)).symm

/-- Entrywise perturbations of size `ε` change every sorted eigenvalue of a Hermitian matrix
by at most `card ι * ε`. -/
theorem IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ}
    (hentry : ∀ i j, ‖A i j - B i j‖ ≤ ε) (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ (Fintype.card ι : ℝ) * ε := by
  -- Unfold only the sorted enumeration to use its defining operator-level API.
  simp only [Matrix.IsHermitian.eigenvalues₀]
  apply LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace (fun x ↦ ?_) k
  simpa only [map_sub] using
    norm_toEuclideanLin_le_of_entry_le_square (A := A - B) hentry x

/-- An entrywise bound on a Hermitian matrix bounds the absolute value of each sorted
eigenvalue by the matrix size times that bound. -/
theorem IsHermitian.abs_eigenvalues₀_le_of_entry_le (hA : A.IsHermitian) {β : ℝ}
    (hentry : ∀ i j, ‖A i j‖ ≤ β) (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k| ≤ (Fintype.card ι : ℝ) * β := by
  have hZ : (0 : Matrix ι ι 𝕜).IsHermitian := isHermitian_zero
  have hzero : hZ.eigenvalues₀ k = 0 := congrFun (hZ.eigenvalues₀_eq_zero_iff.mpr rfl) k
  simpa only [hzero, sub_zero] using hA.abs_eigenvalues₀_sub_le_of_entry_le hZ
    (by simpa only [Matrix.zero_apply, sub_zero] using hentry) k

section

open scoped Matrix.Norms.L2Operator

/-- **Weyl's perturbation bound** for ordered eigenvalues of Hermitian matrices: corresponding
eigenvalues differ by at most the Euclidean operator norm of the matrix difference. -/
theorem IsHermitian.abs_eigenvalues₀_sub_le_norm
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ ‖A - B‖ := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  simpa only [coe_toEuclideanCLM_eq_toEuclideanLin, ← map_sub,
    l2_opNorm_toEuclideanCLM] using
    LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm
      (T := toEuclideanCLM (𝕜 := 𝕜) A) (S := toEuclideanCLM (𝕜 := 𝕜) B)
      (by simpa only [coe_toEuclideanCLM_eq_toEuclideanLin] using
        isSymmetric_toEuclideanLin_iff.mpr hA)
      (by simpa only [coe_toEuclideanCLM_eq_toEuclideanLin] using
        isSymmetric_toEuclideanLin_iff.mpr hB)
      finrank_euclideanSpace i

/-- A Hermitian perturbation smaller than the distance of a sorted eigenvalue from `c`
preserves whether that eigenvalue belongs to `[c, ∞)`. The norm is the Euclidean operator
norm. -/
theorem IsHermitian.le_eigenvalues₀_iff_of_norm_sub_lt
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c : ℝ} (i : Fin (Fintype.card ι))
    (hgap : ‖A - B‖ < |hA.eigenvalues₀ i - c|) :
    c ≤ hB.eigenvalues₀ i ↔ c ≤ hA.eigenvalues₀ i := by
  have hweyl := hA.abs_eigenvalues₀_sub_le_norm hB i
  obtain ⟨hlower, hupper⟩ := abs_le.mp hweyl
  by_cases hside : c ≤ hA.eigenvalues₀ i
  · rw [abs_of_nonneg (sub_nonneg.mpr hside)] at hgap
    exact iff_of_true (by linarith) hside
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hside))] at hgap
    exact iff_of_false (by linarith) hside

/-- Hermitian perturbations of Euclidean operator norm less than a spectral gap around
`c` preserve the number of eigenvalues in `[c, ∞)`, with multiplicity. The gap bound may
be attained, and the matrix index type may be empty. -/
theorem IsHermitian.card_eigenvalues₀_ge_eq_of_norm_sub_lt
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c δ : ℝ} (hgap : ∀ i, δ ≤ |hA.eigenvalues₀ i - c|) (hpert : ‖A - B‖ < δ) :
    Nat.card {i : Fin (Fintype.card ι) // c ≤ hB.eigenvalues₀ i} =
      Nat.card {i : Fin (Fintype.card ι) // c ≤ hA.eigenvalues₀ i} := by
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i ↦
    hA.le_eigenvalues₀_iff_of_norm_sub_lt hB i (hpert.trans_le (hgap i)))

end

/-- Mathlib's `Matrix.IsHermitian.eigenvectorBasis`, reindexed by `Fin (Fintype.card ι)`, is
ordered as the sorted eigenvalues. -/
theorem IsHermitian.mulVec_eigenvectorBasis_reindex_eq_eigenvalues₀_smul (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι)) :
    A *ᵥ hA.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin _)).symm j =
      (hA.eigenvalues₀ j : 𝕜) •
        ⇑(hA.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) := by
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, hA.mulVec_eigenvectorBasis,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), hA.eigenvalues_apply_equivOfCardEq]

/-- A Hermitian matrix has an orthonormal eigenbasis ordered as its sorted eigenvalues: Mathlib's
`Matrix.IsHermitian.eigenvectorBasis`, reindexed by `Fin (Fintype.card ι)`. -/
theorem IsHermitian.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul (hA : A.IsHermitian) :
    ∃ u : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι),
      ∀ j, A *ᵥ u j = (hA.eigenvalues₀ j : 𝕜) • ⇑(u j) :=
  ⟨_, hA.mulVec_eigenvectorBasis_reindex_eq_eigenvalues₀_smul⟩

/-- The rank of a Hermitian matrix counts its nonzero sorted eigenvalues, with multiplicity. -/
theorem IsHermitian.rank_eq_card_non_zero_eigenvalues₀ (hA : A.IsHermitian) :
    A.rank = Fintype.card {i : Fin (Fintype.card ι) // hA.eigenvalues₀ i ≠ 0} := by
  classical
  rw [hA.rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm.subtypeEquiv
      (fun _ ↦ by rw [hA.eigenvalues₀_equivOfCardEq_symm]))

open Finset in
/-- Counting the eigenvalues of a Hermitian matrix with a given property, indexed by `ι`, is
counting the sorted eigenvalues with that property. -/
theorem IsHermitian.card_eigenvalues_eq_card_eigenvalues₀ (hA : A.IsHermitian) (p : ℝ → Prop)
    [DecidablePred p] :
    Fintype.card {i // p (hA.eigenvalues i)} = #{i | p (hA.eigenvalues₀ i)} := by
  rw [Fintype.card_subtype, card_filter, card_filter]
  exact hA.sum_comp_eigenvalues (M := ℕ) fun t ↦ if p t then 1 else 0

open Finset in
/-- If an interval `O` contains the eigenvalue with index `j`, in decreasing order, but not the
eigenvalues with the neighbouring indices, then it contains at most one eigenvalue. -/
theorem IsHermitian.card_eigenvalues_mem_le_one (hA : A.IsHermitian) {O : Set ℝ}
    [DecidablePred (· ∈ O)] (hO : O.OrdConnected) {j : Fin (Fintype.card ι)}
    (hj : hA.eigenvalues₀ j ∈ O)
    (hout : ∀ m : Fin (Fintype.card ι), (m : ℕ) + 1 = j ∨ (m : ℕ) = j + 1 →
      hA.eigenvalues₀ m ∉ O) : #{i | hA.eigenvalues i ∈ O} ≤ 1 := by
  have hmem (m : Fin (Fintype.card ι)) (hm : hA.eigenvalues₀ m ∈ O) : m = j := by
    rcases lt_trichotomy m j with h | h | h
    · refine absurd (hO.out hj hm ⟨hA.eigenvalues₀_antitone ?_, hA.eigenvalues₀_antitone ?_⟩)
        (hout ⟨j - 1, by omega⟩ (.inl ?_)) <;> simp only [Fin.le_def, Fin.lt_def] at h ⊢ <;> omega
    · exact h
    · refine absurd (hO.out hm hj ⟨hA.eigenvalues₀_antitone ?_, hA.eigenvalues₀_antitone ?_⟩)
        (hout ⟨j + 1, by omega⟩ (.inr rfl)) <;> simp only [Fin.le_def, Fin.lt_def] at h ⊢ <;> omega
  rw [← Fintype.card_subtype, hA.card_eigenvalues_eq_card_eigenvalues₀ (· ∈ O)]
  refine Finset.card_le_one.2 fun m hm m' hm' ↦ ?_
  rw [hmem m (by simpa using hm), hmem m' (by simpa using hm')]

open Finset in
/-- For a Hermitian matrix, the multiplicity of the eigenvalue `0` plus the rank is the size of
the matrix. -/
theorem IsHermitian.card_eigenvalues₀_eq_zero_add_rank (hA : A.IsHermitian) :
    #{i | hA.eigenvalues₀ i = 0} + A.rank = Fintype.card ι := by
  rw [hA.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype,
    card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- Every entry of the sorted eigenvalue list of a positive-semidefinite matrix is nonnegative. -/
theorem PosSemidef.eigenvalues₀_nonneg
    (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    0 ≤ hA.isHermitian.eigenvalues₀ i := by
  simpa only [hA.isHermitian.eigenvalues_apply_equivOfCardEq] using
    hA.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i)

/-- A sorted eigenvalue of a positive-semidefinite matrix is positive exactly at the indices
below the rank. -/
theorem PosSemidef.eigenvalues₀_pos_iff (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    0 < hA.isHermitian.eigenvalues₀ i ↔ (i : ℕ) < A.rank := by
  classical
  rw [hA.isHermitian.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype,
    Finset.filter_congr fun j _ ↦ (hA.eigenvalues₀_nonneg j).lt_iff_ne'.symm,
    Tuple.lt_card_gt_iff_apply_gt_of_antitone hA.isHermitian.eigenvalues₀_antitone]

/-- A sorted eigenvalue of a positive-semidefinite matrix vanishes exactly from the rank
onward. -/
theorem PosSemidef.eigenvalues₀_eq_zero_iff (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    hA.isHermitian.eigenvalues₀ i = 0 ↔ A.rank ≤ i := by
  rw [← not_lt, ← hA.eigenvalues₀_pos_iff, (hA.eigenvalues₀_nonneg i).lt_iff_ne', not_not]

/-- A sorted eigenvalue of a positive-semidefinite matrix vanishes from the rank onward. -/
theorem PosSemidef.eigenvalues₀_eq_zero_of_rank_le
    (hA : A.PosSemidef) {d : ℕ} (hrank : A.rank ≤ d)
    (i : Fin (Fintype.card ι)) (hi : d ≤ (i : ℕ)) : hA.isHermitian.eigenvalues₀ i = 0 :=
  (hA.eigenvalues₀_eq_zero_iff i).mpr (hrank.trans hi)

/-- A positive-semidefinite matrix has rank at most `d` exactly when its sorted eigenvalues
vanish at all indices at least `d`. The criterion also applies when `d` exceeds the size. -/
theorem PosSemidef.rank_le_iff_eigenvalues₀_eq_zero (hA : A.PosSemidef)
    (d : ℕ) :
    A.rank ≤ d ↔ ∀ i : Fin (Fintype.card ι), d ≤ (i : ℕ) →
      hA.isHermitian.eigenvalues₀ i = 0 := by
  classical
  refine ⟨fun h i hi ↦ hA.eigenvalues₀_eq_zero_of_rank_le h i hi, fun h ↦ ?_⟩
  rw [hA.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
  exact Fin.card_subtype_le_of_forall_val_lt fun i hi ↦ lt_of_not_ge fun hi' ↦ hi (h i hi')

open Polynomial in
/-- **Padding by a zero block.** The sorted eigenvalues of `[[0, 0], [0, A]]` for a
positive-semidefinite `A` are those of `A`, followed by `card m` zeros. -/
theorem PosSemidef.eigenvalues₀_fromBlocks_zero₁₁_zero₁₂_zero₂₁ {m : Type*} [Fintype m]
    [DecidableEq m] (hA : A.PosSemidef)
    (h : (fromBlocks 0 0 0 A : Matrix (m ⊕ ι) (m ⊕ ι) 𝕜).IsHermitian)
    (k : Fin (Fintype.card (m ⊕ ι))) :
    h.eigenvalues₀ k =
      if hk : (k : ℕ) < Fintype.card ι then hA.isHermitian.eigenvalues₀ ⟨k, hk⟩ else 0 := by
  -- The padded list, as a function of the natural-number index.
  set g : ℕ → ℝ := fun k ↦
    if hk : k < Fintype.card ι then hA.isHermitian.eigenvalues₀ ⟨k, hk⟩ else 0 with hg
  have hanti : Antitone fun k : Fin (Fintype.card (m ⊕ ι)) ↦ g k := by
    intro a b hab
    rw [Fin.le_def] at hab
    simp only [hg]
    split_ifs with hb ha ha
    · exact hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.2 hab)
    · exact absurd (lt_of_le_of_lt hab hb) ha
    · exact hA.eigenvalues₀_nonneg _
    · exact le_rfl
  refine congrFun (h.eigenvalues₀_eq_of_charpoly_eq hanti ?_) k
  -- Both characteristic polynomials are `X ^ card m * ∏ⱼ (X - λⱼ(A))`.
  rw [charpoly_fromBlocks_zero₁₂, charpoly_zero, hA.isHermitian.charpoly_eq_prod_eigenvalues₀,
    Fin.prod_univ_eq_prod_range (fun k ↦ X - C (g k : 𝕜)), Fintype.card_sum, add_comm,
    Finset.prod_range_add, ← Fin.prod_univ_eq_prod_range, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [hg]
  · simp [hg]

/-- A Hermitian matrix with a positive lower bound on its eigenvalues is positive definite. -/
theorem IsHermitian.posDef_of_le_eigenvalues (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hle : ∀ i, c ≤ hA.eigenvalues i) : A.PosDef :=
  hA.posDef_iff_eigenvalues_pos.mpr fun i ↦ hc.trans_le (hle i)

/-- A Hermitian matrix is positive definite exactly when all its sorted eigenvalues are
positive. -/
theorem IsHermitian.posDef_iff_eigenvalues₀_pos (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ i, 0 < hA.eigenvalues₀ i := by
  rw [hA.posDef_iff_eigenvalues_pos]
  exact ⟨fun h i ↦ hA.eigenvalues_apply_equivOfCardEq i ▸ h _,
    fun h i ↦ hA.eigenvalues₀_equivOfCardEq_symm i ▸ h _⟩

/-- A Hermitian matrix is positive semidefinite exactly when all its sorted eigenvalues are
nonnegative. -/
theorem IsHermitian.posSemidef_iff_eigenvalues₀_nonneg (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ i, 0 ≤ hA.eigenvalues₀ i := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  exact ⟨fun h i ↦ hA.eigenvalues_apply_equivOfCardEq i ▸ h _,
    fun h i ↦ hA.eigenvalues₀_equivOfCardEq_symm i ▸ h _⟩

/-- The sorted eigenvalues of the shift `-A + c • 1` of a Hermitian matrix are `c - λ`, for the
sorted eigenvalues `λ` of `A` in reverse order. -/
theorem IsHermitian.eigenvalues₀_neg_add_smul_one (hA : A.IsHermitian) (c : ℝ)
    (hB : (-A + c • (1 : Matrix ι ι 𝕜)).IsHermitian) (i : Fin (Fintype.card ι)) :
    hB.eigenvalues₀ i = c - hA.eigenvalues₀ i.rev := by
  rw [hA.neg.eigenvalues₀_add_smul_one c hB, Pi.add_apply, hA.eigenvalues₀_neg, neg_add_eq_sub]

/-- **Shifted positive definiteness.** For a Hermitian matrix `A` and a real `c`, the matrix
`c • 1 - A` is positive definite exactly when every eigenvalue of `A` is less than `c`. -/
theorem IsHermitian.posDef_smul_one_sub_iff (hA : A.IsHermitian) (c : ℝ) :
    (c • (1 : Matrix ι ι 𝕜) - A).PosDef ↔ ∀ i, hA.eigenvalues₀ i < c := by
  have hB : (-A + c • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    hA.neg.add (isHermitian_one.smul (IsSelfAdjoint.all c))
  rw [← neg_add_eq_sub, hB.posDef_iff_eigenvalues₀_pos]
  simp only [hA.eigenvalues₀_neg_add_smul_one c hB, sub_pos]
  exact (Fin.rev_surjective.forall (p := fun i ↦ hA.eigenvalues₀ i < c)).symm

/-- **Shifted positive semidefiniteness.** For a Hermitian matrix `A` and a real `c`, the matrix
`c • 1 - A` is positive semidefinite exactly when every eigenvalue of `A` is at most `c`. -/
theorem IsHermitian.posSemidef_smul_one_sub_iff (hA : A.IsHermitian) (c : ℝ) :
    (c • (1 : Matrix ι ι 𝕜) - A).PosSemidef ↔ ∀ i, hA.eigenvalues₀ i ≤ c := by
  have hB : (-A + c • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    hA.neg.add (isHermitian_one.smul (IsSelfAdjoint.all c))
  rw [← neg_add_eq_sub, hB.posSemidef_iff_eigenvalues₀_nonneg]
  simp only [hA.eigenvalues₀_neg_add_smul_one c hB, sub_nonneg]
  exact (Fin.rev_surjective.forall (p := fun i ↦ hA.eigenvalues₀ i ≤ c)).symm

/-- **Shifted positive semidefiniteness from below.** For a Hermitian matrix `A` and a real `c`,
the matrix `A - c • 1` is positive semidefinite, that is `c • 1 ≤ A` in the Loewner order, exactly
when every eigenvalue of `A` is at least `c`. -/
theorem IsHermitian.posSemidef_sub_smul_one_iff (hA : A.IsHermitian) (c : ℝ) :
    (A - c • (1 : Matrix ι ι 𝕜)).PosSemidef ↔ ∀ i, c ≤ hA.eigenvalues₀ i := by
  have hB : (A + (-c) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    hA.add (isHermitian_one.smul (IsSelfAdjoint.all _))
  rw [sub_eq_add_neg, ← neg_smul, hB.posSemidef_iff_eigenvalues₀_nonneg,
    hA.eigenvalues₀_add_smul_one (-c) hB]
  simp only [Pi.add_apply, ← sub_eq_add_neg, sub_nonneg]

open scoped InnerProductSpace in
/-- **The second smallest eigenvalue bounds the quadratic form below off a kernel vector.** For a
positive-semidefinite matrix `A` over a real-or-complex field, of size `n ≥ 2`, with a nonzero
kernel vector `v`, the Rayleigh quotient on vectors orthogonal to `v` is at least the second
smallest sorted eigenvalue. -/
theorem PosSemidef.eigenvalues₀_mul_dotProduct_self_le_of_mulVec_eq_zero
    (hA : A.PosSemidef) (hn : 2 ≤ Fintype.card ι) {v : ι → 𝕜} (hv : v ≠ 0) (hAv : A *ᵥ v = 0)
    {x : ι → 𝕜} (hx : star x ⬝ᵥ v = 0) :
    hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ *
      RCLike.re (star x ⬝ᵥ x) ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  set c := hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ with hc_def
  let l : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  -- Remove the bottom eigenvector from the sorted eigenbasis.
  set b := hT.eigenvectorBasis finrank_euclideanSpace l
  have key (y : EuclideanSpace 𝕜 ι) (hy : ⟪b, y⟫_𝕜 = 0) :
      c * ‖y‖ ^ 2 ≤ RCLike.re ⟪A.toEuclideanLin y, y⟫_𝕜 := by
    have hmem : y ∈ (hT.eigenvectorBasis finrank_euclideanSpace).spanIndices {l}ᶜ := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      rw [Set.notMem_compl_iff, Set.mem_singleton_iff] at hi
      rw [OrthonormalBasis.repr_apply_apply, hi, hy]
    refine hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace (fun i hi ↦ ?_) hmem
    rw [hc_def, hA.isHermitian.eigenvalues₀_eq_eigenvalues]
    refine hT.eigenvalues_antitone finrank_euclideanSpace ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, l] at hi
    simp only [Fin.le_def]
    omega
  let u := WithLp.toLp 2 v
  let z := WithLp.toLp 2 x
  have hu : A.toEuclideanLin u = 0 := by simp [u, toLpLin_apply, hAv]
  have hz : ⟪z, u⟫_𝕜 = 0 := by
    simpa [z, u, EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using hx
  have hc : 0 ≤ c := hA.eigenvalues₀_nonneg _
  have huv : 0 < ‖u‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa [u] using hv))
  suffices c * ‖z‖ ^ 2 ≤ RCLike.re ⟪A.toEuclideanLin z, z⟫_𝕜 by
    rw [A.re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec] at this
    simpa only [z, norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp,
      dotProduct_comm x (star x), WithLp.ofLp_toLp] using this
  by_cases hα : ⟪b, u⟫_𝕜 = 0
  · -- A kernel vector orthogonal to the bottom eigenvector forces the bound to be zero.
    have h := key u hα
    simp only [hu, inner_zero_left, map_zero] at h
    rw [le_antisymm (nonpos_of_mul_nonpos_left h huv) hc, zero_mul]
    rw [A.re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
    exact (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1
  · -- Subtract a kernel vector to remove the bottom component without changing the form.
    let t := ⟪b, z⟫_𝕜 / ⟪b, u⟫_𝕜
    have h := key (z - t • u) (by simp [inner_sub_right, inner_smul_right, t, hα])
    have hform : ⟪A.toEuclideanLin (z - t • u), z - t • u⟫_𝕜 =
        ⟪A.toEuclideanLin z, z⟫_𝕜 := by
      simp [map_sub, map_smul, hu, inner_sub_right, inner_smul_right, hT z u]
    rw [hform, norm_sub_sq (𝕜 := 𝕜), inner_smul_right, hz, mul_zero, map_zero,
      mul_zero, sub_zero] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ‖t • u‖)) hc).trans h

open scoped InnerProductSpace in
/-- **Some vector orthogonal to any given vector has Rayleigh quotient at most the second
smallest eigenvalue.** For a Hermitian matrix `A` of size `n ≥ 2` and any vector `v`, some
nonzero `x` orthogonal to `v` has this upper bound. Equality follows when the companion
positive-semidefinite kernel-vector lower bound applies. -/
theorem IsHermitian.exists_dotProduct_mulVec_le_eigenvalues₀_mul
    (hA : A.IsHermitian) (hn : 2 ≤ Fintype.card ι) (v : ι → 𝕜) :
    ∃ x : ι → 𝕜, x ≠ 0 ∧ star x ⬝ᵥ v = 0 ∧
      RCLike.re (star x ⬝ᵥ (A *ᵥ x)) ≤
        hA.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ * RCLike.re (star x ⬝ᵥ x) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let k : Fin (Fintype.card ι) := ⟨Fintype.card ι - 2, by omega⟩
  have hdim : (k : ℕ) + 1 ≤ Module.finrank 𝕜 (𝕜 ∙ WithLp.toLp 2 v)ᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ WithLp.toLp 2 v)
    have h1 : Module.finrank 𝕜 (𝕜 ∙ WithLp.toLp 2 v) ≤ 1 :=
      (finrank_span_le_card ({WithLp.toLp 2 v} : Set (EuclideanSpace 𝕜 ι))).trans (by simp)
    rw [finrank_euclideanSpace] at h
    simp only [k]
    omega
  obtain ⟨y, hy, hy1, hle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    finrank_euclideanSpace k _ hdim
  refine ⟨y.ofLp, ?_, ?_, ?_⟩
  · intro h
    have : y = 0 := by simpa using congrArg (WithLp.toLp 2) h
    simp [this] at hy1
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
    have hy' : ⟪y, WithLp.toLp 2 v⟫_𝕜 = 0 := by rw [← inner_conj_symm, hy, map_zero]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
      dotProduct_comm] using hy'
  · rw [hA.eigenvalues₀_eq_eigenvalues]
    simpa [← EuclideanSpace.inner_eq_star_dotProduct, ← norm_sq_eq_re_inner (𝕜 := 𝕜),
      hy1, A.re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec, dotProduct_comm] using hle

/-- The eigenvalues of the linear map of a Hermitian matrix are its real sorted eigenvalues,
cast into the scalar field. -/
theorem IsHermitian.hasEigenvalue_toLin'_iff (hA : A.IsHermitian) {μ : 𝕜} :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ ∃ i, (hA.eigenvalues₀ i : 𝕜) = μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, toLin'_apply', spectrum_mulVecLin,
    hA.spectrum_eq_image_range,
    ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective.range_comp]
  simp only [Set.mem_image, Set.mem_range, Function.comp_apply,
    hA.eigenvalues_apply_equivOfCardEq, exists_exists_eq_and]

/-- A real number is an eigenvalue of the operator `Matrix.toLpLin p p A` of a matrix `A` exactly
when it belongs to the real spectrum of `A`. For `p = 2` this operator is `Matrix.toEuclideanLin A`.
The matrix need not be Hermitian. -/
@[simp]
theorem hasEigenvalue_toLpLin_iff (p : ENNReal) {μ : ℝ} :
    Module.End.HasEigenvalue (toLpLin p p A) (μ : 𝕜) ↔ μ ∈ spectrum ℝ A := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_toLpLin,
    ← RCLike.algebraMap_eq_ofReal]
  exact spectrum.algebraMap_mem_iff 𝕜

/-! ### Weyl's additive inequalities and rank perturbations -/

/-- **Weyl's additive inequality** for Hermitian matrices, upper form: if `i + j ≤ k`, then
`λₖ(A + B) ≤ λᵢ(A) + λⱼ(B)` for the decreasing enumerations `eigenvalues₀`. For `k = i + j`
this is the classical `λ_{i+j-1}(A + B) ≤ λᵢ(A) + λⱼ(B)` in one-based indexing. -/
theorem IsHermitian.eigenvalues₀_add_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (i : ℕ) + j ≤ k) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j := by
  have hA' := isSymmetric_toEuclideanLin_iff.mpr hA
  have hB' := isSymmetric_toEuclideanLin_iff.mpr hB
  have h := hA'.eigenvalues_add_le hB' finrank_euclideanSpace hk
  rw [LinearMap.IsSymmetric.eigenvalues_congr (map_add toEuclideanLin A B).symm (hA'.add hB')
    (isSymmetric_toEuclideanLin_iff.mpr (hA.add hB))] at h
  -- The matrix enumeration is defined using the symmetric Euclidean operator.
  simpa only [Matrix.IsHermitian.eigenvalues₀] using h

/-- **Weyl's additive inequality** for Hermitian matrices, lower form: if
`k + card ι ≤ i + j + 1`, then `λᵢ(A) + λⱼ(B) ≤ λₖ(A + B)` for the decreasing enumerations
`eigenvalues₀`. -/
theorem IsHermitian.le_eigenvalues₀_add (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι ≤ i + j + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k := by
  have hA' := isSymmetric_toEuclideanLin_iff.mpr hA
  have hB' := isSymmetric_toEuclideanLin_iff.mpr hB
  have h := hA'.le_eigenvalues_add hB' finrank_euclideanSpace hk
  rw [LinearMap.IsSymmetric.eigenvalues_congr (map_add toEuclideanLin A B).symm (hA'.add hB')
    (isSymmetric_toEuclideanLin_iff.mpr (hA.add hB))] at h
  -- The matrix enumeration is defined using the symmetric Euclidean operator.
  simpa only [Matrix.IsHermitian.eigenvalues₀] using h

/-- A Hermitian matrix of rank at most `r` has at most `r` positive eigenvalues: its sorted
eigenvalues are nonpositive from index `r` on. -/
theorem IsHermitian.eigenvalues₀_nonpos_of_rank_le (hA : A.IsHermitian) {r : ℕ}
    (hrank : A.rank ≤ r) (i : Fin (Fintype.card ι)) (hi : r ≤ (i : ℕ)) :
    hA.eigenvalues₀ i ≤ 0 := by
  classical
  by_contra! hpos
  -- The eigenvalues at indices `0, …, i` are all positive, hence nonzero.
  have hcard : (i : ℕ) < A.rank := by
    rw [hA.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
    refine ((Tuple.lt_card_gt_iff_apply_gt_of_antitone hA.eigenvalues₀_antitone).mpr hpos).trans_le
      (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter_univ] at hj ⊢
    exact hj.ne'
  omega

open Finset in
/-- **One-sided interlacing.** If `A - B` has at most `r` positive eigenvalues, counted with
multiplicity, then `λ_{i+r}(A) ≤ λᵢ(B)`. The negative eigenvalues of `A - B` do not matter. -/
theorem IsHermitian.eigenvalues₀_le_of_card_pos_eigenvalues₀_sub_le (hA : A.IsHermitian)
    (hB : B.IsHermitian) {r : ℕ} (h : #{j | 0 < (hA.sub hB).eigenvalues₀ j} ≤ r)
    {i k : Fin (Fintype.card ι)} (hk : (i : ℕ) + r ≤ k) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ i := by
  have hr : r < Fintype.card ι := by omega
  have hC : (hA.sub hB).eigenvalues₀ ⟨r, hr⟩ ≤ 0 := not_lt.1 fun hpos ↦ h.not_gt
    ((Tuple.lt_card_gt_iff_apply_gt_of_antitone (hA.sub hB).eigenvalues₀_antitone).2 hpos)
  rw [IsHermitian.eigenvalues₀_congr (add_sub_cancel B A).symm hA (hB.add (hA.sub hB))]
  exact (hB.eigenvalues₀_add_le (hA.sub hB) hk).trans (add_le_of_nonpos_right hC)

open Finset in
/-- **Rank interlacing.** If `A - B` has rank at most `r`, then `λ_{i+r}(A) ≤ λᵢ(B)`: a
Hermitian perturbation of rank at most `r` raises each sorted eigenvalue no higher than the one
`r` places before it. -/
theorem IsHermitian.eigenvalues₀_le_of_rank_sub_le (hA : A.IsHermitian)
    (hB : B.IsHermitian) {r : ℕ} (hrank : (A - B).rank ≤ r) {i k : Fin (Fintype.card ι)}
    (hk : (i : ℕ) + r ≤ k) : hA.eigenvalues₀ k ≤ hB.eigenvalues₀ i := by
  rw [(hA.sub hB).rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype] at hrank
  exact hA.eigenvalues₀_le_of_card_pos_eigenvalues₀_sub_le hB
    ((card_le_card (monotone_filter_right _ fun _ _ h ↦ h.ne')).trans hrank) hk

open Finset in
/-- **Rank perturbation of eigenvalue counts.** Passing from `B` to `A` increases the number of
sorted eigenvalues in `(-∞, t]`, counted with multiplicity, by at most `rank (A - B)`. -/
theorem IsHermitian.card_eigenvalues₀_le_le_card_add_rank (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) :
    #{i | hA.eigenvalues₀ i ≤ t} ≤ #{i | hB.eigenvalues₀ i ≤ t} + (A - B).rank := by
  set r := (A - B).rank
  have hrank : (B - A).rank ≤ r := by rw [← neg_sub, Matrix.rank_neg]
  -- Shift the indices of `A` by `r`: by rank interlacing those staying below the size index
  -- eigenvalues of `B` in `(-∞, t]`, and at most `r` of them overshoot.
  calc #{i | hA.eigenvalues₀ i ≤ t}
      = #(({i | hA.eigenvalues₀ i ≤ t} : Finset _).image fun i : Fin _ ↦ (i : ℕ) + r) :=
        (card_image_of_injective _ fun i j h ↦ Fin.ext (by simpa using h)).symm
    _ ≤ #((({i | hB.eigenvalues₀ i ≤ t} : Finset _).image Fin.val) ∪
          Ico (Fintype.card ι) (Fintype.card ι + r)) := by
        refine card_le_card fun m hm ↦ ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        rw [mem_filter_univ] at hi
        rw [mem_union, mem_image, mem_Ico]
        by_cases h : (i : ℕ) + r < Fintype.card ι
        · refine Or.inl ⟨⟨i + r, h⟩, ?_, rfl⟩
          rw [mem_filter_univ]
          exact (hB.eigenvalues₀_le_of_rank_sub_le hA hrank le_rfl).trans hi
        · exact Or.inr ⟨by omega, by omega⟩
    _ ≤ #({i | hB.eigenvalues₀ i ≤ t} : Finset _) + r := by
        refine (card_union_le _ _).trans ?_
        rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico]
        omega

open Finset in
/-- **Rank perturbation bound for eigenvalue counts.** The numbers of sorted eigenvalues of two
Hermitian matrices in `(-∞, t]`, counted with multiplicity, differ by at most the rank of their
difference. -/
theorem IsHermitian.abs_card_eigenvalues₀_le_sub_card_le_rank (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) :
    |(#{i | hA.eigenvalues₀ i ≤ t} : ℤ) - #{i | hB.eigenvalues₀ i ≤ t}| ≤ (A - B).rank := by
  have hAB := hA.card_eigenvalues₀_le_le_card_add_rank hB t
  have hBA := hB.card_eigenvalues₀_le_le_card_add_rank hA t
  rw [← neg_sub, Matrix.rank_neg] at hBA
  rw [abs_le]
  constructor <;> omega

section InterlacingLimits

open Filter Finset Topology

variable {κ : Type*} {l : Filter κ} {n : κ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  {H B : ∀ k, Matrix (n k) (n k) 𝕜} (hH : ∀ k, (H k).IsHermitian) (hB : ∀ k, (B k).IsHermitian)
  {r d : ℕ} {μ : κ → ℝ}
  (hμ : ∀ᶠ k in l, ∃ h : r < Fintype.card (n k), (hB k).eigenvalues₀ ⟨r, h⟩ = μ k)
  (hd : ∀ᶠ k in l, #{j | 0 < ((hH k).sub (hB k)).eigenvalues₀ j} ≤ d)

include hμ hd

/-- **A lower bound for the eigenvalues of perturbations.** If eventually `H k - B k` has at most
`d` positive eigenvalues and more than `r + d` eigenvalues of `H k` lie above `a`, then the
eigenvalue `μ k` with index `r` of `B k`, in decreasing order, eventually lies above `a`. Here `μ k`
need only be this eigenvalue eventually. -/
theorem eventually_lt_eigenvalues₀_of_card_pos_eigenvalues₀_sub_le {a : ℝ}
    (hbulk : ∀ᶠ k in l, r + d < #{j | a < (hH k).eigenvalues₀ j}) : ∀ᶠ k in l, a < μ k := by
  filter_upwards [hμ, hd, hbulk] with k ⟨hr, hμk⟩ hdk hk
  have hrd := hk.trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _))
  exact ((Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := ⟨r + d, hrd⟩)
    (hH k).eigenvalues₀_antitone).1 hk).trans_le
      (((hH k).eigenvalues₀_le_of_card_pos_eigenvalues₀_sub_le (hB k) hdk le_rfl).trans_eq hμk)

/-- **Eigenvalues that a perturbation leaves at the edge.** Let the eigenvalues of the Hermitian
matrices `H k` eventually lie below every `y > b`, and for every `y < b` let eventually more than
`r + d` of them be greater than `y`. If eventually `B k - H k` has at most `r` and `H k - B k` at
most `d` positive eigenvalues, then the eigenvalue `μ k` with index `r` of `B k`, in decreasing
order, tends to `b`. Here `μ k` need only be this eigenvalue eventually. -/
theorem tendsto_eigenvalues₀_of_card_pos_eigenvalues₀_sub_le {b : ℝ}
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hbulk : ∀ y, y < b → ∀ᶠ k in l, r + d < #{j | y < (hH k).eigenvalues₀ j})
    (hr : ∀ᶠ k in l, #{j | 0 < ((hB k).sub (hH k)).eigenvalues₀ j} ≤ r) : Tendsto μ l (𝓝 b) := by
  refine tendsto_order.2 ⟨fun a ha ↦ eventually_lt_eigenvalues₀_of_card_pos_eigenvalues₀_sub_le
    hH hB hμ hd (hbulk a ha), fun a ha ↦ ?_⟩
  filter_upwards [hμ, hr, hb a ha] with k ⟨hrk, hμk⟩ hk hak
  refine hμk.symm.trans_lt (((hB k).eigenvalues₀_le_of_card_pos_eigenvalues₀_sub_le (hH k) hk
    (i := ⟨0, r.zero_le.trans_lt hrk⟩) (Nat.zero_add r).le).trans_lt ?_)
  rw [← (hH k).eigenvalues_apply_equivOfCardEq]
  exact hak _

end InterlacingLimits

/-- Mathlib's eigenvalue family of a Hermitian matrix indexed by `Fin n` is a reindexing of its
decreasing eigenvalues by a permutation of `Fin n`. -/
theorem IsHermitian.exists_perm_eigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : ∃ σ : Equiv.Perm (Fin n),
      hA.eigenvalues = (hA.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm) ∘ ⇑σ := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨e.symm.trans (finCongr (Fintype.card_fin n).symm).symm, ?_⟩
  funext i
  simp [IsHermitian.eigenvalues, e]

/-- A statistic of the eigenvalues that does not depend on their order takes the same value on
Mathlib's eigenvalue family of a Hermitian matrix indexed by `Fin n` and on its decreasing
eigenvalues. -/
theorem IsHermitian.apply_eigenvalues_eq {n : ℕ} {X : Type*} {F : (Fin n → ℝ) → X}
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    F hA.eigenvalues = F (hA.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm) := by
  obtain ⟨σ, hσ⟩ := hA.exists_perm_eigenvalues_eq
  rw [hσ, hFσ]

end Matrix

namespace selfAdjoint

open Matrix Matrix.UnitaryGroup

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The decreasing eigenvalues of a self-adjoint matrix indexed by `Fin n`. -/
noncomputable abbrev orderedEigenvalues (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    Fin n → ℝ :=
  (isHermitian_coe A).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm

/-- The ordered eigenvalue vector is antitone, with repeats allowed. -/
theorem orderedEigenvalues_antitone (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    Antitone (orderedEigenvalues A) :=
  (isHermitian_coe A).eigenvalues₀_antitone.comp_monotone
    (Fin.castOrderIso (Fintype.card_fin n).symm).monotone

open Polynomial in
/-- The characteristic polynomial factors over the ordered eigenvalues. -/
theorem charpoly_eq_prod_orderedEigenvalues
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    (A : Matrix (Fin n) (Fin n) 𝕜).charpoly =
      ∏ k, (X - C (orderedEigenvalues A k : 𝕜)) := by
  rw [(isHermitian_coe A).charpoly_eq_prod_eigenvalues₀]
  simpa only [orderedEigenvalues, Function.comp_apply, finCongr_apply] using
    ((finCongr (Fintype.card_fin n).symm).prod_comp
      (fun k ↦ X - C ((isHermitian_coe A).eigenvalues₀ k : 𝕜))).symm

open Polynomial in
/-- An antitone factorization of the characteristic polynomial determines the ordered spectrum. -/
theorem orderedEigenvalues_eq_of_charpoly_eq
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))
    {lam : Fin n → ℝ} (hlam : Antitone lam)
    (hchar : (A : Matrix (Fin n) (Fin n) 𝕜).charpoly =
      ∏ k, (X - C (lam k : 𝕜))) :
    orderedEigenvalues A = lam := by
  let μ : Fin (Fintype.card (Fin n)) → ℝ :=
    fun k ↦ lam (k.cast (Fintype.card_fin n))
  have hμ : Antitone μ := by
    intro i j hij
    exact hlam (by simpa [μ] using hij)
  have hprod : ∏ k : Fin n, (X - C (lam k : 𝕜)) =
      ∏ k : Fin (Fintype.card (Fin n)), (X - C (μ k : 𝕜)) := by
    refine Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun k ↦ ?_
    simp [μ]
  have heig := (isHermitian_coe A).eigenvalues₀_eq_of_charpoly_eq hμ (hchar.trans hprod)
  funext k
  simpa [orderedEigenvalues, μ] using
    congrFun heig (k.cast (Fintype.card_fin n).symm)

/-- Unitary conjugation leaves the ordered eigenvalue vector unchanged. -/
@[simp] theorem orderedEigenvalues_selfAdjointConj
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) (U : unitaryGroup (Fin n) 𝕜) :
    orderedEigenvalues (selfAdjointConj U A) = orderedEigenvalues A := by
  have h : (selfAdjointConj U A : Matrix (Fin n) (Fin n) 𝕜) = U.val * A * star U.val := by
    rw [coe_selfAdjointConj_apply, star_eq_conjTranspose]
  have hA : (U.val * A * star U.val).IsHermitian := h ▸ isHermitian_coe (selfAdjointConj U A)
  exact congrArg (· ∘ Fin.cast (Fintype.card_fin n).symm)
    (((isHermitian_coe _).eigenvalues₀_congr h hA).trans
      ((isHermitian_coe A).eigenvalues₀_mul_mul_star U.property hA))

/-- The ordered eigenvalues of a decreasing real diagonal are its diagonal entries. -/
@[simp] theorem orderedEigenvalues_selfAdjointDiagonal {d : Fin n → ℝ} (hd : Antitone d) :
    orderedEigenvalues (TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) d) = d := by
  let D := TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) d
  have hD : (D : Matrix (Fin n) (Fin n) 𝕜) = diagonal (fun i ↦ (d i : 𝕜)) :=
    TauCeti.coe_selfAdjointDiagonal d
  have hdiag : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := hD ▸ isHermitian_coe D
  have h := (isHermitian_coe D).eigenvalues₀_congr hD hdiag
  have he := eigenvalues₀_conjStarAlgAut_diagonal (1 : unitaryGroup (Fin n) 𝕜) hd
    (hA := by simpa using hdiag)
  funext i
  rw [orderedEigenvalues, Function.comp_apply, h]
  simpa [Function.comp_def, Unitary.conjStarAlgAut_apply,
    Subsingleton.elim (Fintype.orderIsoFinOfCardEq (Fin n) rfl)
      (Fin.castOrderIso (Fintype.card_fin n))] using
        congrFun he (Fin.cast (Fintype.card_fin n).symm i)

/-- The ordered eigenvalues of a real diagonal matrix do not depend on the order of its entries. -/
@[simp] theorem orderedEigenvalues_selfAdjointDiagonal_comp_perm (d : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    orderedEigenvalues (TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) (d ∘ σ)) =
      orderedEigenvalues (TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) d) := by
  refine congrArg (· ∘ Fin.cast (Fintype.card_fin n).symm)
    (((isHermitian_coe _).eigenvalues₀_eq_eigenvalues₀_iff (isHermitian_coe _)).2 ?_)
  rw [TauCeti.coe_selfAdjointDiagonal, TauCeti.coe_selfAdjointDiagonal, charpoly_diagonal,
    charpoly_diagonal]
  exact Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (d i : 𝕜)

/-- The ordered eigenvalues of a self-adjoint matrix sum to the real part of its trace. -/
theorem sum_orderedEigenvalues (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    ∑ i, orderedEigenvalues A i = RCLike.re (A : Matrix (Fin n) (Fin n) 𝕜).trace := by
  rw [← (isHermitian_coe A).sum_eigenvalues₀_eq_re_trace]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun _ ↦ rfl

open scoped TauCeti.SelfAdjointMatrix in
/-- The squares of the ordered eigenvalues of a self-adjoint matrix sum to its squared Frobenius
norm. -/
theorem sum_orderedEigenvalues_sq (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    ∑ i, orderedEigenvalues A i ^ 2 = ‖A‖ ^ 2 := by
  rw [norm_sq_eq_rclike_re_trace_sq, ← (isHermitian_coe A).sum_eigenvalues₀_pow_eq_re_trace_pow]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun _ ↦ rfl

/-- Every self-adjoint matrix is a unitary conjugate of its ordered real diagonal. -/
theorem exists_selfAdjointConj_diagonal (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    ∃ U : unitaryGroup (Fin n) 𝕜,
      A = selfAdjointConj U (TauCeti.selfAdjointDiagonal (orderedEigenvalues A)) := by
  let D := TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) (orderedEigenvalues A)
  have hEq : (isHermitian_coe D).eigenvalues₀ = (isHermitian_coe A).eigenvalues₀ := by
    funext i
    exact congrFun (orderedEigenvalues_selfAdjointDiagonal (𝕜 := 𝕜)
      (orderedEigenvalues_antitone A)) (Fin.cast (Fintype.card_fin n) i)
  obtain ⟨U, hU, h⟩ := (isHermitian_coe D).exists_unitary_conj_of_eigenvalues₀_eq
    (isHermitian_coe A) hEq
  refine ⟨⟨U, hU⟩, Subtype.ext ?_⟩
  rw [coe_selfAdjointConj_apply, ← star_eq_conjTranspose]
  exact h

end selfAdjoint
