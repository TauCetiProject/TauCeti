/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Ky Fan sums of singular values

For a linear map `A : E →ₗ[𝕜] F` between finite-dimensional inner product spaces, the Ky Fan
`k`-sum `A.kyFanSum k = ∑_{i < k} σᵢ(A)` is the sum of its `k` largest singular values. This file
proves Ky Fan's maximum principle: for orthonormal families `(uᵢ)` in `F` and `(vᵢ)` in `E` with
`k` members,

  `‖∑ᵢ ⟪uᵢ, A vᵢ⟫‖ ≤ σ₀(A) + ⋯ + σₖ₋₁(A)`,

with equality attained by the leading singular pairs. The resulting variational characterization
`LinearMap.kyFanSum_le_iff` exhibits each Ky Fan sum as a supremum of the seminorms
`A ↦ ‖∑ᵢ ⟪uᵢ, A vᵢ⟫‖`, so the Ky Fan sums inherit the triangle inequality, homogeneity, and
invariance under isometric changes of coordinates, with no comparison of individual singular
values. The same weight argument gives Ky Fan's trace inequality for a symmetric operator: over an
orthonormal family with `k` members, the diagonal entries `re ⟪T wᵢ, wᵢ⟫` sum to at most the sum
of the `k` largest eigenvalues of `T`, with equality for the leading eigenvectors. Applied to `-T`
it gives the minimum principle: these sums are at least the sum of the `k` smallest eigenvalues,
with equality for the trailing eigenvectors.

The bound expands `A` in its singular system `A x = ∑ⱼ σⱼ ⟪vⱼ', x⟫ uⱼ'`. The total weight that the
two families place on the `j`-th singular pair is at most `1` by Bessel's inequality, and the
weights add up to at most `k` by Parseval's identity; such weights against the antitone sequence
of singular values give at most the sum of its first `k` terms
(`LinearMap.sum_singularValues_mul_le_kyFanSum`).

## Main declarations

* `LinearMap.kyFanSum`: the Ky Fan `k`-sum of singular values.
* `LinearMap.sum_singularValues_mul_singularValues_mul_le`: doubly substochastic weights of total
  mass at most `k` on the products `σᵢ(A) σⱼ(B)` give at most `∑_{i < k} σᵢ(A) σᵢ(B)`.
* `LinearMap.norm_sum_inner_le_kyFanSum`: Ky Fan's maximum principle, the upper bound.
* `LinearMap.sum_re_inner_apply_le_kyFanSum`: the corresponding upper bound for the real parts
  of the diagonal pairings.
* `LinearMap.sum_antitone_mul_re_inner_le_sum_mul_singularValues`: the same bound with the
  diagonal pairings weighted by an antitone nonnegative sequence.
* `LinearMap.exists_orthonormal_sum_inner_eq_kyFanSum`: the leading singular pairs attain it.
* `LinearMap.IsPositive.exists_orthonormal_sum_re_inner_eq_kyFanSum`: for a positive endomorphism
  a single orthonormal family attains it on the diagonal, `∑ᵢ re ⟪vᵢ, A vᵢ⟫ = σ₀(A) + ⋯ + σₖ₋₁(A)`.
* `LinearMap.norm_sum_inner_add_inner_le_kyFanSum`: the upper bound for families transformed by two
  pairs of symmetric operators whose squared norms add up to at most the identity.
* `LinearMap.norm_trace_comp_linearIsometryEquiv_le_kyFanSum`,
  `LinearMap.exists_linearIsometryEquiv_trace_comp_eq_kyFanSum`: for an endomorphism `A` of an
  `n`-dimensional space, `σ₀(A) + ⋯ + σₙ₋₁(A)` is the largest value of `‖tr (A Q)‖` over
  isometric automorphisms `Q`, and it is attained with `tr (A Q)` real.
* `LinearMap.re_trace_comp_le_sum_singularValues_mul_singularValues`: von Neumann's trace
  inequality `re tr (B A) ≤ ∑ᵢ σᵢ(B) σᵢ(A)`.
* `LinearMap.kyFanSum_le_iff`: the variational characterization.
* `LinearMap.kyFanSum_add_le`: the Ky Fan triangle inequality.
* `LinearMap.isWeaklyMajorizedBy_singularValues_add`: its restatement as the weak majorization
  `σ(A + B) ≺w σ(A) + σ(B)`.
* `LinearMap.kyFanSum_smul`, `LinearMap.kyFanSum_adjoint`,
  `LinearMap.kyFanSum_linearIsometryEquiv_comp`, `LinearMap.kyFanSum_comp_linearIsometryEquiv`:
  homogeneity, and invariance under adjoints and isometric changes of coordinates.
* `LinearMap.kyFanSum_subtype_comp_comp_orthogonalProjectionOnto`: extending a map by zero
  between source and target ambient spaces preserves its Ky Fan sums.
* `LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`: Ky Fan's trace inequality.
* `LinearMap.IsSymmetric.isGreatest_sum_re_inner_apply_self`: Ky Fan's maximum principle, the sum
  of the `k` largest eigenvalues as the largest diagonal sum along `k` orthonormal vectors.
* `LinearMap.IsSymmetric.sum_eigenvalues_rev_le_sum_re_inner_apply_self`,
  `LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self`: Ky Fan's minimum principle, the sum
  of the `k` smallest eigenvalues as the least such diagonal sum.
* `LinearMap.IsSymmetric.prefixSum_eigenvalues_smul_add_smul_le`,
  `LinearMap.IsSymmetric.prefixSum_eigenvalues_add_le`: the sum of the `k` largest eigenvalues is
  a convex and subadditive function of a symmetric operator.
* `LinearMap.IsSymmetric.prefixSum_eigenvalues_add_smul_id`: the effect of a scalar shift.
* `LinearMap.IsSymmetric.abs_prefixSum_eigenvalues_sub_le_min_mul_opNorm`: Weyl's bound
  gives a Lipschitz constant of `min k n` for this sum in dimension `n`.
* `LinearMap.IsSymmetric.lipschitzWith_prefixSum_eigenvalues`,
  `LinearMap.IsSymmetric.lipschitzWith_prefixSum_eigenvalues_iff`: the Lipschitz estimate
  in operator norm and its optimality.

## Provenance

The zero-extension Ky Fan identity is adapted from
`ForTauCeti/Analysis/InnerProductSpace/SinTheta/Perturbation.lean` in the
AIQ-Kitware DKPS formalization (Apache-2.0; Jon Crall and GPT-6).

## References

* K. Fan, *Maximum properties and inequalities for the eigenvalues of completely continuous
  operators*, Proc. Nat. Acad. Sci. U.S.A. **37** (1951), 760–766.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Section 3.4.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
* J. von Neumann, *Some matrix-inequalities and metrization of matric-space*, Tomsk Univ. Rev.
  **1** (1937), 286–300.
-/

public section

open Module Finset

namespace LinearMap

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The **Ky Fan `k`-sum** of `A`: the sum `σ₀(A) + ⋯ + σₖ₋₁(A)` of its `k` largest singular
values. -/
noncomputable def kyFanSum (A : E →ₗ[𝕜] F) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, A.singularValues i

theorem kyFanSum_def (A : E →ₗ[𝕜] F) (k : ℕ) :
    A.kyFanSum k = ∑ i ∈ Finset.range k, A.singularValues i :=
  (rfl)

@[simp]
theorem kyFanSum_zero_right (A : E →ₗ[𝕜] F) : A.kyFanSum 0 = 0 := by
  simp [kyFanSum_def]

@[simp]
theorem kyFanSum_succ (A : E →ₗ[𝕜] F) (k : ℕ) :
    A.kyFanSum (k + 1) = A.kyFanSum k + A.singularValues k := by
  simp [kyFanSum_def, sum_range_succ]

@[simp]
theorem kyFanSum_zero_left (k : ℕ) : (0 : E →ₗ[𝕜] F).kyFanSum k = 0 := by
  simp [kyFanSum_def]

theorem kyFanSum_nonneg (A : E →ₗ[𝕜] F) (k : ℕ) : 0 ≤ A.kyFanSum k :=
  sum_nonneg fun i _ ↦ A.singularValues_nonneg i

theorem kyFanSum_mono (A : E →ₗ[𝕜] F) : Monotone A.kyFanSum := fun _ _ h ↦
  sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun i _ _ ↦
    A.singularValues_nonneg i

/-- Only the first `rank A` singular values can be nonzero, so the Ky Fan sums stop growing at the
rank. -/
@[simp]
theorem kyFanSum_min_finrank_range (A : E →ₗ[𝕜] F) (k : ℕ) :
    A.kyFanSum (min k (finrank 𝕜 (range A))) = A.kyFanSum k := by
  refine sum_subset (Finset.range_subset_range.mpr (min_le_left _ _)) fun i hik hi ↦ ?_
  simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hik hi
  exact A.singularValues_eq_zero_iff_le_finrank_range.mpr (hi hik)

/-- Taking the adjoint preserves every Ky Fan sum, since `A` and `adjoint A` have the same
singular values. -/
@[simp]
theorem kyFanSum_adjoint (A : E →ₗ[𝕜] F) (k : ℕ) : (adjoint A).kyFanSum k = A.kyFanSum k := by
  simp [kyFanSum_def]

/-- Weights `cⱼ ∈ [0, 1]` of total mass at most `k` on the singular values of `A` give at most the
Ky Fan `k`-sum: `∑ⱼ σⱼ cⱼ ≤ σ₀ + ⋯ + σₖ₋₁`. -/
theorem sum_singularValues_mul_le_kyFanSum (A : E →ₗ[𝕜] F) {k : ℕ} {c : Fin (finrank 𝕜 E) → ℝ}
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1) (hck : ∑ j, c j ≤ k) :
    ∑ j : Fin (finrank 𝕜 E), A.singularValues j * c j ≤ A.kyFanSum k := by
  -- Extend the weights by zero to `ℕ` and compare with the antitone sequence of singular values,
  -- up to `min k (finrank 𝕜 E)` since there are only `finrank 𝕜 E` weights.
  have hsum (f : ℕ → ℝ) : ∑ j : Fin (finrank 𝕜 E), f j * c j =
      ∑ j ∈ Finset.range (finrank 𝕜 E), f j * if h : j < finrank 𝕜 E then c ⟨j, h⟩ else 0 := by
    rw [sum_fin_eq_sum_range]
    exact sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  have hcard : ∑ j, c j ≤ finrank 𝕜 E :=
    (sum_le_sum fun j _ ↦ hc1 j).trans (by simp)
  rw [hsum]
  refine le_trans ?_ ((kyFanSum_def A _).symm.trans_le
    (A.kyFanSum_mono (min_le_left k (finrank 𝕜 E))))
  refine TauCeti.sum_range_mul_le_sum_range_of_sum_le (min_le_right _ _) (fun j _ hj ↦ ?_)
    (fun j hj ↦ ?_) ?_ (fun i _ ↦ A.singularValues_antitone (Nat.le_succ i))
    (A.singularValues_nonneg _)
  · simpa [hj] using hc0 ⟨j, hj⟩
  · have hj := hj.trans_le (min_le_right _ _)
    simpa [hj] using hc1 ⟨j, hj⟩
  · have h1 := hsum fun _ ↦ 1
    simp only [one_mul] at h1
    rw [← h1, Nat.cast_min]
    exact le_min hck hcard

/-- Nonnegative weights `W i j` with row and column sums at most `1` and total mass at most `k`,
placed on the products of the singular values of `A` and `B`, give at most the sum of the first `k`
products with equal indices: `∑ᵢ ∑ⱼ σᵢ(A) σⱼ(B) W i j ≤ ∑_{i < k} σᵢ(A) σᵢ(B)`. -/
theorem sum_singularValues_mul_singularValues_mul_le (A : E →ₗ[𝕜] F) (B : E' →ₗ[𝕜] F') {k : ℕ}
    {W : Fin (finrank 𝕜 E) → Fin (finrank 𝕜 E') → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j ≤ 1) (hcol : ∀ j, ∑ i, W i j ≤ 1) (hk : ∑ i, ∑ j, W i j ≤ k) :
    ∑ i : Fin (finrank 𝕜 E), ∑ j : Fin (finrank 𝕜 E'),
        A.singularValues i * B.singularValues j * W i j ≤
      ∑ i ∈ Finset.range k, A.singularValues i * B.singularValues i := by
  let c : ℕ → ℝ := fun i ↦
    if h : i < finrank 𝕜 E then ∑ j : Fin (finrank 𝕜 E'), B.singularValues j * W ⟨i, h⟩ j else 0
  have hfilter (p : ℕ) : {i ∈ Finset.range p | i < k} = Finset.range (min p k) := by ext; simp
  -- The partial sums of `c` are weighted sums of the singular values of `B`.
  have hc (p : ℕ) (hp : p ≤ finrank 𝕜 E) :
      ∑ i ∈ Finset.range p, c i ≤
        ∑ i ∈ Finset.range p, if i < k then B.singularValues i else 0 := by
    rw [← sum_filter, hfilter, ← kyFanSum_def]
    calc ∑ i ∈ Finset.range p, c i
        = ∑ j : Fin (finrank 𝕜 E'), B.singularValues j * ∑ i : Fin p, W (Fin.castLE hp i) j := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          simp [c, i.isLt.trans_le hp, Fin.castLE]
      _ ≤ B.kyFanSum (min p k) := by
          have hsub (f : Fin (finrank 𝕜 E) → ℝ) (hf : ∀ i, 0 ≤ f i) :
              ∑ i : Fin p, f (Fin.castLE hp i) ≤ ∑ i, f i :=
            (sum_map univ (Fin.castLEEmb hp) f).symm.trans_le
              (sum_le_univ_sum_of_nonneg hf)
          refine B.sum_singularValues_mul_le_kyFanSum (fun j ↦ sum_nonneg fun i _ ↦ hW _ _)
            (fun j ↦ (hsub _ fun i ↦ hW i j).trans (hcol j)) ?_
          rw [sum_comm, Nat.cast_min, le_min_iff]
          exact ⟨(sum_le_sum fun i _ ↦ hrow _).trans (by simp),
            (hsub _ fun i ↦ sum_nonneg fun j _ ↦ hW i j).trans hk⟩
  calc ∑ i : Fin (finrank 𝕜 E), ∑ j : Fin (finrank 𝕜 E'),
        A.singularValues i * B.singularValues j * W i j
      = ∑ i ∈ Finset.range (finrank 𝕜 E), A.singularValues i • c i := by
        rw [← Fin.sum_univ_eq_sum_range fun i ↦ A.singularValues i • c i]
        simp [c, mul_sum, mul_assoc]
    _ ≤ ∑ i ∈ Finset.range (finrank 𝕜 E),
          A.singularValues i • if i < k then B.singularValues i else 0 :=
        TauCeti.sum_range_smul_le_sum_range_smul hc
          (fun i _ ↦ A.singularValues_antitone i.le_succ) (A.singularValues_nonneg _)
    _ = ∑ i ∈ Finset.range (min (finrank 𝕜 E) k), A.singularValues i * B.singularValues i := by
        simp only [smul_eq_mul, mul_ite, mul_zero, ← sum_filter, hfilter]
    _ ≤ ∑ i ∈ Finset.range k, A.singularValues i * B.singularValues i :=
        sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (min_le_right _ _))
          fun i _ _ ↦ mul_nonneg (A.singularValues_nonneg i) (B.singularValues_nonneg i)

/-- The expansion step of `LinearMap.norm_sum_inner_add_inner_le_kyFanSum`: writing `A` in its
singular system and bounding each coefficient by the arithmetic-geometric mean inequality, the sum
is at most the singular values weighted by the averages of the weights `a` and `b` that the pairs
place on the right and left singular vectors. -/
private theorem norm_sum_inner_add_inner_le_sum_singularValues_mul {ι : Type*} [Fintype ι]
    (A : E →ₗ[𝕜] F) {P₁ Q₁ : F →ₗ[𝕜] F} {P₂ Q₂ : E →ₗ[𝕜] E} {u : ι → F} {v : ι → E}
    (a b : Fin (finrank 𝕜 E) → ℝ)
    (ha : a = fun j ↦
      ∑ i, (‖⟪A.rightSingularBasis j, P₂ (v i)⟫‖ ^ 2 + ‖⟪A.rightSingularBasis j, Q₂ (v i)⟫‖ ^ 2))
    (hb : b = fun j ↦
      ∑ i, (‖⟪A.leftSingularVector j, P₁ (u i)⟫‖ ^ 2 +
        ‖⟪A.leftSingularVector j, Q₁ (u i)⟫‖ ^ 2)) :
    ‖∑ i, (⟪P₁ (u i), A (P₂ (v i))⟫ + ⟪Q₁ (u i), A (Q₂ (v i))⟫)‖ ≤
      ∑ j : Fin (finrank 𝕜 E), A.singularValues j * ((a j + b j) / 2) := by
  calc ‖∑ i, (⟪P₁ (u i), A (P₂ (v i))⟫ + ⟪Q₁ (u i), A (Q₂ (v i))⟫)‖
      = ‖∑ j : Fin (finrank 𝕜 E), (A.singularValues j : 𝕜) *
          ∑ i, (⟪A.rightSingularBasis j, P₂ (v i)⟫ * ⟪P₁ (u i), A.leftSingularVector j⟫ +
            ⟪A.rightSingularBasis j, Q₂ (v i)⟫ * ⟪Q₁ (u i), A.leftSingularVector j⟫)‖ := by
        congr 1
        simp_rw [A.apply_eq_sum_singularValues_smul, inner_sum, inner_smul_right,
          ← sum_add_distrib, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ j : Fin (finrank 𝕜 E), A.singularValues j * ((a j + b j) / 2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (A.singularValues_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (A.singularValues_nonneg _)
        simp only [ha, hb, ← sum_add_distrib, sum_div]
        refine sum_le_sum fun i _ ↦ (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_inner_symm (P₁ (u i)), norm_inner_symm (Q₁ (u i))]
        nlinarith [two_mul_le_add_sq ‖⟪A.rightSingularBasis j, P₂ (v i)⟫‖
          ‖⟪A.leftSingularVector j, P₁ (u i)⟫‖, two_mul_le_add_sq
          ‖⟪A.rightSingularBasis j, Q₂ (v i)⟫‖ ‖⟪A.leftSingularVector j, Q₁ (u i)⟫‖]

/-- **Ky Fan's maximum principle for pairs of contractions.** Let `P₁, Q₁` be symmetric operators
on `F` with `‖P₁ y‖² + ‖Q₁ y‖² ≤ ‖y‖²` for every `y`, and `P₂, Q₂` symmetric operators on `E` with
`‖P₂ x‖² + ‖Q₂ x‖² ≤ ‖x‖²` for every `x`. For orthonormal families `(uᵢ)` in `F` and `(vᵢ)` in `E`
with `k` members, `‖∑ᵢ (⟪P₁ uᵢ, A (P₂ vᵢ)⟫ + ⟪Q₁ uᵢ, A (Q₂ vᵢ)⟫)‖` is at most the Ky Fan `k`-sum of
`A`.

With `P₁ = P₂ = 1` and `Q₁ = Q₂ = 0` this is Ky Fan's maximum principle
`LinearMap.norm_sum_inner_le_kyFanSum`. For symmetric `S` on `F` and `T` on `E` with eigenvalues
`αᵢ` and `βⱼ`, taking `P₁ = sin (τ S)`, `Q₁ = cos (τ S)`, `P₂ = cos (τ T)` and `Q₂ = -sin (τ T)`,
it bounds sums twisted by the phases `sin (τ (αᵢ - βⱼ))`, without passing to complex scalars. -/
theorem norm_sum_inner_add_inner_le_kyFanSum {ι : Type*} [Fintype ι] (A : E →ₗ[𝕜] F)
    {P₁ Q₁ : F →ₗ[𝕜] F} {P₂ Q₂ : E →ₗ[𝕜] E} (hP₁ : P₁.IsSymmetric) (hQ₁ : Q₁.IsSymmetric)
    (hP₂ : P₂.IsSymmetric) (hQ₂ : Q₂.IsSymmetric) (h₁ : ∀ y, ‖P₁ y‖ ^ 2 + ‖Q₁ y‖ ^ 2 ≤ ‖y‖ ^ 2)
    (h₂ : ∀ x, ‖P₂ x‖ ^ 2 + ‖Q₂ x‖ ^ 2 ≤ ‖x‖ ^ 2) {u : ι → F} {v : ι → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    ‖∑ i, (⟪P₁ (u i), A (P₂ (v i))⟫ + ⟪Q₁ (u i), A (Q₂ (v i))⟫)‖ ≤
      A.kyFanSum (Fintype.card ι) := by
  -- The weights the pairs `(P₂ vᵢ, Q₂ vᵢ)` and `(P₁ uᵢ, Q₁ uᵢ)` place on the `j`-th right and
  -- left singular vectors.
  obtain ⟨a, ha⟩ : ∃ a : Fin (finrank 𝕜 E) → ℝ, a = fun j ↦
      ∑ i, (‖⟪A.rightSingularBasis j, P₂ (v i)⟫‖ ^ 2 + ‖⟪A.rightSingularBasis j, Q₂ (v i)⟫‖ ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (finrank 𝕜 E) → ℝ, b = fun j ↦
      ∑ i, (‖⟪A.leftSingularVector j, P₁ (u i)⟫‖ ^ 2 +
        ‖⟪A.leftSingularVector j, Q₁ (u i)⟫‖ ^ 2) :=
    ⟨_, rfl⟩
  -- Bessel's inequality for `(vᵢ)` and `(uᵢ)` bounds each weight by one.
  have ha1 (j) : a j ≤ 1 := by
    have hP := hv.sum_inner_products_le (s := univ) (P₂ (A.rightSingularBasis j))
    have hQ := hv.sum_inner_products_le (s := univ) (Q₂ (A.rightSingularBasis j))
    have h := h₂ (A.rightSingularBasis j)
    simp only [OrthonormalBasis.norm_eq_one, one_pow] at h
    simp only [ha, sum_add_distrib, ← hP₂ _ (v _), ← hQ₂ _ (v _), norm_inner_symm _ (v _)]
    linarith
  have hb1 (j) : b j ≤ 1 := by
    have hP := hu.sum_inner_products_le (s := univ) (P₁ (A.leftSingularVector j))
    have hQ := hu.sum_inner_products_le (s := univ) (Q₁ (A.leftSingularVector j))
    have h := (h₁ (A.leftSingularVector j)).trans
      (pow_le_one₀ (norm_nonneg _) (A.norm_leftSingularVector_le_one j))
    simp only [hb, sum_add_distrib, ← hP₁ _ (u _), ← hQ₁ _ (u _), norm_inner_symm _ (u _)]
    linarith
  -- Parseval's identity and Bessel's inequality bound the total weights by `card ι`.
  have hasum : ∑ j, a j ≤ Fintype.card ι := by
    rw [ha, sum_comm]
    calc _ ≤ ∑ _i : ι, (1 : ℝ) := sum_le_sum fun i _ ↦ by
          simpa [sum_add_distrib, A.rightSingularBasis.sum_sq_norm_inner_right, hv.1 i] using
            h₂ (v i)
      _ = Fintype.card ι := by simp
  have hbsum : ∑ j, b j ≤ Fintype.card ι := by
    rw [hb, sum_comm]
    calc _ ≤ ∑ _i : ι, (1 : ℝ) := sum_le_sum fun i _ ↦ by
          rw [sum_add_distrib]
          have := h₁ (u i)
          rw [hu.1 i, one_pow] at this
          linarith [A.sum_norm_inner_leftSingularVector_sq_le (P₁ (u i)),
            A.sum_norm_inner_leftSingularVector_sq_le (Q₁ (u i))]
      _ = Fintype.card ι := by simp
  refine le_trans (norm_sum_inner_add_inner_le_sum_singularValues_mul A a b ha hb)
    (A.sum_singularValues_mul_le_kyFanSum (c := fun j ↦ (a j + b j) / 2)
    (fun j ↦ by rw [ha, hb]; positivity) (fun j ↦ by linarith [ha1 j, hb1 j])
    (by rw [← sum_div, sum_add_distrib]; linarith))


/-- **Ky Fan's maximum principle**, the upper bound: for orthonormal families `(uᵢ)` in `F` and
`(vᵢ)` in `E` with `k` members, `‖∑ᵢ ⟪uᵢ, A vᵢ⟫‖` is at most the Ky Fan `k`-sum of `A`. -/
theorem norm_sum_inner_le_kyFanSum {ι : Type*} [Fintype ι] (A : E →ₗ[𝕜] F) {u : ι → F}
    {v : ι → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    ‖∑ i, ⟪u i, A (v i)⟫‖ ≤ A.kyFanSum (Fintype.card ι) := by
  simpa using A.norm_sum_inner_add_inner_le_kyFanSum IsSymmetric.one IsSymmetric.zero
    IsSymmetric.one IsSymmetric.zero (fun y ↦ by simp) (fun x ↦ by simp) hu hv

/-- The real diagonal pairing of two orthonormal families under `A` is bounded by the Ky Fan sum
of its singular values. -/
theorem sum_re_inner_apply_le_kyFanSum {ι : Type*} [Fintype ι] (A : E →ₗ[𝕜] F)
    (u : ι → F) (v : ι → E) (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    ∑ i : ι, RCLike.re (inner 𝕜 (u i) (A (v i))) ≤ A.kyFanSum (Fintype.card ι) := by
  calc
    ∑ i : ι, RCLike.re (inner 𝕜 (u i) (A (v i))) =
        RCLike.re (∑ i : ι, inner 𝕜 (u i) (A (v i))) := by rw [← map_sum]
    _ ≤ ‖∑ i : ι, inner 𝕜 (u i) (A (v i))‖ := RCLike.re_le_norm _
    _ ≤ A.kyFanSum (Fintype.card ι) := A.norm_sum_inner_le_kyFanSum hu hv

/-- **Weighted Ky Fan trace core.** If the partial real diagonal pairings of two orthonormal
families are bounded by the Ky Fan sums, pairing them with weights that are antitone on the first
`n` indices and nonnegative at the last one is bounded by the same weighted pairing with the
singular values. -/
theorem sum_antitone_mul_re_inner_le_sum_mul_singularValues (B : E →ₗ[𝕜] F) {n : ℕ}
    (u : Fin n → F) (v : Fin n → E) (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    {w : ℕ → ℝ} (hw : ∀ i, i + 1 < n → w (i + 1) ≤ w i) (hw0 : 0 ≤ w (n - 1)) :
    ∑ i : Fin n, w i * RCLike.re ⟪u i, B (v i)⟫ ≤
      ∑ i : Fin n, w i * B.singularValues i := by
  let f : ℕ → ℝ := fun i ↦
    if hi : i < n then RCLike.re ⟪u ⟨i, hi⟩, B (v ⟨i, hi⟩)⟫ else 0
  let g : ℕ → ℝ := fun i ↦ B.singularValues i
  have hfg : ∀ k ≤ n, ∑ i ∈ Finset.range k, f i ≤ ∑ i ∈ Finset.range k, g i := by
    intro k hk
    have hsum : ∑ i : Fin k, f i =
        ∑ i : Fin k, RCLike.re ⟪u (Fin.castLE hk i), B (v (Fin.castLE hk i))⟫ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcast : (⟨(i : ℕ), lt_of_lt_of_le i.isLt hk⟩ : Fin n) = Fin.castLE hk i := by
        exact Fin.ext rfl
      simp [f, hcast, lt_of_lt_of_le i.isLt hk]
    have hreal : ∑ i ∈ Finset.range k, f i ≤ B.kyFanSum k := by
      calc
        _ = ∑ i : Fin k, f i := by rw [Fin.sum_univ_eq_sum_range]
        _ = ∑ i : Fin k,
            RCLike.re ⟪u (Fin.castLE hk i), B (v (Fin.castLE hk i))⟫ := hsum
        _ ≤ B.kyFanSum k := by
          simpa only [Fintype.card_fin] using B.sum_re_inner_apply_le_kyFanSum
            (fun i ↦ u (Fin.castLE hk i)) (fun i ↦ v (Fin.castLE hk i))
            (hu.comp _ (Fin.castLE_injective hk)) (hv.comp _ (Fin.castLE_injective hk))
    simpa [LinearMap.kyFanSum_def, g] using hreal
  have hcross := TauCeti.sum_range_smul_le_sum_range_smul (w := w) hfg hw hw0
  simp only [smul_eq_mul] at hcross
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ w i * f i),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ w i * g i)] at hcross
  simpa [f, g] using hcross

/-- **Ky Fan's maximum principle**, attainment: the first `k` right singular vectors and the
corresponding unit left singular vectors, completed where the singular value vanishes, are
orthonormal families with `∑ᵢ ⟪uᵢ, A vᵢ⟫ = σ₀(A) + ⋯ + σₖ₋₁(A)`. -/
theorem exists_orthonormal_sum_inner_eq_kyFanSum (A : E →ₗ[𝕜] F) {k : ℕ}
    (hkE : k ≤ finrank 𝕜 E) (hkF : k ≤ finrank 𝕜 F) :
    ∃ (u : Fin k → F) (v : Fin k → E), Orthonormal 𝕜 u ∧ Orthonormal 𝕜 v ∧
      ∑ i, ⟪u i, A (v i)⟫ = (A.kyFanSum k : 𝕜) := by
  obtain ⟨w, hw⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  refine ⟨fun i ↦ w (Fin.castLE hkF i), fun i ↦ A.rightSingularBasis (Fin.castLE hkE i),
    w.orthonormal.comp _ (Fin.castLE_injective _),
    A.rightSingularBasis.orthonormal.comp _ (Fin.castLE_injective _), ?_⟩
  rw [kyFanSum_def, ← Fin.sum_univ_eq_sum_range, RCLike.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [apply_rightSingularBasis, inner_smul_right]
  by_cases hσ : A.singularValues i = 0
  · simp [hσ]
  · beta_reduce
    rw [hw (Fin.castLE hkE i) (Fin.castLE hkF i) (by simp) (by simpa using hσ),
      inner_leftSingularVector]
    simp [hσ]

/-- **Ky Fan's maximum principle for positive endomorphisms**, attainment: for a positive
endomorphism `A` of a finite-dimensional space and `k ≤ dim E`, some orthonormal family of `k`
vectors has `∑ᵢ re ⟪vᵢ, A vᵢ⟫ = σ₀(A) + ⋯ + σₖ₋₁(A)`. -/
theorem IsPositive.exists_orthonormal_sum_re_inner_eq_kyFanSum {A : E →ₗ[𝕜] E}
    (hA : A.IsPositive) {k : ℕ} (hk : k ≤ finrank 𝕜 E) :
    ∃ v : Fin k → E, Orthonormal 𝕜 v ∧ ∑ i, RCLike.re ⟪v i, A (v i)⟫ = A.kyFanSum k := by
  obtain ⟨u, v, hu, hv, huv⟩ := A.exists_orthonormal_sum_inner_eq_kyFanSum hk hk
  refine ⟨v, hv, le_antisymm ?_ ?_⟩
  · simpa using (RCLike.re_le_norm _).trans (A.norm_sum_inner_le_kyFanSum hv hv)
  · have hu' : ∑ i, RCLike.re ⟪u i, A (u i)⟫ ≤ A.kyFanSum k := by
      simpa [map_sum] using (RCLike.re_le_norm _).trans (A.norm_sum_inner_le_kyFanSum hu hu)
    have hre : 2 * A.kyFanSum k ≤
        ∑ i, RCLike.re ⟪u i, A (u i)⟫ + ∑ i, RCLike.re ⟪v i, A (v i)⟫ := by
      have := congrArg (fun z : 𝕜 ↦ 2 * RCLike.re z) huv
      simp only [map_sum, RCLike.ofReal_re, Finset.mul_sum] at this
      rw [← this, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hA.two_mul_re_inner_le _ _
    linarith

/-- For an endomorphism `A` of an `n`-dimensional inner product space and an isometric automorphism
`Q`, `‖tr (A Q)‖ ≤ σ₀(A) + ⋯ + σₙ₋₁(A)`, the sum of all singular values of `A`. -/
theorem norm_trace_comp_linearIsometryEquiv_le_kyFanSum (A : E →ₗ[𝕜] E) (Q : E ≃ₗᵢ[𝕜] E) :
    ‖trace 𝕜 E (A ∘ₗ (Q : E →ₗ[𝕜] E))‖ ≤ A.kyFanSum (finrank 𝕜 E) := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [trace_eq_sum_inner _ b]
  simpa using A.norm_sum_inner_le_kyFanSum b.orthonormal (b.orthonormal.comp_linearIsometryEquiv Q)

/-- The trace of an endomorphism `A` of an `n`-dimensional inner product space is at most the sum
`σ₀(A) + ⋯ + σₙ₋₁(A)` of all its singular values, in absolute value. -/
theorem norm_trace_le_kyFanSum (A : E →ₗ[𝕜] E) : ‖trace 𝕜 E A‖ ≤ A.kyFanSum (finrank 𝕜 E) := by
  have h : A ∘ₗ ((LinearIsometryEquiv.refl 𝕜 E : E ≃ₗᵢ[𝕜] E) : E →ₗ[𝕜] E) = A := by ext; simp
  simpa only [h] using A.norm_trace_comp_linearIsometryEquiv_le_kyFanSum (.refl 𝕜 E)

/-- For an endomorphism `A` of an `n`-dimensional inner product space, some isometric automorphism
`Q` has `tr (A Q) = σ₀(A) + ⋯ + σₙ₋₁(A)`, the sum of all singular values of `A`. By
`LinearMap.norm_trace_comp_linearIsometryEquiv_le_kyFanSum` this is the largest value of
`‖tr (A Q)‖` over isometric automorphisms `Q`. -/
theorem exists_linearIsometryEquiv_trace_comp_eq_kyFanSum (A : E →ₗ[𝕜] E) :
    ∃ Q : E ≃ₗᵢ[𝕜] E, trace 𝕜 E (A ∘ₗ (Q : E →ₗ[𝕜] E)) = (A.kyFanSum (finrank 𝕜 E) : 𝕜) := by
  obtain ⟨u, v, hu, hv, h⟩ := A.exists_orthonormal_sum_inner_eq_kyFanSum le_rfl le_rfl
  have hspan {w : Fin (finrank 𝕜 E) → E} (hw : Orthonormal 𝕜 w) :
      ⊤ ≤ Submodule.span 𝕜 (Set.range w) :=
    (hw.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  let bu := OrthonormalBasis.mk hu (hspan hu)
  let Q := bu.equiv (.mk hv (hspan hv)) (.refl _)
  have hQ (i : Fin (finrank 𝕜 E)) : Q (u i) = v i := by
    simpa [bu] using bu.equiv_apply_basis (.mk hv (hspan hv)) (.refl _) i
  refine ⟨Q, ?_⟩
  rw [trace_eq_sum_inner _ bu, ← h]
  simp [bu, hQ]

/-- Von Neumann's trace inequality `re tr (B A) ≤ ∑ᵢ σᵢ(B) σᵢ(A)` when the domain of `A` is at
most as large as its codomain, so that `A` maps its right singular vectors to an orthonormal
family. -/
private theorem re_trace_comp_le_sum_singularValues_mul_singularValues_of_finrank_le
    (B : F →ₗ[𝕜] E) (A : E →ₗ[𝕜] F) (hEF : finrank 𝕜 E ≤ finrank 𝕜 F) :
    RCLike.re (trace 𝕜 E (B ∘ₗ A)) ≤
      ∑ i : Fin (finrank 𝕜 E), B.singularValues i * A.singularValues i := by
  obtain ⟨w, hw⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hAv (i : Fin (finrank 𝕜 E)) :
      A (A.rightSingularBasis i) = ((A.singularValues i : ℝ) : 𝕜) • w (Fin.castLE hEF i) := by
    rw [apply_rightSingularBasis]
    by_cases hσ : A.singularValues i = 0
    · simp [hσ]
    · rw [hw i _ rfl hσ]
  have h := B.sum_antitone_mul_re_inner_le_sum_mul_singularValues
    (fun i ↦ A.rightSingularBasis i) (fun i ↦ w (Fin.castLE hEF i))
    A.rightSingularBasis.orthonormal (w.orthonormal.comp _ (Fin.castLE_injective hEF))
    (w := fun i ↦ A.singularValues i) (fun i _ ↦ A.singularValues_antitone (Nat.le_succ i))
    (A.singularValues_nonneg _)
  rw [trace_eq_sum_inner _ A.rightSingularBasis, map_sum]
  simp only [comp_apply, hAv, map_smul, inner_smul_right, RCLike.re_ofReal_mul]
  simpa only [mul_comm (B.singularValues _)] using h

/-- **Von Neumann's trace inequality** for singular values: for linear maps `A : E → F` and
`B : F → E` between finite-dimensional inner product spaces, `re tr (B A) ≤ ∑ᵢ σᵢ(B) σᵢ(A)`. -/
theorem re_trace_comp_le_sum_singularValues_mul_singularValues (B : F →ₗ[𝕜] E)
    (A : E →ₗ[𝕜] F) :
    RCLike.re (trace 𝕜 E (B ∘ₗ A)) ≤
      ∑ i : Fin (finrank 𝕜 E), B.singularValues i * A.singularValues i := by
  rcases le_total (finrank 𝕜 E) (finrank 𝕜 F) with hEF | hFE
  · exact B.re_trace_comp_le_sum_singularValues_mul_singularValues_of_finrank_le A hEF
  -- Otherwise swap the factors; the singular values of `A` vanish beyond `finrank 𝕜 F`.
  have h := A.re_trace_comp_le_sum_singularValues_mul_singularValues_of_finrank_le B hFE
  rw [← trace_comp_comm'] at h
  refine h.trans_eq ?_
  simp_rw [mul_comm (A.singularValues _)]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ B.singularValues i * A.singularValues i),
    Fin.sum_univ_eq_sum_range (fun i ↦ B.singularValues i * A.singularValues i)]
  refine Finset.sum_subset (Finset.range_mono hFE) fun i _ hi ↦ ?_
  rw [A.singularValues_of_finrank_le_right (by simpa using hi), mul_zero]

/-- The **variational characterization** of the Ky Fan sums: `A.kyFanSum k ≤ c` exactly when
`‖∑ᵢ ⟪uᵢ, A vᵢ⟫‖ ≤ c` for all orthonormal families `(uᵢ)` in `F` and `(vᵢ)` in `E` with at most
`k` members. -/
theorem kyFanSum_le_iff (A : E →ₗ[𝕜] F) {k : ℕ} {c : ℝ} :
    A.kyFanSum k ≤ c ↔ ∀ m ≤ k, ∀ (u : Fin m → F) (v : Fin m → E), Orthonormal 𝕜 u →
      Orthonormal 𝕜 v → ‖∑ i, ⟪u i, A (v i)⟫‖ ≤ c := by
  refine ⟨fun h m hm u v hu hv ↦ ?_, fun h ↦ ?_⟩
  · have := A.norm_sum_inner_le_kyFanSum hu hv
    rw [Fintype.card_fin] at this
    exact this.trans ((A.kyFanSum_mono hm).trans h)
  · set m := min k (finrank 𝕜 (range A))
    obtain ⟨u, v, hu, hv, huv⟩ := A.exists_orthonormal_sum_inner_eq_kyFanSum (k := m)
      ((min_le_right _ _).trans A.finrank_range_le)
      ((min_le_right _ _).trans (Submodule.finrank_le _))
    have := h m (min_le_left _ _) u v hu hv
    rwa [huv, RCLike.norm_ofReal, abs_of_nonneg (A.kyFanSum_nonneg m),
      kyFanSum_min_finrank_range] at this

/-- The **Ky Fan triangle inequality**: `Kₖ(A + B) ≤ Kₖ(A) + Kₖ(B)` for every `k`. -/
theorem kyFanSum_add_le (A B : E →ₗ[𝕜] F) (k : ℕ) :
    (A + B).kyFanSum k ≤ A.kyFanSum k + B.kyFanSum k := by
  refine (kyFanSum_le_iff _).mpr fun m hm u v hu hv ↦ ?_
  have hA := A.norm_sum_inner_le_kyFanSum hu hv
  have hB := B.norm_sum_inner_le_kyFanSum hu hv
  rw [Fintype.card_fin] at hA hB
  simp only [LinearMap.add_apply, inner_add_right, sum_add_distrib]
  exact (norm_add_le _ _).trans
    (add_le_add (hA.trans (A.kyFanSum_mono hm)) (hB.trans (B.kyFanSum_mono hm)))

/-- **Singular-value triangle majorization.** For every length `n`, the first `n` singular values
of `A + B` are weakly majorized by the coordinatewise sums of the first `n` singular values of `A`
and of `B`. -/
theorem isWeaklyMajorizedBy_singularValues_add (A B : E →ₗ[𝕜] F) (n : ℕ) :
    TauCeti.IsWeaklyMajorizedBy (fun i : Fin n ↦ (A + B).singularValues i)
      (fun i : Fin n ↦ A.singularValues i + B.singularValues i) where
  antitone_left _ _ h := (A + B).singularValues_antitone h
  antitone_right _ _ h := add_le_add (A.singularValues_antitone h) (B.singularValues_antitone h)
  nonneg_left i := (A + B).singularValues_nonneg i
  nonneg_right i := add_nonneg (A.singularValues_nonneg i) (B.singularValues_nonneg i)
  prefixSum_le k := by
    rw [TauCeti.prefixSum_eq_sum_range k (A + B).singularValues,
      TauCeti.prefixSum_eq_sum_range k fun j ↦ A.singularValues j + B.singularValues j,
      sum_add_distrib]
    exact kyFanSum_add_le A B (min k n)

/-- The Ky Fan sums are absolutely homogeneous: `Kₖ(c • A) = ‖c‖ Kₖ(A)`. -/
@[simp]
theorem kyFanSum_smul (c : 𝕜) (A : E →ₗ[𝕜] F) (k : ℕ) :
    (c • A).kyFanSum k = ‖c‖ * A.kyFanSum k := by
  have hle (c : 𝕜) (A : E →ₗ[𝕜] F) : (c • A).kyFanSum k ≤ ‖c‖ * A.kyFanSum k := by
    refine (kyFanSum_le_iff _).mpr fun m hm u v hu hv ↦ ?_
    have hA := A.norm_sum_inner_le_kyFanSum hu hv
    rw [Fintype.card_fin] at hA
    simp only [LinearMap.smul_apply, inner_smul_right, ← mul_sum, norm_mul]
    exact mul_le_mul_of_nonneg_left (hA.trans (A.kyFanSum_mono hm)) (norm_nonneg c)
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine (hle c A).antisymm ?_
    have h := hle c⁻¹ (c • A)
    rwa [inv_smul_smul₀ hc, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr hc)] at h

@[simp]
theorem kyFanSum_neg (A : E →ₗ[𝕜] F) (k : ℕ) : (-A).kyFanSum k = A.kyFanSum k := by
  simpa using kyFanSum_smul (-1 : 𝕜) A k

/-- Composing on the left with an isometric isomorphism leaves the Ky Fan sums unchanged. -/
@[simp]
theorem kyFanSum_linearIsometryEquiv_comp (U : F ≃ₗᵢ[𝕜] F') (A : E →ₗ[𝕜] F) (k : ℕ) :
    ((U : F →ₗ[𝕜] F') ∘ₗ A).kyFanSum k = A.kyFanSum k := by
  refine le_antisymm ((kyFanSum_le_iff _).mpr fun m hm u v hu hv ↦ ?_)
    ((kyFanSum_le_iff _).mpr fun m hm u v hu hv ↦ ?_)
  · have h := A.norm_sum_inner_le_kyFanSum (hu.comp_linearIsometryEquiv U.symm) hv
    rw [Fintype.card_fin] at h
    simpa [U.symm.inner_map_eq_flip] using h.trans (A.kyFanSum_mono hm)
  · have h := ((U : F →ₗ[𝕜] F') ∘ₗ A).norm_sum_inner_le_kyFanSum
      (hu.comp_linearIsometryEquiv U) hv
    rw [Fintype.card_fin] at h
    simpa using h.trans (kyFanSum_mono _ hm)

/-- Composing on the right with an isometric isomorphism leaves the Ky Fan sums unchanged. -/
@[simp]
theorem kyFanSum_comp_linearIsometryEquiv (A : E →ₗ[𝕜] F) (V : E' ≃ₗᵢ[𝕜] E) (k : ℕ) :
    (A ∘ₗ (V : E' →ₗ[𝕜] E)).kyFanSum k = A.kyFanSum k := by
  refine le_antisymm ((kyFanSum_le_iff _).mpr fun m hm u v hu hv ↦ ?_)
    ((kyFanSum_le_iff _).mpr fun m hm u v hu hv ↦ ?_)
  · have h := A.norm_sum_inner_le_kyFanSum hu (hv.comp_linearIsometryEquiv V)
    rw [Fintype.card_fin] at h
    simpa using h.trans (A.kyFanSum_mono hm)
  · have h := (A ∘ₗ (V : E' →ₗ[𝕜] E)).norm_sum_inner_le_kyFanSum hu
      (hv.comp_linearIsometryEquiv V.symm)
    rw [Fintype.card_fin] at h
    simpa using h.trans (kyFanSum_mono _ hm)

/-- Extending a map `T : U → W` by zero on `Uᗮ`, then including the image
in the target ambient space, does not change its Ky Fan singular-value sums. -/
@[simp]
theorem kyFanSum_subtype_comp_comp_orthogonalProjectionOnto
    (U : Submodule 𝕜 E) (W : Submodule 𝕜 F)
    (T : U →ₗ[𝕜] W) (k : ℕ) :
    (W.subtype ∘ₗ T ∘ₗ U.orthogonalProjectionOnto.toLinearMap).kyFanSum k =
      T.kyFanSum k := by
  have hU : LinearMap.adjoint U.subtypeₗᵢ.toLinearMap =
      U.orthogonalProjectionOnto.toLinearMap := by
    simpa only [Submodule.subtypeₗᵢ_toLinearMap] using U.adjoint_subtype
  have hcomp :
      W.subtype ∘ₗ T ∘ₗ U.orthogonalProjectionOnto.toLinearMap =
        (W.subtypeₗᵢ.toLinearMap ∘ₗ T) ∘ₗ
          LinearMap.adjoint U.subtypeₗᵢ.toLinearMap := by
    simp only [← hU, Submodule.subtypeₗᵢ_toLinearMap, LinearMap.comp_assoc]
  rw [hcomp]
  simp only [LinearMap.kyFanSum_def,
    LinearMap.singularValues_comp_adjoint_linearIsometry,
    LinearMap.singularValues_linearIsometry_comp]

namespace IsSymmetric

variable {T : E →ₗ[𝕜] E} {n : ℕ}

/-- **Ky Fan's trace inequality**: for a symmetric `T` and an orthonormal family `(wᵢ)` with `k`
members, `∑ᵢ re ⟪T wᵢ, wᵢ⟫` is at most the sum `λ₀ + ⋯ + λₖ₋₁` of the `k` largest eigenvalues
of `T`. -/
theorem sum_re_inner_apply_self_le_sum_eigenvalues (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    {ι : Type*} [Fintype ι] {w : ι → E} (hw : Orthonormal 𝕜 w) :
    ∑ i, RCLike.re ⟪T (w i), w i⟫ ≤
      ∑ j ∈ univ.filter fun j : Fin n ↦ (j : ℕ) < Fintype.card ι, hT.eigenvalues hn j := by
  have hk : Fintype.card ι ≤ n := hn ▸ hw.linearIndependent.fintype_card_le_finrank
  -- `cⱼ` is the weight the family places on the `j`-th eigenvector.
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, c = fun j ↦ ∑ i, ‖⟪hT.eigenvectorBasis hn j, w i⟫‖ ^ 2 :=
    ⟨_, rfl⟩
  have hsum : ∑ i, RCLike.re ⟪T (w i), w i⟫ = ∑ j, hT.eigenvalues hn j * c j := by
    simp_rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn,
      OrthonormalBasis.repr_apply_apply, hc, mul_sum]
    exact sum_comm
  -- Extend eigenvalues and weights by zero to `ℕ` and compare there.
  have hmass : ∑ j ∈ Finset.range n, (if h : j < n then c ⟨j, h⟩ else 0) = Fintype.card ι := by
    rw [← sum_fin_eq_sum_range, hc, hw.sum_sum_sq_norm_inner_eq_card]
  rw [hsum, sum_fin_eq_sum_range]
  calc _ = ∑ j ∈ Finset.range n, (if h : j < n then hT.eigenvalues hn ⟨j, h⟩ else 0) *
        (if h : j < n then c ⟨j, h⟩ else 0) :=
        sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
    _ ≤ ∑ j ∈ Finset.range (Fintype.card ι), if h : j < n then hT.eigenvalues hn ⟨j, h⟩ else 0 :=
        TauCeti.sum_range_mul_le_sum_range_of_sum_eq hk
          (fun j _ hj ↦ by simp only [hj, dite_true, hc]; positivity)
          (fun j hj ↦ by
            have hj : j < n := hj.trans_le hk
            simpa [hj, hc] using
              hw.sum_sq_norm_inner_left_le_one ((hT.eigenvectorBasis hn).orthonormal.1 ⟨j, hj⟩))
          hmass fun j hj ↦ by
            simpa [hj, (by omega : j < n)] using hT.eigenvalues_antitone hn
              (Fin.mk_le_mk.mpr (Nat.le_succ j))
    _ = _ := by
        rw [sum_filter, sum_fin_eq_sum_range]
        refine (sum_congr rfl fun j hj ↦ ?_).trans
          (sum_subset (Finset.range_subset_range.mpr hk) fun j _ hj ↦ by simp_all)
        simp [Finset.mem_range.mp hj]

/-- **Ky Fan's maximum principle**: for a symmetric `T` on an `n`-dimensional space and `k ≤ n`,
the sum `λ₀ + ⋯ + λₖ₋₁` of the `k` largest eigenvalues of `T` is the largest value of
`∑ᵢ re ⟪T wᵢ, wᵢ⟫` over orthonormal families `(wᵢ)` with `k` members. -/
theorem isGreatest_sum_re_inner_apply_self (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {k : ℕ}
    (hk : k ≤ n) :
    IsGreatest {s | ∃ w : Fin k → E, Orthonormal 𝕜 w ∧ ∑ i, RCLike.re ⟪T (w i), w i⟫ = s}
      (∑ j ∈ univ.filter fun j : Fin n ↦ (j : ℕ) < k, hT.eigenvalues hn j) := by
  refine ⟨⟨_, (hT.eigenvectorBasis hn).orthonormal.comp _ (Fin.castLE_injective hk), ?_⟩, ?_⟩
  · rw [← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hk]
    exact sum_congr rfl fun i _ ↦ hT.re_inner_apply_eigenvectorBasis hn _
  · rintro _ ⟨w, hw, rfl⟩
    simpa using hT.sum_re_inner_apply_self_le_sum_eigenvalues hn hw

/-- **Ky Fan's minimum principle**, the lower bound: for a symmetric `T` and an orthonormal family
`(wᵢ)` with `k` members, `∑ᵢ re ⟪T wᵢ, wᵢ⟫` is at least the sum `λₙ₋₁ + ⋯ + λₙ₋ₖ` of the `k`
smallest eigenvalues of `T`. -/
theorem sum_eigenvalues_rev_le_sum_re_inner_apply_self (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) {ι : Type*} [Fintype ι] {w : ι → E} (hw : Orthonormal 𝕜 w) :
    ∑ j ∈ univ.filter fun j : Fin n ↦ (j : ℕ) < Fintype.card ι, hT.eigenvalues hn j.rev ≤
      ∑ i, RCLike.re ⟪T (w i), w i⟫ := by
  simpa [hT.eigenvalues_neg hn] using hT.neg.sum_re_inner_apply_self_le_sum_eigenvalues hn hw

/-- **Ky Fan's minimum principle**: for a symmetric `T` on an `n`-dimensional space and `k ≤ n`,
the sum `λₙ₋₁ + ⋯ + λₙ₋ₖ` of the `k` smallest eigenvalues of `T` is the least value of
`∑ᵢ re ⟪T wᵢ, wᵢ⟫` over orthonormal families `(wᵢ)` with `k` members. -/
theorem isLeast_sum_re_inner_apply_self (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {k : ℕ}
    (hk : k ≤ n) :
    IsLeast {s | ∃ w : Fin k → E, Orthonormal 𝕜 w ∧ ∑ i, RCLike.re ⟪T (w i), w i⟫ = s}
      (∑ j ∈ univ.filter fun j : Fin n ↦ (j : ℕ) < k, hT.eigenvalues hn j.rev) := by
  refine ⟨⟨fun i ↦ hT.eigenvectorBasis hn (Fin.castLE hk i).rev,
    (hT.eigenvectorBasis hn).orthonormal.comp _ (Fin.rev_injective.comp (Fin.castLE_injective hk)),
    ?_⟩, ?_⟩
  · rw [← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hk]
    exact sum_congr rfl fun i _ ↦ hT.re_inner_apply_eigenvectorBasis hn _
  · rintro _ ⟨w, hw, rfl⟩
    simpa using hT.sum_eigenvalues_rev_le_sum_re_inner_apply_self hn hw

/-- **Convexity of the Ky Fan sums of eigenvalues**: for symmetric `S`, `T` and `a, b ≥ 0`, the
sum of the `k` largest eigenvalues of `a • S + b • T` is at most `a` times the sum of the `k`
largest eigenvalues of `S` plus `b` times that of `T`. -/
theorem prefixSum_eigenvalues_smul_add_smul_le {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    TauCeti.prefixSum k (((hS.smul (RCLike.conj_ofReal a)).add
        (hT.smul (RCLike.conj_ofReal b))).eigenvalues hn) ≤
      a * TauCeti.prefixSum k (hS.eigenvalues hn) +
        b * TauCeti.prefixSum k (hT.eigenvalues hn) := by
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (hS.eigenvalues hn),
    ← TauCeti.prefixSum_min k (hT.eigenvalues hn)]
  -- The leading eigenvectors of `a • S + b • T` attain its Ky Fan sum; on the same vectors the
  -- diagonal sums of `S` and `T` are bounded by their Ky Fan sums.
  obtain ⟨⟨w, hw, hsum⟩, -⟩ := ((hS.smul (RCLike.conj_ofReal a)).add
    (hT.smul (RCLike.conj_ofReal b))).isGreatest_sum_re_inner_apply_self hn (min_le_right k n)
  have hle {U : E →ₗ[𝕜] E} (hU : U.IsSymmetric) :
      ∑ i, RCLike.re ⟪U (w i), w i⟫ ≤ TauCeti.prefixSum (min k n) (hU.eigenvalues hn) := by
    simpa only [Fintype.card_fin, TauCeti.prefixSum_def] using
      hU.sum_re_inner_apply_self_le_sum_eigenvalues hn hw
  rw [TauCeti.prefixSum_def, ← hsum]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_smul_left,
    RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hle hS) ha) (mul_le_mul_of_nonneg_left (hle hT) hb)

/-- **Subadditivity of the Ky Fan sums of eigenvalues**: for symmetric `S`, `T`, the sum of the
`k` largest eigenvalues of `S + T` is at most the sum of those of `S` and of `T`. -/
theorem prefixSum_eigenvalues_add_le {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (k : ℕ) :
    TauCeti.prefixSum k ((hS.add hT).eigenvalues hn) ≤
      TauCeti.prefixSum k (hS.eigenvalues hn) + TauCeti.prefixSum k (hT.eigenvalues hn) := by
  have h := hS.prefixSum_eigenvalues_smul_add_smul_le hT hn zero_le_one zero_le_one k
  rwa [eigenvalues_congr (S₁ := ((1 : ℝ) : 𝕜) • S + ((1 : ℝ) : 𝕜) • T) (by simp) _ (hS.add hT),
    one_mul, one_mul] at h

section Lipschitz

open TauCeti
open scoped NNReal

/-- Translating a symmetric operator by a scalar shifts its Ky Fan sum by that scalar
times the number of summands. -/
theorem prefixSum_eigenvalues_add_smul_id (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (t : ℝ) (k : ℕ) :
    prefixSum k ((hT.add (IsSymmetric.id.smul (RCLike.conj_ofReal t))).eigenvalues hn) =
      prefixSum k (hT.eigenvalues hn) + (min k n : ℕ) * t := by
  rw [hT.eigenvalues_add_smul_id hn t, prefixSum_add]
  congr 1
  rw [← prefixSum_min, prefixSum_eq_sum_castLE (min_le_right _ _)]
  simp

/-- Summing Weyl's bound gives a perturbation estimate for the largest `k` eigenvalues
of a symmetric operator, counting the entire spectrum when `k ≥ n`. -/
theorem abs_prefixSum_eigenvalues_sub_le_min_mul_opNorm {S : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) (k : ℕ) :
    |prefixSum k (hT.eigenvalues hn) - prefixSum k (hS.eigenvalues hn)| ≤
      (min k n : ℕ) * ‖LinearMap.toContinuousLinearMap (T - S)‖ := by
  rw [← prefixSum_sub, ← prefixSum_min, prefixSum_eq_sum_castLE (min_le_right _ _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Pi.sub_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      hT.abs_eigenvalues_sub_le_opNorm hS hn (Fin.castLE (min_le_right k n) i)

/-- The Ky Fan sum of eigenvalues is Lipschitz in operator norm on symmetric operators. -/
theorem lipschitzWith_prefixSum_eigenvalues (hn : finrank 𝕜 E = n) (k : ℕ) :
    LipschitzWith (min k n : ℕ) (fun T : {T : E →L[𝕜] E // T.toLinearMap.IsSymmetric} ↦
      prefixSum k (T.property.eigenvalues hn)) := by
  refine LipschitzWith.of_dist_le_mul fun T S ↦ ?_
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, NNReal.coe_natCast]
  simpa only [map_sub, LinearMap.toContinuousLinearMap_coe] using
    T.property.abs_prefixSum_eigenvalues_sub_le_min_mul_opNorm S.property hn k

/-- The optimal Lipschitz constant of the Ky Fan sum is the number of summands,
including on the zero space. -/
theorem lipschitzWith_prefixSum_eigenvalues_iff (hn : finrank 𝕜 E = n) (k : ℕ) {K : ℝ≥0} :
    LipschitzWith K (fun T : {T : E →L[𝕜] E // T.toLinearMap.IsSymmetric} ↦
      prefixSum k (T.property.eigenvalues hn)) ↔ (min k n : ℕ) ≤ K := by
  refine ⟨fun h ↦ ?_, (lipschitzWith_prefixSum_eigenvalues hn k).weaken⟩
  have h₀ : (0 : E →ₗ[𝕜] E).IsSymmetric := IsSymmetric.zero
  have shift := h₀.prefixSum_eigenvalues_add_smul_id hn 1 k
  rw [eigenvalues_congr (S₁ := 0 + ((1 : ℝ) : 𝕜) • LinearMap.id) (by simp) _ IsSymmetric.id,
    mul_one] at shift
  have bound : dist (prefixSum k (IsSymmetric.id.eigenvalues hn))
      (prefixSum k (h₀.eigenvalues hn)) ≤ K * dist (ContinuousLinearMap.id 𝕜 E) 0 :=
    h.dist_le_mul ⟨ContinuousLinearMap.id 𝕜 E, IsSymmetric.id⟩ ⟨0, h₀⟩
  rw [Real.dist_eq, dist_zero_right, shift, add_sub_cancel_left, Nat.abs_cast] at bound
  rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
  exact bound.trans (mul_le_of_le_one_right K.coe_nonneg ContinuousLinearMap.norm_id_le)

end Lipschitz

/-- The eigenvalues of a sum add up: `∑ᵢ λᵢ(T + S) = ∑ᵢ λᵢ(T) + ∑ᵢ λᵢ(S)`. -/
theorem sum_eigenvalues_add {S : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) :
    ∑ i, (hT.add hS).eigenvalues hn i = ∑ i, hT.eigenvalues hn i + ∑ i, hS.eigenvalues hn i := by
  rw [← (hT.add hS).re_trace_eq_sum_eigenvalues hn, ← hT.re_trace_eq_sum_eigenvalues hn,
    ← hS.re_trace_eq_sum_eigenvalues hn, map_add, map_add]

end IsSymmetric

end LinearMap
