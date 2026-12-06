/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.MeanInequalities

/-!
# The volume of a family close to a low-dimensional subspace

For a family `h₀, …, h_(k-1)` in a real inner product space, the product of the norms of its
Gram–Schmidt vectors `∏ ‖gramSchmidt ℝ h i‖` is the `k`-dimensional volume of the parallelepiped
spanned by the family. If every `h i` has norm at most `a` and lies within distance `b` of a
subspace `W` of rank at most `m ≤ k`, then

`∏ ‖gramSchmidt ℝ h i‖ ^ 2 ≤ (k / m) ^ m (k / (k - m)) ^ (k - m) a ^ (2 m) b ^ (2 (k - m))`.

So a family that is almost contained in an `m`-dimensional subspace has small volume, with the
distance `b` entering only to the power `k - m`.

The proof works in the span `Y` of the family, of dimension `k` when the volume is nonzero. The
volume is the absolute determinant of the family in any orthonormal basis of `Y`. Choose one whose
first `k - m` vectors are orthogonal to `W`, possible since the vectors of `Y` orthogonal to `W`
form a subspace of dimension at least `k - m`. Hadamard's inequality bounds the determinant by the
product of the Euclidean norms of the rows of the coordinate matrix. The arithmetic–geometric mean
inequality bounds the products over the first `k - m` rows and the last `m` rows separately: the
first rows measure the components orthogonal to `W`, of total squared norm at most `k b ^ 2`, and
all the rows together have total squared norm at most `k a ^ 2`.

This is the lemma behind the product inequality of DeVore, Petrova and Wojtaszczyk for the weak
greedy algorithm.

## Main results

* `InnerProductSpace.sum_inner_sq_le_infDist_sq`: Bessel's inequality relative to a subspace `W`,
  the squared coordinates of `x` along an orthonormal family in `Wᗮ` sum to at most
  `infDist x W ^ 2`.
* `InnerProductSpace.exists_orthonormalBasis_inl_mem_orthogonal`: a subspace of dimension `l + m`
  has an orthonormal basis whose first `l` vectors are orthogonal to a given subspace of dimension
  at most `m`.
* `InnerProductSpace.prod_norm_gramSchmidt_sq_le_prod_sum_norm_inner_sq`: Hadamard's inequality
  for the columns of the coordinate matrix, `∏ ‖gramSchmidt 𝕜 h i‖ ^ 2 ≤ ∏ x, ∑ i, ‖⟪B x, h i⟫‖ ^ 2`
  for an orthonormal basis `B` of an `n`-dimensional space over `ℝ` or `ℂ`.
* `InnerProductSpace.prod_norm_gramSchmidt_sq_le`: the volume bound above.

## References

* R. DeVore, G. Petrova and P. Wojtaszczyk, *Greedy algorithms for reduced bases in Banach
  spaces*, Constructive Approximation 37 (2013), 455–466, the lemma on lower triangular matrices.
* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), proof of Theorem 8.3, p. 138.
-/

public section

open Metric Module Set Submodule
open scoped RealInnerProductSpace

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum of the squared coordinates of `x` along an orthonormal family whose vectors are
orthogonal to `W` is at most the squared distance from `x` to `W`. -/
theorem sum_inner_sq_le_infDist_sq {ι : Type*} (s : Finset ι) {u : ι → E}
    (hu : Orthonormal ℝ u) {W : Submodule ℝ E} (huW : ∀ j, u j ∈ Wᗮ) (x : E) :
    ∑ j ∈ s, ⟪u j, x⟫ ^ 2 ≤ infDist x W ^ 2 := by
  have hS : 0 ≤ ∑ j ∈ s, ⟪u j, x⟫ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sq_sqrt hS]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_infDist ⟨0, W.zero_mem⟩).2 fun w hw ↦ ?_) 2
  rw [dist_eq_norm, Real.sqrt_le_left (norm_nonneg _)]
  have hx : ∀ j, ⟪u j, x⟫ = ⟪u j, x - w⟫ := fun j ↦ by
    rw [inner_sub_right, inner_left_of_mem_orthogonal hw (huW j), sub_zero]
  simpa [hx] using hu.sum_inner_products_le (s := s) (x - w)

/-- A subspace `Y` of dimension `l + m` has an orthonormal basis, indexed by `Fin l ⊕ Fin m`, whose
first `l` vectors are orthogonal to a given subspace `W` of dimension at most `m`: the vectors of
`Y` orthogonal to `W` form the kernel of the orthogonal projection of `Y` to `W`, of dimension at
least `l`. -/
theorem exists_orthonormalBasis_inl_mem_orthogonal {Y W : Submodule ℝ E}
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ W] {l m : ℕ} (hY : finrank ℝ Y = l + m)
    (hW : finrank ℝ W ≤ m) :
    ∃ B : OrthonormalBasis (Fin l ⊕ Fin m) ℝ Y, ∀ j, ((B (Sum.inl j) : Y) : E) ∈ Wᗮ := by
  let T : Submodule ℝ Y := LinearMap.ker ((W.orthogonalProjectionOnto : E →ₗ[ℝ] W) ∘ₗ Y.subtype)
  have hT : l ≤ finrank ℝ T := by
    have h1 : _ + finrank ℝ T = _ := LinearMap.finrank_range_add_finrank_ker
      ((W.orthogonalProjectionOnto : E →ₗ[ℝ] W) ∘ₗ Y.subtype)
    have h2 := Submodule.finrank_le
      (LinearMap.range ((W.orthogonalProjectionOnto : E →ₗ[ℝ] W) ∘ₗ Y.subtype))
    omega
  have hTW (y : T) : ((y : Y) : E) ∈ Wᗮ := by
    have hy : (W.orthogonalProjectionOnto : E →ₗ[ℝ] W) ((y : Y) : E) = 0 :=
      LinearMap.mem_ker.1 y.prop
    simpa using hy
  -- Extend `l` orthonormal vectors of `T` to an orthonormal basis of `Y`.
  let e := stdOrthonormalBasis ℝ T
  let u : Fin l → Y := fun j ↦ (e (Fin.castLE hT j) : Y)
  have hu : Orthonormal ℝ u :=
    (e.orthonormal.comp _ (Fin.castLE_injective hT)).comp_linearIsometry T.subtypeₗᵢ
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin l ⊕ Fin m) (by rw [hY, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
    (v := Sum.elim u 0) (s := range Sum.inl) (by
      rw [orthonormal_iff_ite]
      rintro ⟨_, j, rfl⟩ ⟨_, j', rfl⟩
      simpa [Subtype.ext_iff] using orthonormal_iff_ite.1 hu j j')
  refine ⟨B, fun j ↦ ?_⟩
  rw [hB _ (mem_range_self j)]
  exact hTW _

/-- **Hadamard's inequality for the columns of a Gram–Schmidt volume.** For `n` vectors `h i` in
an `n`-dimensional inner product space and any orthonormal basis `B`, the squared volume
`∏ ‖gramSchmidt 𝕜 h i‖ ^ 2` is at most the product over the basis vectors `B x` of the sums
`∑ i, ‖⟪B x, h i⟫‖ ^ 2` of the squared coordinates of the family along `B x`. -/
theorem prod_norm_gramSchmidt_sq_le_prod_sum_norm_inner_sq {𝕜 F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι] {n : ℕ} (hF : finrank 𝕜 F = n)
    (B : OrthonormalBasis ι 𝕜 F) (h : Fin n → F) :
    ∏ i, ‖gramSchmidt 𝕜 h i‖ ^ 2 ≤ ∏ x, ∑ i, ‖inner 𝕜 (B x) (h i)‖ ^ 2 := by
  classical
  have : FiniteDimensional 𝕜 F := Module.Finite.of_basis B.toBasis
  -- The coordinate matrix of the family in `B`, with columns reindexed by `ι`.
  let ε : ι ≃ Fin n := Fintype.equivFinOfCardEq ((finrank_eq_card_basis B.toBasis).symm.trans hF)
  let A := B.toBasis.toMatrix (h ∘ ε)
  have hrow (x : ι) : ‖WithLp.toLp 2 (A x)‖ ^ 2 = ∑ i, ‖inner 𝕜 (B x) (h i)‖ ^ 2 := by
    simp only [A, EuclideanSpace.norm_eq, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      Function.comp_apply]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact ε.sum_comp fun i ↦ ‖inner 𝕜 (B x) (h i)‖ ^ 2
  -- The volume is the norm of the determinant of `A`, which Hadamard's inequality bounds.
  have hdet : ∏ i, ‖gramSchmidt 𝕜 h i‖ ≤ ∏ x, ‖WithLp.toLp 2 (A x)‖ := by
    have hG := (gramSchmidtOrthonormalBasis_det_eq_prod_norm (by simpa using hF) h).symm
    have h2 := OrthonormalBasis.norm_det_eq (gramSchmidtOrthonormalBasis (by simpa using hF) h)
      (B.reindex ε) h
    rw [OrthonormalBasis.reindex_toBasis, Module.Basis.det_reindex, ← hG,
      Module.Basis.det_apply, norm_prod] at h2
    simp only [RCLike.norm_ofReal, abs_norm] at h2
    exact h2.le.trans (Matrix.norm_det_le_prod_norm_toLp _)
  calc ∏ i, ‖gramSchmidt 𝕜 h i‖ ^ 2 = (∏ i, ‖gramSchmidt 𝕜 h i‖) ^ 2 := Finset.prod_pow _ _ _
    _ ≤ (∏ x, ‖WithLp.toLp 2 (A x)‖) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hdet 2
    _ = ∏ x, ∑ i, ‖inner 𝕜 (B x) (h i)‖ ^ 2 := by simp only [← Finset.prod_pow, hrow]

/-- A family of `l + m` vectors with no vanishing Gram–Schmidt vector has an orthonormal basis `B`
of its span whose first `l` vectors are orthogonal to a subspace `W` of dimension at most `m`, and
its squared volume is at most the product of its coordinate sums `∑ i, ⟪B x, h i⟫ ^ 2`. -/
private theorem exists_orthonormalBasis_prod_norm_gramSchmidt_sq_le {l m : ℕ}
    {h : Fin (l + m) → E} (h0 : ∀ i, gramSchmidt ℝ h i ≠ 0) {W : Submodule ℝ E}
    [FiniteDimensional ℝ W] (hW : finrank ℝ W ≤ m) :
    ∃ B : OrthonormalBasis (Fin l ⊕ Fin m) ℝ (span ℝ (range h)),
      (∀ j, ((B (Sum.inl j) : span ℝ (range h)) : E) ∈ Wᗮ) ∧
        ∏ i, ‖gramSchmidt ℝ h i‖ ^ 2 ≤ ∏ x, ∑ i, ⟪(B x : E), h i⟫ ^ 2 := by
  -- The span `Y` of the family has dimension `l + m`.
  have hY : finrank ℝ (span ℝ (range h)) = l + m := by
    rw [← span_gramSchmidt ℝ h, finrank_span_eq_card
      (linearIndependent_of_ne_zero_of_inner_eq_zero h0 (gramSchmidt_pairwise_orthogonal ℝ h)),
      Fintype.card_fin]
  set Y := span ℝ (range h)
  have : FiniteDimensional ℝ Y := FiniteDimensional.span_of_finite ℝ (finite_range h)
  -- The family read in `Y` has the same Gram–Schmidt norms.
  let h' : Fin (l + m) → Y := fun i ↦ ⟨h i, subset_span (mem_range_self i)⟩
  have hgs (i : Fin (l + m)) : ‖gramSchmidt ℝ h' i‖ = ‖gramSchmidt ℝ h i‖ := by
    have hcomp : Y.subtypeₗᵢ ∘ h' = h := rfl
    rw [← LinearIsometry.norm_map Y.subtypeₗᵢ, LinearIsometry.map_gramSchmidt, hcomp]
  have hh' (i : Fin (l + m)) : (h' i : E) = h i := rfl
  obtain ⟨B, hBW⟩ := exists_orthonormalBasis_inl_mem_orthogonal hY hW
  refine ⟨B, hBW, ?_⟩
  have hvol := prod_norm_gramSchmidt_sq_le_prod_sum_norm_inner_sq hY B h'
  simpa only [hgs, Submodule.coe_inner, hh', Real.norm_eq_abs, sq_abs] using hvol

/-- If the squared coordinates of each of `k` vectors `h i` along `p` vectors `u j` sum to at
most `c`, then by the arithmetic–geometric mean inequality the product over `j` of the coordinate
sums `∑ i, ⟪u j, h i⟫ ^ 2` is at most `(k c / p) ^ p`. -/
private theorem prod_sum_inner_sq_le {p k : ℕ} (u : Fin p → E) (h : Fin k → E) {c : ℝ}
    (hc : ∀ i, ∑ j, ⟪u j, h i⟫ ^ 2 ≤ c) :
    ∏ j, ∑ i, ⟪u j, h i⟫ ^ 2 ≤ (k * c / p) ^ p := by
  refine (Real.prod_le_sum_div_card_pow _ _ fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans ?_
  rw [Finset.card_fin]
  gcongr
  rw [Finset.sum_comm]
  exact (Finset.sum_le_card_nsmul _ _ c fun i _ ↦ hc i).trans_eq (by simp)

/-- **The volume of a family close to a low-dimensional subspace.** If each of the `k` vectors
`h i` has norm at most `a` and lies within distance `b` of a subspace `W` of rank at most `m ≤ k`,
then the squared volume `∏ ‖gramSchmidt ℝ h i‖ ^ 2` of the family is at most
`(k / m) ^ m (k / (k - m)) ^ (k - m) a ^ (2 m) b ^ (2 (k - m))`. -/
theorem prod_norm_gramSchmidt_sq_le {k m : ℕ} (hmk : m ≤ k) (h : Fin k → E)
    {W : Submodule ℝ E} (hW : Module.rank ℝ W ≤ m) {a b : ℝ} (ha : ∀ i, ‖h i‖ ≤ a)
    (hb : ∀ i, infDist (h i) W ≤ b) :
    ∏ i, ‖gramSchmidt ℝ h i‖ ^ 2 ≤
      ((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m) * a ^ (2 * m) * b ^ (2 * (k - m)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hmk
  rw [Nat.add_sub_cancel, show ((l + m : ℕ) : ℝ) - m = l by push_cast; ring]
  -- A zero Gram–Schmidt vector makes the volume vanish.
  by_cases h0 : ∃ i, gramSchmidt ℝ h i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), pow_mul, pow_mul]
    positivity
  push Not at h0
  have : FiniteDimensional ℝ W :=
    Module.rank_lt_aleph0_iff.1 (hW.trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨B, hBW, hvol⟩ :=
    exists_orthonormalBasis_prod_norm_gramSchmidt_sq_le h0 (finrank_le_of_rank_le hW)
  rw [Fintype.prod_sum_type] at hvol
  have hS (x) : 0 ≤ ∑ i, ⟪(B x : E), h i⟫ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- The first `l` coordinate sums, along vectors orthogonal to `W`, add up to at most
  -- `(l + m) b ^ 2`, and the last `m` to at most `(l + m) a ^ 2`; the arithmetic–geometric mean
  -- inequality bounds their products.
  have hl : ∏ j : Fin l, ∑ i, ⟪(B (Sum.inl j) : E), h i⟫ ^ 2 ≤ ((l + m) * b ^ 2 / l) ^ l := by
    simpa using prod_sum_inner_sq_le (fun j ↦ (B (Sum.inl j) : E)) h fun i ↦
      (sum_inner_sq_le_infDist_sq _ ((B.orthonormal.comp _ Sum.inl_injective
        ).comp_linearIsometry (span ℝ (range h)).subtypeₗᵢ) hBW (h i)).trans
        (pow_le_pow_left₀ infDist_nonneg (hb i) 2)
  have hm : ∏ j : Fin m, ∑ i, ⟪(B (Sum.inr j) : E), h i⟫ ^ 2 ≤ ((l + m) * a ^ 2 / m) ^ m := by
    have hc (i) : ∑ j, ⟪(B (Sum.inr j) : E), h i⟫ ^ 2 ≤ a ^ 2 := by
      have := ((B.orthonormal.comp _ Sum.inr_injective).comp_linearIsometry
        (span ℝ (range h)).subtypeₗᵢ).sum_inner_products_le (s := Finset.univ) (h i)
      simp only [Real.norm_eq_abs, sq_abs] at this
      exact this.trans (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2)
    simpa using prod_sum_inner_sq_le (fun j ↦ (B (Sum.inr j) : E)) h hc
  refine (hvol.trans (mul_le_mul hl hm (Finset.prod_nonneg fun _ _ ↦ hS _)
    (by positivity))).trans_eq ?_
  push_cast
  simp only [mul_div_right_comm _ (_ ^ 2), mul_pow, ← pow_mul]
  ring

end InnerProductSpace
