/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.LinearAlgebra.BilinearMap.Sum

/-!
# Expansions and contractions against orthonormal families and bases

Finite sums over orthonormal families and bases recover linear maps from their matrix coefficients
and contract tensors in orthonormal frames, for instance when tracing the Ricci tensor to scalar
curvature:

* `Orthonormal.sum_sum_inner_smul`: contracting a double sum over an orthonormal family against
  `⟪v j, v i⟫` leaves its diagonal, `∑ i ∈ s, ∑ j ∈ s, ⟪v j, v i⟫ • X i j = ∑ i ∈ s, X i i`.
* `OrthonormalBasis.sum_apply_mul_inner`: a linear functional `ℓ` satisfies
  `∑ i, ℓ (b i) * ⟪b i, a⟫ = ℓ a`, the expansion of `a` in `b` pushed through `ℓ`.
* `OrthonormalBasis.sum_apply_eq_sum_mul_sum_inner`: applying a linear functional to a sum
  of vectors contracts its basis coefficients with the sums of their coordinates.
* `OrthonormalBasis.sum_apply_eq_neg_sum_mul_inner_of_skew`: contraction of a family of
  skew-adjoint operators against a bilinear form uses
  `⟪u, K i v⟫ = -⟪K i u, v⟫`. In matrix coordinates this is negative conjugate transposition.
* `OrthonormalBasis.sum_apply_mul_inner_starProjection`: replacing `⟪b i, a⟫` by
  `⟪P (b i), a⟫` in this expansion, for the orthogonal projection `P` onto a subspace `K`, while
  keeping the coefficients `ℓ (b i)`, gives `ℓ (P a)`.
* `OrthonormalBasis.sum_apply_mul_inner_sub_sum_apply_mul_inner_starProjection`: for the projection
  `P` onto `(𝕜 ∙ ν)ᗮ`, the resulting sum is tangential, and subtracting it from the original sum
  gives `ℓ (ν / ‖ν‖²) * ⟪ν, a⟫`, the part of `ℓ a` along `ν`.
* `OrthonormalBasis.inner_eq_sum_repr`: the inner product in coordinates,
  `⟪x, y⟫ = ∑ i, conj (b.repr x i) * b.repr y i`.
* `OrthonormalBasis.norm_le_sum_norm_inner`: the norm of a vector is at most the sum of the norms
  of its coordinates, `‖x‖ ≤ ∑ i, ‖⟪b i, x⟫‖`.
* `OrthonormalBasis.inner_sum_inner_smul`: expanding two vectors in `b` and reassembling along an
  orthonormal family `e` preserves their inner product,
  `⟪∑ i, ⟪b i, x⟫ • e i, ∑ i, ⟪b i, y⟫ • e i⟫ = ⟪x, y⟫`.
* `OrthonormalBasis.real_sum_inner_mul_inner`: Parseval's identity over `ℝ` with both inner
  products taken against the basis vector on the right, `∑ i, ⟪x, b i⟫ ⟪y, b i⟫ = ⟪x, y⟫`.
* `OrthonormalBasis.real_inner_fin_two`: in a real plane with orthonormal basis `b`,
  `⟪x, y⟫ = ⟪x, b₀⟫ ⟪y, b₀⟫ + ⟪x, b₁⟫ ⟪y, b₁⟫`.
* `OrthonormalBasis.sum_erase_norm_repr_sq_eq`: Parseval with one coordinate removed,
  `∑ j ≠ i₀, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 - ‖b.repr x i₀‖ ^ 2`.
* `OrthonormalBasis.sum_norm_sq_apply_eq_sum_norm_sq_starProjection`: for an operator `T` mapping a
  subspace `W` to itself, with adjoint `S`, and an orthonormal basis `b` of `W`,
  `∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ‖P (S (b i))‖ ^ 2` for the orthogonal projection `P` onto `W`.
* `OrthonormalBasis.apply_apply_eq_sum`: a bilinear map `B` with values in a module satisfies
  `B x y = ∑ i, ∑ j, (⟪u i, x⟫ * ⟪v j, y⟫) • B (u i) (v j)` in a pair of orthonormal bases.
* `OrthonormalBasis.sum_sum_smul_apply_apply`: the same sum over orthonormal bases of two subspaces
  is the value of `B` at the orthogonal projections of `x` and `y`.
* `OrthonormalBasis.sum_apply_mul_inner_mul_inner`: a scalar-valued bilinear map `B` satisfies
  `∑ i, ∑ j, B (u i) (v j) * ⟪u i, x⟫ * ⟪v j, y⟫ = B x y` in a pair of orthonormal bases.
* `OrthonormalBasis.bilin_eq_inner_mul_sum_add_sum_sum_inner_starProjection`: the same expansion
  of `B g w`, with `g` split along `ν` and the projections onto `(𝕜 ∙ ν)ᗮ` of the vectors of the
  first basis.
* `OrthonormalBasis.sum_inner_smul_rankOne`: an operator is the sum of its matrix coefficients
  times the corresponding rank-one operators.
* `OrthonormalBasis.sum_sum_inner_mul_inner_mul_inner`: the two-basis expansion
  `⟪x, T y⟫ = ∑ᵢ ∑ⱼ ⟪x, uᵢ⟫ ⟪uᵢ, T vⱼ⟫ ⟪vⱼ, y⟫`.

## Provenance

`OrthonormalBasis.sum_sum_smul_apply_apply` is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne, declaration
`sum_sum_evalL_mul_inner`, stated there for continuous bilinear forms on a real Hilbert space.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace Orthonormal

/-- Contracting a double sum over an orthonormal family against `⟪v j, v i⟫` leaves its diagonal:
`∑ i ∈ s, ∑ j ∈ s, ⟪v j, v i⟫ • X i j = ∑ i ∈ s, X i i`. -/
theorem sum_sum_inner_smul {𝕜 E ι M : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [AddCommMonoid M] [MulActionWithZero 𝕜 M]
    {v : ι → E} (hv : Orthonormal 𝕜 v) {s : Finset ι} (X : ι → ι → M) :
    ∑ i ∈ s, ∑ j ∈ s, ⟪v j, v i⟫_𝕜 • X i j = ∑ i ∈ s, X i i := by
  classical
  simp [orthonormal_iff_ite.mp hv]

end Orthonormal

namespace OrthonormalBasis

section SingleBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- A linear functional is recovered from its values on an orthonormal basis:
`∑ i, ℓ (b i) * ⟪b i, a⟫ = ℓ a`. -/
theorem sum_apply_mul_inner {F : Type*} [FunLike F E 𝕜] [LinearMapClass F 𝕜 E 𝕜]
    (b : OrthonormalBasis ι 𝕜 E) (ℓ : F) (a : E) : ∑ i, ℓ (b i) * ⟪b i, a⟫_𝕜 = ℓ a := by
  conv_rhs => rw [← b.sum_repr' a]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Applying a linear functional to a sum of vectors contracts its basis coefficients
with the sum of the vectors' coordinates. -/
theorem sum_apply_eq_sum_mul_sum_inner {κ F : Type*} [Fintype κ]
    [FunLike F E 𝕜] [LinearMapClass F 𝕜 E 𝕜]
    (b : OrthonormalBasis ι 𝕜 E) (L : F) (v : κ → E) :
    (∑ i, L (v i)) = ∑ j, L (b j) * ∑ i, ⟪b j, v i⟫_𝕜 := by
  rw [← map_sum, ← b.sum_apply_mul_inner L]
  simp only [inner_sum]

/-- **A linear functional at a projection.** Replacing `⟪b i, a⟫` by `⟪P (b i), a⟫` in the
expansion `∑ i, ℓ (b i) * ⟪b i, a⟫ = ℓ a`, where `P` is the orthogonal projection onto a subspace
`K`, and keeping the coefficients `ℓ (b i)` gives `ℓ (P a)`. -/
theorem sum_apply_mul_inner_starProjection {F : Type*} [FunLike F E 𝕜] [LinearMapClass F 𝕜 E 𝕜]
    (b : OrthonormalBasis ι 𝕜 E) (ℓ : F) (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (a : E) :
    ∑ i, ℓ (b i) * ⟪K.starProjection (b i), a⟫_𝕜 = ℓ (K.starProjection a) := by
  simp only [Submodule.inner_starProjection_left_eq_right, b.sum_apply_mul_inner]

/-- **The normal part of a linear functional.** Replacing `⟪b i, a⟫` by `⟪P (b i), a⟫` in the
expansion `∑ i, ℓ (b i) * ⟪b i, a⟫ = ℓ a`, where `P` is the orthogonal projection onto
`(𝕜 ∙ ν)ᗮ`, and keeping the coefficients `ℓ (b i)` gives a tangential sum. Subtracting it from the
original sum gives `ℓ (ν / ‖ν‖²) * ⟪ν, a⟫`, the value of `ℓ` at the projection of `a` onto
`𝕜 ∙ ν`. -/
theorem sum_apply_mul_inner_sub_sum_apply_mul_inner_starProjection {F : Type*} [FunLike F E 𝕜]
    [LinearMapClass F 𝕜 E 𝕜] (b : OrthonormalBasis ι 𝕜 E) (ℓ : F) (ν a : E) :
    ∑ i, ℓ (b i) * ⟪b i, a⟫_𝕜 - ∑ i, ℓ (b i) * ⟪(𝕜 ∙ ν)ᗮ.starProjection (b i), a⟫_𝕜 =
      ℓ (((‖ν‖ : 𝕜) ^ 2)⁻¹ • ν) * ⟪ν, a⟫_𝕜 := by
  -- The two sums are `ℓ a` and `ℓ (P a)`, and `a - P a` is the projection of `a` onto `𝕜 ∙ ν`.
  rw [b.sum_apply_mul_inner, b.sum_apply_mul_inner_starProjection, ← map_sub,
    Submodule.starProjection_orthogonal_val (K := 𝕜 ∙ ν), sub_sub_cancel,
    TauCeti.apply_starProjection_singleton, smul_eq_mul, mul_comm]

/-- The inner product in the coordinates of an orthonormal basis:
`⟪x, y⟫ = ∑ i, conj (b.repr x i) * b.repr y i`. -/
theorem inner_eq_sum_repr (b : OrthonormalBasis ι 𝕜 E) (x y : E) :
    ⟪x, y⟫_𝕜 = ∑ i, conj (b.repr x i) * b.repr y i := by
  simp [← b.sum_inner_mul_inner x y, b.repr_apply_apply]

/-- Expanding two vectors in an orthonormal basis `b` and reassembling their coordinates along an
orthonormal family `e` preserves their inner product. -/
theorem inner_sum_inner_smul {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) {e : ι → F} (he : Orthonormal 𝕜 e) (x y : E) :
    ⟪∑ i, ⟪b i, x⟫_𝕜 • e i, ∑ i, ⟪b i, y⟫_𝕜 • e i⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  simp_rw [he.inner_sum, inner_conj_symm, b.sum_inner_mul_inner]

/-- Parseval's identity with one coordinate removed: the squared norms of the coordinates
of `x` in an orthonormal basis `b` sum to `‖x‖ ^ 2 - ‖b.repr x i₀‖ ^ 2` over the indices
other than `i₀`. -/
theorem sum_erase_norm_repr_sq_eq [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (x : E) (i₀ : ι) :
    (∑ j ∈ Finset.univ.erase i₀, ‖b.repr x j‖ ^ 2) = ‖x‖ ^ 2 - ‖b.repr x i₀‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [← b.repr_apply_apply, add_sub_cancel_left]

/-- The norm of a vector is at most the sum of the norms of its coordinates in an orthonormal
basis: `‖x‖ ≤ ∑ i, ‖⟪b i, x⟫‖`. -/
theorem norm_le_sum_norm_inner (b : OrthonormalBasis ι 𝕜 E) (x : E) :
    ‖x‖ ≤ ∑ i, ‖⟪b i, x⟫_𝕜‖ := by
  conv_lhs => rw [← b.sum_repr' x]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_smul, b.orthonormal.1 i, mul_one]

/-- For an operator `T` mapping `W` to itself, with adjoint `S`, the Hilbert-Schmidt norm of `T` on
`W` is that of the compression of `S` to `W`. -/
theorem sum_norm_sq_apply_eq_sum_norm_sq_starProjection
    {W : Submodule 𝕜 E} [W.HasOrthogonalProjection] (b : OrthonormalBasis ι 𝕜 W)
    {T S : E →ₗ[𝕜] E} (hTS : ∀ x y, ⟪T x, y⟫_𝕜 = ⟪x, S y⟫_𝕜) (hT : ∀ x ∈ W, T x ∈ W) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ‖W.starProjection (S (b i))‖ ^ 2 := by
  have h1 (i) : ‖T (b i)‖ ^ 2 = ∑ j, ‖⟪T (b i), (b j : E)⟫_𝕜‖ ^ 2 :=
    (b.sum_sq_norm_inner_left ⟨T (b i), hT _ (b i).property⟩).symm
  have h2 (j) : ‖W.starProjection (S (b j))‖ ^ 2 = ∑ i, ‖⟪(b i : E), S (b j)⟫_𝕜‖ ^ 2 := by
    refine (b.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (S (b j)))).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp only [h1, h2, hTS]
  exact Finset.sum_comm

end SingleBasis

/-- Contracting a family of skew-adjoint operators against a bilinear form uses
`⟪b j, K i c⟫ = -⟪K i (b j), c⟫`. In matrix coordinates skew-adjointness identifies
each operator matrix with its negative conjugate transpose. -/
theorem sum_apply_eq_neg_sum_mul_inner_of_skew {𝕜 : Type*} [RCLike 𝕜]
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (K : ι → E →ₗ[𝕜] E)
    (hK : ∀ i u v, ⟪K i u, v⟫_𝕜 = -⟪u, K i v⟫_𝕜) (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (c : E) :
    (∑ i, B (K i c) (b i)) = -(∑ i, ∑ j, B (b j) (b i) * ⟪K i (b j), c⟫_𝕜) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := b.sum_apply_mul_inner (B.flip (b i)) (K i c)
  simp only [LinearMap.flip_apply] at h
  rw [← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hK i (b j) c, mul_neg, neg_neg]

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Parseval's identity over `ℝ` with both inner products taken against the basis vector on the
right: `∑ i, ⟪x, b i⟫ ⟪y, b i⟫ = ⟪x, y⟫`. -/
theorem real_sum_inner_mul_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (x y : V) :
    ∑ i, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← b.sum_inner_mul_inner x y]
  simp_rw [real_inner_comm y]

/-- The real inner product in the two coordinates of an orthonormal basis `b` of a plane:
`⟪x, y⟫ = ⟪x, b₀⟫ ⟪y, b₀⟫ + ⟪x, b₁⟫ ⟪y, b₁⟫`. -/
theorem real_inner_fin_two (b : OrthonormalBasis (Fin 2) ℝ V) (x y : V) :
    ⟪x, y⟫_ℝ = ⟪x, b 0⟫_ℝ * ⟪y, b 0⟫_ℝ + ⟪x, b 1⟫_ℝ * ⟪y, b 1⟫_ℝ := by
  rw [← b.real_sum_inner_mul_inner, Fin.sum_univ_two]

end Real

section TwoBases

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι] [Fintype κ]

section Module

variable {G : Type*} [AddCommMonoid G] [Module 𝕜 G]

/-- A bilinear map in the coordinates of two orthonormal bases. -/
theorem apply_apply_eq_sum (u : OrthonormalBasis ι 𝕜 E) (v : OrthonormalBasis κ 𝕜 F)
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (x : E) (y : F) :
    B x y = ∑ i, ∑ j, (⟪u i, x⟫_𝕜 * ⟪v j, y⟫_𝕜) • B (u i) (v j) := by
  conv_lhs => rw [← u.sum_repr' x, ← v.sum_repr' y]
  simpa only [mul_smul] using B.apply_sum_smul_sum_smul Finset.univ Finset.univ _ u _ v

/-- For orthonormal bases of two subspaces, the sum of the values of a bilinear map on the basis
vectors, weighted by the coordinates of `x` and `y`, is its value at the orthogonal projections of
`x` and `y`. -/
theorem sum_sum_smul_apply_apply {U : Submodule 𝕜 E} {V : Submodule 𝕜 F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (u : OrthonormalBasis ι 𝕜 U)
    (v : OrthonormalBasis κ 𝕜 V) (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (x : E) (y : F) :
    ∑ i, ∑ j, (⟪(u i : E), x⟫_𝕜 * ⟪(v j : F), y⟫_𝕜) • B (u i) (v j) =
      B (U.starProjection x) (V.starProjection y) := by
  simpa using (u.apply_apply_eq_sum v (B.compl₁₂ U.subtype V.subtype)
    (U.orthogonalProjectionOnto x) (V.orthogonalProjectionOnto y)).symm

end Module

/-- A scalar-valued bilinear map is recovered from its values on a pair of orthonormal bases:
`∑ i, ∑ j, B (u i) (v j) * ⟪u i, x⟫ * ⟪v j, y⟫ = B x y`. -/
theorem sum_apply_mul_inner_mul_inner (u : OrthonormalBasis ι 𝕜 E)
    (v : OrthonormalBasis κ 𝕜 F) (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (x : E) (y : F) :
    ∑ i, ∑ j, B (u i) (v j) * ⟪u i, x⟫_𝕜 * ⟪v j, y⟫_𝕜 = B x y := by
  simp only [u.apply_apply_eq_sum v B x y, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

/-- **Splitting a bilinear map along `ν` and the subspace orthogonal to it.** For orthonormal bases
`(uᵢ)` of `E` and `(vⱼ)` of `F`,
`B(g, w) = ⟪ν, g⟫ ∑ⱼ B(ν', vⱼ) ⟪vⱼ, w⟫ + ∑ᵢ ∑ⱼ ⟪P uᵢ, g⟫ B(uᵢ, vⱼ) ⟪vⱼ, w⟫`, where
`ν' = ν / ‖ν‖²` and `P` is the orthogonal projection onto `(𝕜 ∙ ν)ᗮ`. -/
theorem bilin_eq_inner_mul_sum_add_sum_sum_inner_starProjection (u : OrthonormalBasis ι 𝕜 E)
    (v : OrthonormalBasis κ 𝕜 F) (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (ν g : E) (w : F) :
    B g w = ⟪ν, g⟫_𝕜 * ∑ j, B (((‖ν‖ : 𝕜) ^ 2)⁻¹ • ν) (v j) * ⟪v j, w⟫_𝕜 +
      ∑ i, ∑ j, ⟪(𝕜 ∙ ν)ᗮ.starProjection (u i), g⟫_𝕜 * (B (u i) (v j) * ⟪v j, w⟫_𝕜) := by
  -- The sums over `j` evaluate `B (u i)` and `B ν'` at `w`, and the sum over `i` then evaluates
  -- `B.flip w` at the projection `P g` of `g`. Then `g` is its projection onto `𝕜 ∙ ν` plus `P g`.
  have hP : ∑ i, ∑ j, ⟪(𝕜 ∙ ν)ᗮ.starProjection (u i), g⟫_𝕜 * (B (u i) (v j) * ⟪v j, w⟫_𝕜) =
      B ((𝕜 ∙ ν)ᗮ.starProjection g) w := by
    simp only [← Finset.mul_sum, v.sum_apply_mul_inner]
    simpa only [LinearMap.flip_apply, mul_comm] using
      u.sum_apply_mul_inner_starProjection (B.flip w) (𝕜 ∙ ν)ᗮ g
  have hν := TauCeti.apply_starProjection_singleton (B.flip w) ν g
  simp only [LinearMap.flip_apply, smul_eq_mul] at hν
  rw [v.sum_apply_mul_inner, hP, ← hν, ← LinearMap.add_apply, ← map_add,
    (𝕜 ∙ ν).starProjection_add_starProjection_orthogonal g]

/-- **Expansion in rank-one operators.** For orthonormal bases `(uᵢ)` of `E` and `(vⱼ)` of `F`,
every `C : F →L[𝕜] E` is the sum of its matrix coefficients `⟪uᵢ, C vⱼ⟫` times the rank-one
operators `rankOne 𝕜 uᵢ vⱼ : x ↦ ⟪vⱼ, x⟫ uᵢ`. -/
theorem sum_inner_smul_rankOne (u : OrthonormalBasis ι 𝕜 E) (v : OrthonormalBasis κ 𝕜 F)
    (C : F →L[𝕜] E) : ∑ i, ∑ j, ⟪u i, C (v j)⟫_𝕜 • rankOne 𝕜 (u i) (v j) = C := by
  have hC : C = (∑ i, rankOne 𝕜 (u i) (u i)) ∘L C ∘L ∑ j, rankOne 𝕜 (v j) (v j) := by
    simp [sum_rankOne_eq_id]
  conv_rhs => rw [hC]
  simp only [ContinuousLinearMap.comp_finsetSum, comp_rankOne, sum_apply,
    rankOne_apply, map_sum, map_smul, smul_apply]
  exact Finset.sum_comm

/-- **Matrix coefficients of an inner product.** For orthonormal bases `(uᵢ)` of `E` and `(vⱼ)` of
`F`, `⟪x, T y⟫ = ∑ᵢ ∑ⱼ ⟪x, uᵢ⟫ ⟪uᵢ, T vⱼ⟫ ⟪vⱼ, y⟫` for every linear map `T`. -/
theorem sum_sum_inner_mul_inner_mul_inner {G : Type*} [FunLike G F E] [LinearMapClass G 𝕜 F E]
    (u : OrthonormalBasis ι 𝕜 E) (v : OrthonormalBasis κ 𝕜 F) (T : G) (x : E) (y : F) :
    ∑ i, ∑ j, ⟪x, u i⟫_𝕜 * ⟪u i, T (v j)⟫_𝕜 * ⟪v j, y⟫_𝕜 = ⟪x, T y⟫_𝕜 := by
  rw [← u.sum_inner_mul_inner x (T y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← v.sum_repr' y]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end TwoBases

end OrthonormalBasis
