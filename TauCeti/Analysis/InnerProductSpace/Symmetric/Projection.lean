/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Symmetric projections

A symmetric idempotent endomorphism `p` of an inner product space
(`LinearMap.IsSymmetricProjection`) is an orthogonal projection, so it splits every vector
orthogonally: `‖y‖² = ‖p y‖² + ‖(1 - p) y‖²`.
This is the operator form of Mathlib's `Submodule.norm_sq_eq_add_norm_sq_projection`, stated for
the operator `p` instead of a subspace with an orthogonal projection. In particular `p` and
`1 - p` do not increase norms. Mathlib's `IsStarProjection.norm_le` gives the first bound only on
a complete space.

The quadratic form of `p` is `⟪y, p y⟫ = ‖p y‖²`. By Mathlib's
`LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range`, `p` is the orthogonal
projection onto its range, whose orthogonal projection instance is
`LinearMap.IsSymmetricProjection.hasOrthogonalProjection_range`.

A symmetric `A` with `A * B = 0` has range orthogonal to that of `B`, since
`⟪A x, B y⟫ = ⟪x, A (B y)⟫`. So a family of symmetric orthogonal idempotents is a family of
orthogonal projections onto pairwise orthogonal subspaces, their ranges. By Cochran's theorem
(`Module.End.tfae_isIdempotentElem_of_sum_eq_one`) this applies to symmetric endomorphisms that
sum to the identity and whose ranks add up to the dimension; their quadratic forms are then the
squared lengths `‖P_{K i} y‖²` of the projections onto pairwise orthogonal subspaces `K i`.

## Main results

* `ContinuousLinearMap.isSymmetricProjection_of_apply`: an idempotent self-adjoint continuous
  linear map is a symmetric projection.
* `ContinuousLinearMap.norm_apply_eq_of_adjoint` and
  `ContinuousLinearMap.inner_apply_apply_eq_of_adjoint`: a map `T` with a left inverse `S` that is
  adjoint to it is an isometry, and `T ∘ S` is self-adjoint.
* `ContinuousLinearMap.inner_apply_apply_apply_eq_neg_of_adjoint`: if `S` is adjoint to `T` and `J`
  is skew-adjoint, then `S ∘ J ∘ T` is skew-adjoint.
* `LinearMap.IsSymmetricProjection.norm_sq_eq_add_norm_sq`: `‖y‖² = ‖p y‖² + ‖(1 - p) y‖²`.
* `LinearMap.IsSymmetricProjection.norm_sq_eq_add_norm_sub_apply_sq`: the same splitting with the
  residual written `y - p y`.
* `LinearMap.IsSymmetricProjection.norm_apply_le`: `‖p y‖ ≤ ‖y‖`.
* `LinearMap.IsSymmetricProjection.norm_sub_apply_le`: `‖y - p y‖ ≤ ‖y‖`.
* `LinearMap.IsSymmetricProjection.inner_self_apply_eq_norm_sq`: `⟪y, p y⟫ = ‖p y‖²`.
* `LinearMap.IsSymmetric.isOrtho_range_of_mul_eq_zero`: if `A` is symmetric and `A * B = 0`, the
  ranges of `A` and `B` are orthogonal.
* `LinearMap.IsSymmetric.pairwise_isOrtho_range`: symmetric endomorphisms whose pairwise
  products vanish have pairwise orthogonal ranges.
* `LinearMap.isSymmetric_of_forall_mem_orthogonal`: an endomorphism `P` with `P x ∈ U` and
  `x - P x ∈ Uᗮ` for every `x` is symmetric.
* `LinearMap.IsIdempotentElem.isSymmetricProjection_iff_norm_apply_le`: an idempotent endomorphism
  is a symmetric projection if and only if it does not increase norms.
* `IsIdempotentElem.isSymmetricProjection_of_norm_sub_apply_le`: an idempotent endomorphism with
  `‖x - p x‖ ≤ ‖x‖` is a symmetric projection.
-/

public section

open scoped InnerProductSpace

namespace LinearMap.IsSymmetricProjection

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A symmetric projection `p` splits the squared norm orthogonally:
`‖y‖² = ‖p y‖² + ‖(1 - p) y‖²`. -/
theorem norm_sq_eq_add_norm_sq {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ‖y‖ ^ 2 = ‖p y‖ ^ 2 + ‖(1 - p) y‖ ^ 2 := by
  have h_orth : ⟪p y, (1 - p) y⟫_𝕜 = 0 := by
    rw [hp.isSymmetric, ← mul_apply_eq_comp, hp.isIdempotentElem.mul_one_sub_self,
      LinearMap.zero_apply, inner_zero_right]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth

/-- A symmetric projection `p` splits the squared norm orthogonally into the projection and the
residual: `‖y‖² = ‖p y‖² + ‖y - p y‖²`. -/
theorem norm_sq_eq_add_norm_sub_apply_sq {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ‖y‖ ^ 2 = ‖p y‖ ^ 2 + ‖y - p y‖ ^ 2 := by
  simpa using hp.norm_sq_eq_add_norm_sq y

/-- A symmetric projection does not increase norms: `‖p y‖ ≤ ‖y‖`. -/
theorem norm_apply_le {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ‖p y‖ ≤ ‖y‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y)
    ((hp.norm_sq_eq_add_norm_sq y).symm ▸ le_add_of_nonneg_right (sq_nonneg _))

/-- The complementary projection `1 - p` of a symmetric projection does not increase norms:
`‖y - p y‖ ≤ ‖y‖`. -/
theorem norm_sub_apply_le {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ‖y - p y‖ ≤ ‖y‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y) ?_
  rw [hp.norm_sq_eq_add_norm_sq y]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The quadratic form of a symmetric projection is the squared norm of the projection:
`⟪y, p y⟫ = ‖p y‖²`. -/
theorem inner_self_apply_eq_norm_sq {p : E →ₗ[𝕜] E} (hp : p.IsSymmetricProjection) (y : E) :
    ⟪y, p y⟫_𝕜 = (‖p y‖ : 𝕜) ^ 2 := by
  have h : p (p y) = p y := by rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  rw [← h, ← hp.isSymmetric, h, inner_self_eq_norm_sq_to_K]

end LinearMap.IsSymmetricProjection

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `A` is symmetric and `A * B = 0`, the ranges of `A` and `B` are orthogonal. -/
theorem isOrtho_range_of_mul_eq_zero {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (h : A * B = 0) :
    LinearMap.range A ⟂ LinearMap.range B := by
  refine Submodule.isOrtho_iff_inner_eq.2 ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [hA, ← mul_apply_eq_comp, h, LinearMap.zero_apply, inner_zero_right]

/-- Symmetric endomorphisms whose pairwise products vanish have pairwise orthogonal ranges. This
applies to symmetric orthogonal idempotents through `OrthogonalIdempotents.ortho`. -/
theorem pairwise_isOrtho_range {ι : Type*} {A : ι → E →ₗ[𝕜] E} (hA : ∀ i, (A i).IsSymmetric)
    (h : Pairwise (A · * A · = 0)) :
    Pairwise fun i j ↦ LinearMap.range (A i) ⟂ LinearMap.range (A j) :=
  fun _ _ hij ↦ (hA _).isOrtho_range_of_mul_eq_zero (h hij)

end LinearMap.IsSymmetric

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An endomorphism `P` that splits every vector `x` into a part `P x` in a subspace `U` and a
residual `x - P x` orthogonal to `U` is symmetric: both `⟪P x, y⟫` and `⟪x, P y⟫` equal
`⟪P x, P y⟫`. -/
theorem isSymmetric_of_forall_mem_orthogonal {P : E →ₗ[𝕜] E} {U : Submodule 𝕜 E}
    (hP : ∀ x, P x ∈ U ∧ x - P x ∈ Uᗮ) : P.IsSymmetric := by
  intro x y
  have h₁ : ⟪P x, y - P y⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal (hP x).1 (hP y).2
  have h₂ : ⟪x - P x, P y⟫_𝕜 = 0 := Submodule.inner_left_of_mem_orthogonal (hP y).1 (hP x).2
  rw [inner_sub_right, sub_eq_zero] at h₁
  rw [inner_sub_left, sub_eq_zero] at h₂
  rw [h₁, h₂]

/-- An idempotent endomorphism of an inner product space is a symmetric projection, that is the
orthogonal projection onto its range, if and only if it does not increase norms. The space need not
be complete. -/
theorem IsIdempotentElem.isSymmetricProjection_iff_norm_apply_le {p : E →ₗ[𝕜] E}
    (hp : IsIdempotentElem p) : p.IsSymmetricProjection ↔ ∀ x, ‖p x‖ ≤ ‖x‖ := by
  refine ⟨fun h ↦ h.norm_apply_le, fun h ↦
    ⟨hp, (IsIdempotentElem.isSymmetric_iff_isOrtho_range_ker hp).2 ?_⟩⟩
  refine Submodule.isOrtho_iff_inner_eq.2 ?_
  rintro _ ⟨x, rfl⟩ w hw
  -- `0` is the point of the kernel of `p` closest to `p x`, since `‖p x‖ = ‖p (p x - v)‖`
  have hmin : ‖p x - 0‖ = ⨅ v : LinearMap.ker p, ‖p x - v‖ := by
    refine le_antisymm (le_ciInf fun v ↦ ?_)
      (ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ (0 : LinearMap.ker p))
    have hv : p (p x - v) = p x := by
      rw [map_sub, LinearMap.mem_ker.1 v.property, sub_zero, ← mul_apply_eq_comp, hp.eq]
    simpa only [sub_zero, hv] using h (p x - v)
  simpa using (Submodule.norm_eq_iInf_iff_inner_eq_zero _ (zero_mem _)).1 hmin w hw

/-- An idempotent linear endomorphism `P` of an inner product space with `‖x - P x‖ ≤ ‖x‖` for
every `x` is a symmetric projection. Continuity of `P` is not assumed. -/
theorem _root_.IsIdempotentElem.isSymmetricProjection_of_norm_sub_apply_le {P : E →ₗ[𝕜] E}
    (hP : IsIdempotentElem P) (h : ∀ x, ‖x - P x‖ ≤ ‖x‖) : P.IsSymmetricProjection := by
  -- `1 - P` is idempotent and does not increase norms, so it is a symmetric projection
  have h' := (IsIdempotentElem.isSymmetricProjection_iff_norm_apply_le hP.one_sub).2 h
  exact ⟨hP, by simpa using IsSymmetric.one.sub h'.isSymmetric⟩

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A continuous linear map which is idempotent and self-adjoint is a symmetric projection. -/
theorem isSymmetricProjection_of_apply {T : E →L[𝕜] E} (hTT : ∀ y, T (T y) = T y)
    (hT : ∀ a b, ⟪T a, b⟫_𝕜 = ⟪a, T b⟫_𝕜) : (T : E →ₗ[𝕜] E).IsSymmetricProjection :=
  ⟨LinearMap.ext hTT, hT⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {T : E →L[𝕜] F} {S : F →L[𝕜] E}

/-- A continuous linear map with a left inverse that is adjoint to it preserves norms. The spaces
need not be complete; on complete spaces this is one direction of
`ContinuousLinearMap.norm_map_iff_adjoint_comp_self`. -/
theorem norm_apply_eq_of_adjoint (hST : ∀ a, S (T a) = a)
    (hadj : ∀ a b, ⟪T a, b⟫_𝕜 = ⟪a, S b⟫_𝕜) (a : E) : ‖T a‖ = ‖a‖ := by
  rw [@norm_eq_sqrt_re_inner 𝕜, @norm_eq_sqrt_re_inner 𝕜, hadj, hST]

/-- If `S` is adjoint to `T`, then `T ∘ S` is self-adjoint. The spaces need not be complete. -/
theorem inner_apply_apply_eq_of_adjoint (hadj : ∀ a b, ⟪T a, b⟫_𝕜 = ⟪a, S b⟫_𝕜) (a b : F) :
    ⟪T (S a), b⟫_𝕜 = ⟪a, T (S b)⟫_𝕜 := by
  rw [hadj, ← inner_conj_symm a, hadj, inner_conj_symm]

/-- If `S` is adjoint to `T` and `J` is skew-adjoint, then `S ∘ J ∘ T` is skew-adjoint. The spaces
need not be complete. -/
theorem inner_apply_apply_apply_eq_neg_of_adjoint {J : F →L[𝕜] F}
    (hJ : ∀ a b, ⟪J a, b⟫_𝕜 = -⟪a, J b⟫_𝕜) (hadj : ∀ a b, ⟪T a, b⟫_𝕜 = ⟪a, S b⟫_𝕜) (a b : E) :
    ⟪S (J (T a)), b⟫_𝕜 = -⟪a, S (J (T b))⟫_𝕜 := by
  rw [← inner_conj_symm, ← hadj, inner_conj_symm, hJ, hadj]

end ContinuousLinearMap
