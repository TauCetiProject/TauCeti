/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.LinearAlgebra.End.Idempotent

/-!
# Products and norms of orthogonal projections

Orthogonal projections onto submodules `U`, `V` satisfy `‖P_U P_V‖ = ‖P_V P_U‖` by the adjoint
identity `‖T†‖ = ‖T‖`, without assuming completeness of the ambient inner product space.

Composing a linear map with `P_U` bounds its rank by `rank U`. Equal-dimensional finite subspaces
satisfy `dim (U ⊓ Vᗮ) = dim (V ⊓ Uᗮ)`. The orthogonal complement of a nonzero vector has
codimension one.

The orthogonal projection onto `𝕜 ∙ v` is `(‖v‖ ^ 2 : 𝕜)⁻¹ • rankOne 𝕜 v v`.
For a finite pairwise-orthogonal family spanning `U`, its scalar projections sum to
`U.starProjection`; zero vectors contribute zero.

For finite-dimensional `U` and `V` with `dim V ≤ dim U`, a lower bound `k ‖u‖² ≤ ‖P_V u‖²` for
`u ∈ U` transfers to the same lower bound `k ‖v‖² ≤ ‖P_U v‖²` for `v ∈ V`.

The projection `P_U v` is the point of `v + Uᗮ` of least norm, and it is the only one: a vector
`w` with `‖w‖ ≤ ‖P_U w‖` equals `P_U w`. Equivalently, `v ∈ U` exactly when adding a vector of
`Uᗮ` never decreases the norm of `v`. Perturbing a subspace increases the distance from any vector
to the subspace by at most the operator-norm change in orthogonal projection times the vector's
norm. Over `ℝ`, Pythagoras splits the squared distance from a
point `b + c`, with `b ∈ U` and `c ∈ Uᗮ`, into its components along `U` and `Uᗮ`. For the
projection `P` onto a real line, `⟪P x, y⟫ ⟪P y, z⟫ = ⟪P y, y⟫ ⟪P x, z⟫`, so lying strictly on the
same side of the orthogonal hyperplane is transitive, and `⟪P x, y⟫² = ⟪P x, x⟫ ⟪P y, y⟫`.

The orthogonal complement `Kᗮ` has the dimension of the quotient `E ⧸ K`. A linear isometry
equivalence `e` carries the projection onto `K` to the projection onto its image:
`⟪P_{e K} (e x), e y⟫ = ⟪P_K x, y⟫`.

Since the kernel of `P_V` is `Vᗮ`, the projection `P_V` is injective on `U` exactly when no
nonzero vector of `U` is orthogonal to `V`. In that case the rank of `U` is at most that of
`V`.

Compressing the square of the difference `P_U - P_V` to `U`, from either side, gives
`P_U - P_U P_V P_U`.

The complementary projection `1 - P_U` has range `Uᗮ`, and more generally `1 - P` has range
`(range P)ᗮ` for every star projection `P` of a complete space.

For `s ⊆ U`, the preimage of `s` under the orthogonal projection onto `U` is the cylinder
`{y + z | y ∈ s, z ∈ Uᗮ}`.

Conjugating the orthogonal projection onto `V` by a linear isometry equivalence `e` of Hilbert
spaces gives the orthogonal projection onto `e(V)`.

## Provenance

The submodule inclusion-adjoint identity is adapted from
`ForTauCeti/Analysis/InnerProductSpace/SinTheta/Perturbation.lean` in the
AIQ-Kitware DKPS formalization (Apache-2.0; Jon Crall and GPT-6).

## Main results

* `Submodule.starProjection_eq_sum_of_pairwise_orthogonal`: projection coordinates for a finite
  orthogonal family spanning a specified submodule, allowing zero vectors.

* `Submodule.starProjection_congr`: equal subspaces have equal orthogonal projections, whatever
  instances provide them.
* `Submodule.starProjection_eq_iff_mem_orthogonal_inf`: nested projections of a vector agree
  exactly when the vector is orthogonal to the complement of the smaller subspace in the larger.
* `Submodule.starProjection_starProjection_apply`: `P_U (P_U x) = P_U x`.
* `Submodule.orthogonalProjectionOnto_comp_subtypeL`: restricting the orthogonal projection
  onto `U` to `U` itself gives the identity map.
* `Submodule.norm_comp_orthogonalProjectionOnto`,
  `Submodule.norm_comp_starProjection_eq_norm_comp_subtypeL`: composing with an orthogonal
  projection has the operator norm of the restriction to the projected subspace.
* `Submodule.orthogonalProjectionOnto_coe_add`,
  `Submodule.orthogonalProjectionOnto_orthogonal_coe_add`: for `x ∈ U` and `y ∈ Uᗮ`, the
  projections of `x + y` onto `U` and `Uᗮ` are `x` and `y`.
* `Submodule.prodEquivOfIsCompl_orthogonal_symm_apply`: the inverse of the splitting
  `U × Uᗮ ≃ E` is the pair of orthogonal projections onto `U` and `Uᗮ`.
* `Submodule.preimage_orthogonalProjectionOnto_eq`: the preimage of `s ⊆ U` under the
  orthogonal projection onto `U` is the cylinder `{y + z | y ∈ s, z ∈ Uᗮ}`.
* `Submodule.preimage_orthogonalProjectionOnto_setOf_inner`: for `u ∈ U` and a predicate `p`,
  the preimage of `{y ∈ U | p ⟪y, u⟫}` under the orthogonal projection onto `U` is
  `{x | p ⟪x, u⟫}`.
* `Submodule.adjoint_subtype`: the adjoint of subspace inclusion is orthogonal projection
  onto that subspace.
* `Submodule.adjoint_orthogonalProjectionOnto_toLinearMap`: the adjoint of restricted
  orthogonal projection is subspace inclusion.
* `Submodule.norm_starProjection_comp_starProjection_comm`: `‖P_U P_V‖ = ‖P_V P_U‖`.
* `Submodule.lift_rank_comp_starProjection_le`: `rank (T P_U) ≤ rank U` for a linear map `T`.
* `Submodule.finrank_range_comp_starProjection_le`: `rank (T P_U) ≤ dim U`.
* `ContinuousLinearMap.rank_comp_starProjection_le`: a continuous linear map `T P_V` has rank at
  most `n` when `V` has rank at most `n`.
* `Submodule.finrank_inf_orthogonal_comm`: `dim (U ⊓ Vᗮ) = dim (V ⊓ Uᗮ)` when `dim U = dim V`.
* `Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one`: `dim (𝕜 ∙ v)ᗮ = dim E - 1`
  for a nonzero vector `v`.
* `Submodule.range_one_sub_starProjection`, `IsStarProjection.range_one_sub`: the range of
  `1 - P_U` is `Uᗮ`, and the range of `1 - P` is `(range P)ᗮ` for every star projection `P`.
* `IsStarProjection.ker_add_le_ker_left`, `IsStarProjection.ker_add_le_ker_right`: the kernel
  of a sum of two star projections lies in the kernel of each summand.
* `Submodule.isCompl_orthogonal_span_of_finite`: the span of finitely many vectors is
  complemented by its orthogonal complement.
* `Submodule.mul_norm_sq_le_norm_starProjection_sq_of_finrank_le`: for a finite-dimensional
  subspace `V` and a subspace `U` with `dim V ≤ dim U`, a lower bound on `‖P_V u‖²` over `U`
  transfers to the same bound on `‖P_U v‖²` over `V`.
* `Submodule.eq_starProjection_of_norm_le`: a vector whose norm is at most that of its projection
  is its projection.
* `Submodule.mem_iff_forall_mem_orthogonal_norm_le_norm_add`: `v ∈ U` if and only if
  `‖v‖ ≤ ‖v + w‖` for every `w ∈ Uᗮ`.
* `Submodule.infDist_le_add_norm_starProjection_sub_mul`:
  `infDist w U ≤ infDist w V + ‖P_U - P_V‖ * ‖w‖`.
* `Submodule.norm_sub_add_sq_of_mem_of_mem_orthogonal`: Pythagoras for `‖v - (b + c)‖²` with
  `b ∈ R` and `c ∈ Rᗮ`, split along `R` and `Rᗮ`.
* `Submodule.norm_sq_starProjection_eq_inner`: `‖P v‖² = ⟪P v, v⟫` for a real orthogonal
  projection `P`.
* `Submodule.inner_sub_starProjection_singleton`:
  inner product of components orthogonal to a vector `u`.
* `Submodule.inner_starProjection_mul_inner_starProjection_of_finrank_eq_one`: the sign identity
  `⟪P x, y⟫ ⟪P y, z⟫ = ⟪P y, y⟫ ⟪P x, z⟫` for the projection `P` onto a real line.
* `Submodule.inner_starProjection_sq_of_finrank_eq_one`: `⟪P x, y⟫² = ⟪P x, x⟫ ⟪P y, y⟫` for the
  projection `P` onto a real line.
* `Submodule.finrank_orthogonal_eq_finrank_quotient`: `dim Kᗮ = dim (E ⧸ K)`.
* `Submodule.inner_starProjection_map_apply`: `⟪P_{e K} (e x), e y⟫ = ⟪P_K x, y⟫` for a linear
  isometry equivalence `e`.
* `Submodule.orthogonalProjectionOnto_orthogonal_span_singleton_eq_iff`: the projection onto
  `(𝕜 ∙ e)ᗮ` sends `x` to `y` iff `x` lies on the line through `y` parallel to `e`.
* `Submodule.norm_starProjection_singleton`: the projection of `w` onto the line `𝕜 ∙ v` has
  norm `‖⟪v, w⟫‖ / ‖v‖`.
* `Submodule.injOn_starProjection_iff_disjoint`: `P_V` is injective on `U` if and only if
  `U ⊓ Vᗮ = ⊥`.
* `Submodule.rank_le_of_disjoint_orthogonal`: if `U ⊓ Vᗮ = ⊥`, then `rank U ≤ rank V`.
* `Submodule.norm_toLp_toMatrix_orthogonalProjectionOnto_mulVec`: the Euclidean norm of the
  matrix projection in orthonormal coordinates equals the distance to the orthogonal complement.
* `Submodule.starProjection_sub_starProjection_sq_mul_starProjection`,
  `Submodule.starProjection_mul_starProjection_sub_starProjection_sq`:
  `(P_U - P_V)² P_U = P_U (P_U - P_V)² = P_U - P_U P_V P_U`.
* `Submodule.span_range_starProjection_orthogonal_basis_succ`: if the zeroth coordinate of `v` in
  a basis is nonzero, the projections onto `(𝕜 ∙ v)ᗮ` of the other basis vectors span it.
* `Submodule.starProjection_comp_eq_self_iff`: `P_U T = T` if and only if the range of `T` lies
  in `U`.
* `ContinuousLinearMap.starProjection_topologicalClosure_range_le_iff`: the projection onto the
  closure of the range of `a` lies under a star projection `r` if and only if `r * a = a`.
* `Submodule.apply_starProjection_eq_of_forall_mem_orthogonal`,
  `Submodule.mul_starProjection_eq_self`, `Submodule.commute_starProjection_orthogonal_iff`,
  `Submodule.apply_mem_of_commute_starProjection`: additive maps vanishing on `Uᗮ` factor through
  `U.starProjection`, commutation with `Uᗮ.starProjection` is equivalent to commutation with
  `U.starProjection`, and operators commuting with `U.starProjection` leave `U` invariant.
* `Submodule.apply_starProjection_orthogonal_apply_starProjection_orthogonal`: a bilinear map
  vanishing whenever either argument lies in `K` takes the same values on vectors and on their
  projections onto `Kᗮ`.
* `Submodule.starProjection_toLinearMap_comp_self`: orthogonal projection is idempotent as a
  linear map.
* `Submodule.id_eq_sum_starProjection_toLinearMap_self_orthogonalComplement`:
  `id = P_U + P_{Uᗮ}` as linear maps.
* `Submodule.starProjection_comp_comp_starProjection_idem`: two-sided projection compression
  `Δ ↦ P_W Δ P_K` is idempotent.
* `LinearIsometryEquiv.conjStarAlgEquiv_starProjection`: conjugating `P_V` by a linear isometry
  equivalence `e` gives the orthogonal projection onto `e(V)`.
* `Submodule.ker_one_sub_starProjection_comp`: the kernel of `(1 - P_W) ∘L T` is
  `W.comap T`.
* `Submodule.starProjection_orthogonal_ker_one_sub_mul`: the orthogonal projection onto
  `(ker ((1 - P_U) * P_V))ᗮ` is `P_V - P_{U ⊓ V}`.
-/

public section

noncomputable section

universe u v

namespace Submodule

open ContinuousLinearMap
open scoped InnerProductSpace Matrix

variable {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a mean `μ` in a subspace `L`, the orthogonal projection of `μ + σ • z` onto `L` is
`μ + σ • P_L z`. -/
theorem starProjection_add_smul_of_mem {L : Submodule 𝕜 E} [L.HasOrthogonalProjection]
    {μ : E} (hμ : μ ∈ L) (σ : 𝕜) (z : E) :
    L.starProjection (μ + σ • z) = μ + σ • L.starProjection z := by
  rw [map_add, map_smul, L.starProjection_eq_self_iff.2 hμ]

/-- For a mean `μ` in a subspace `L`, the residual `(μ + σ • z) - P_L (μ + σ • z)` equals
`σ • P_{Lᗮ} z`. -/
theorem add_smul_sub_starProjection_of_mem {L : Submodule 𝕜 E} [L.HasOrthogonalProjection]
    {μ : E} (hμ : μ ∈ L) (σ : 𝕜) (z : E) :
    μ + σ • z - L.starProjection (μ + σ • z) = σ • Lᗮ.starProjection z := by
  rw [← L.starProjection_orthogonal_val, map_add, map_smul,
    Lᗮ.starProjection_apply_eq_zero_iff.2 (L.le_orthogonal_orthogonal hμ), zero_add]

/-- Equal subspaces have equal orthogonal projections. This transports `starProjection` along an
equation of subspaces, where `rw` fails because the `HasOrthogonalProjection` instance depends on
the subspace. -/
theorem starProjection_congr {K₁ K₂ : Submodule 𝕜 E} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (h : K₁ = K₂) (x : E) :
    K₁.starProjection x = K₂.starProjection x := by
  subst h
  rfl

/-- For `Z ≤ V`, the projections of `x` onto `Z` and `V` agree exactly when `x` is orthogonal
to the complement of `Z` inside `V`. -/
theorem starProjection_eq_iff_mem_orthogonal_inf {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {Z V : Submodule 𝕜 E}
    [Z.HasOrthogonalProjection] [V.HasOrthogonalProjection] (hZ : Z ≤ V) {x : E} :
    Z.starProjection x = V.starProjection x ↔ x ∈ (V ⊓ Zᗮ)ᗮ := by
  constructor
  · intro h
    have hv := Submodule.orthogonal_le (inf_le_left : V ⊓ Zᗮ ≤ V)
      (V.sub_starProjection_mem_orthogonal x)
    have hz := Submodule.orthogonal_le (inf_le_right : V ⊓ Zᗮ ≤ Zᗮ)
      (Z.le_orthogonal_orthogonal (Z.starProjection_apply_mem x))
    rw [h] at hz
    simpa only [sub_add_cancel] using ((V ⊓ Zᗮ)ᗮ).add_mem hv hz
  · intro hx
    have hV : Z ⊔ (V ⊓ Zᗮ) = V := by
      rw [inf_comm, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hZ]
    symm
    refine V.eq_starProjection_of_mem_orthogonal (hZ (Z.starProjection_apply_mem x)) ?_
    rw [← hV, ← Submodule.inf_orthogonal]
    refine ⟨Z.sub_starProjection_mem_orthogonal x, Submodule.sub_mem _ hx ?_⟩
    exact Submodule.orthogonal_le inf_le_right
      (Z.le_orthogonal_orthogonal (Z.starProjection_apply_mem x))

variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The kernel of the sum of two orthogonal projections is their common kernel. -/
theorem ker_starProjection_add_starProjection :
    (U.starProjection + V.starProjection).ker = Uᗮ ⊓ Vᗮ := by
  rw [toLinearMap_add, (isSymmetricProjection_starProjection U).isPositive.ker_add
    (isSymmetricProjection_starProjection V).isPositive, ker_starProjection, ker_starProjection]

/-- Two projections agree precisely on sums of a common fixed vector and a common
kernel vector. The two projections suffice even if the ambient space is incomplete. -/
theorem ker_starProjection_sub_starProjection :
    (U.starProjection - V.starProjection).ker = U ⊓ V ⊔ Uᗮ ⊓ Vᗮ := by
  simpa only [toLinearMap_sub, range_starProjection, ker_starProjection] using
    U.isIdempotentElem_starProjection.toLinearMap.ker_sub
      V.isIdempotentElem_starProjection.toLinearMap

/-- An orthogonal projection is idempotent, evaluated at a vector: `P_U (P_U x) = P_U x`. -/
@[simp]
theorem starProjection_starProjection_apply (x : E) :
    U.starProjection (U.starProjection x) = U.starProjection x :=
  starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)

/-- The inner product with the orthogonal-complement projection is squared distance, embedded
in the scalar field. In particular, this inner product is real even for complex scalars. -/
theorem inner_starProjection_orthogonal_eq_infDist_sq (x : E) :
    inner 𝕜 x (Uᗮ.starProjection x) = (Metric.infDist x (U : Set E) : 𝕜) ^ 2 := by
  calc
    inner 𝕜 x (Uᗮ.starProjection x) = inner 𝕜 (Uᗮ.starProjection x) (Uᗮ.starProjection x) := by
      rw [Uᗮ.inner_starProjection_left_eq_right, starProjection_starProjection_apply]
    _ = (Metric.infDist x (U : Set E) : 𝕜) ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, Uᗮ.norm_starProjection_eq_infDist, orthogonal_orthogonal]

/-- In orthonormal coordinates, the Euclidean norm of the matrix projection onto `U`
equals the distance from the vector represented by `x` to `Uᗮ`. -/
theorem norm_toLp_toMatrix_orthogonalProjectionOnto_mulVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : OrthonormalBasis ι 𝕜 E) (b : OrthonormalBasis κ 𝕜 U) (x : ι → 𝕜) :
    ‖(WithLp.toLp 2
        (LinearMap.toMatrix c.toBasis b.toBasis U.orthogonalProjectionOnto.toLinearMap *ᵥ x) :
        EuclideanSpace 𝕜 κ)‖ = Metric.infDist (c.repr.symm (WithLp.toLp 2 x)) (Uᗮ : Set E) := by
  let y := c.repr.symm (WithLp.toLp 2 x)
  have hrepr : ⇑(c.toBasis.repr y) = x := by
    funext i
    simp [y]
  have heq :
      (WithLp.toLp 2
        (LinearMap.toMatrix c.toBasis b.toBasis U.orthogonalProjectionOnto.toLinearMap *ᵥ x) :
        EuclideanSpace 𝕜 κ) = b.repr (U.orthogonalProjectionOnto y) := by
    apply PiLp.ext
    intro j
    rw [PiLp.toLp_apply, ← hrepr, ← b.coe_toBasis_repr_apply]
    exact congrFun (LinearMap.toMatrix_mulVec_repr c.toBasis b.toBasis
      U.orthogonalProjectionOnto.toLinearMap y) j
  rw [heq, LinearIsometryEquiv.norm_map, ← Submodule.norm_coe,
    Submodule.coe_orthogonalProjectionOnto_apply, U.norm_starProjection_eq_infDist]

/-- One half of `norm_starProjection_comp_starProjection_comm`. -/
private theorem norm_starProjection_comp_starProjection_le :
    ‖U.starProjection ∘L V.starProjection‖ ≤ ‖V.starProjection ∘L U.starProjection‖ := by
  -- For `y = P_U P_V x`, `‖y‖² = Re ⟪x, P_V P_U y⟫` because both projections are symmetric and
  -- `P_U y = y`.
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  set y := U.starProjection (V.starProjection x)
  have hy : U.starProjection y = y := U.starProjection_starProjection_apply _
  have hinner : ⟪y, y⟫_𝕜 = ⟪x, V.starProjection y⟫_𝕜 :=
    calc ⟪y, y⟫_𝕜 = ⟪V.starProjection x, U.starProjection y⟫_𝕜 :=
          inner_starProjection_left_eq_right U _ _
      _ = ⟪x, V.starProjection y⟫_𝕜 := by rw [hy, inner_starProjection_left_eq_right]
  have key : ‖y‖ * ‖y‖ ≤ ‖V.starProjection ∘L U.starProjection‖ * ‖x‖ * ‖y‖ := by
    calc ‖y‖ * ‖y‖ = RCLike.re ⟪x, V.starProjection y⟫_𝕜 := by
          rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜), hinner]
      _ ≤ ‖x‖ * ‖(V.starProjection ∘L U.starProjection) y‖ := by
          rw [comp_apply, hy]
          exact re_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖V.starProjection ∘L U.starProjection‖ * ‖y‖) := by
          gcongr
          exact le_opNorm _ _
      _ = ‖V.starProjection ∘L U.starProjection‖ * ‖x‖ * ‖y‖ := by ring
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [comp_apply, ← h]
    positivity
  · exact le_of_mul_le_mul_right key h

/-- The two products of a pair of orthogonal projections have the same operator norm, that is,
`‖T‖ = ‖T†‖` for `T = P_U P_V`. No completeness of `E` is assumed. -/
theorem norm_starProjection_comp_starProjection_comm :
    ‖U.starProjection ∘L V.starProjection‖ = ‖V.starProjection ∘L U.starProjection‖ :=
  (norm_starProjection_comp_starProjection_le U V).antisymm
    (norm_starProjection_comp_starProjection_le V U)

/-- A linear map `T P_U` that factors through the projection onto `U` has rank at most
`rank U`, the two ranks compared in a common universe. The target `F` carries no topology. -/
theorem lift_rank_comp_starProjection_le {F : Type v} [AddCommMonoid F] [Module 𝕜 F]
    (T : E →ₗ[𝕜] F) :
    Cardinal.lift.{u} (T ∘ₗ (U.starProjection : E →ₗ[𝕜] E)).rank ≤
      Cardinal.lift.{v} (Module.rank 𝕜 U) := by
  refine (LinearMap.lift_rank_comp_le_right (U.starProjection : E →ₗ[𝕜] E) T).trans_eq ?_
  rw [LinearMap.rank, range_starProjection]

/-- A map `T P_U` that factors through the projection onto `U` has rank at most `dim U`. -/
theorem finrank_range_comp_starProjection_le {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    [FiniteDimensional 𝕜 U] (T : E →ₗ[𝕜] F) :
    Module.finrank 𝕜 (LinearMap.range (T ∘ₗ (U.starProjection : E →ₗ[𝕜] E))) ≤
      Module.finrank 𝕜 U :=
  Module.finrank_le_finrank_of_rank_le_rank (U.lift_rank_comp_starProjection_le T)
    (Module.rank_lt_aleph0 𝕜 U)

/-- Orthogonal projection onto `U` is idempotent as an algebraic linear map. -/
@[simp]
theorem starProjection_toLinearMap_comp_self :
    U.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap = U.starProjection.toLinearMap :=
  (Module.End.mul_eq_comp _ _).symm.trans
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap U.isIdempotentElem_starProjection).eq

/-- As algebraic linear maps, the orthogonal projections onto `U` and `Uᗮ` sum to the identity. -/
theorem id_eq_sum_starProjection_toLinearMap_self_orthogonalComplement :
    (LinearMap.id : E →ₗ[𝕜] E) = U.starProjection.toLinearMap + Uᗮ.starProjection.toLinearMap :=
  congrArg ContinuousLinearMap.toLinearMap U.id_eq_sum_starProjection_self_orthogonalComplement

omit [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] in
/-- Two-sided projection compression `Δ ↦ P_W Δ P_K` is idempotent. -/
theorem starProjection_comp_comp_starProjection_idem {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (W : Submodule 𝕜 F) (K : Submodule 𝕜 E)
    [W.HasOrthogonalProjection] [K.HasOrthogonalProjection] (Δ : E →ₗ[𝕜] F) :
    W.starProjection.toLinearMap ∘ₗ
        (W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap) ∘ₗ
        K.starProjection.toLinearMap =
      W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap := by
  simp only [LinearMap.comp_assoc]
  rw [K.starProjection_toLinearMap_comp_self, ← LinearMap.comp_assoc,
    W.starProjection_toLinearMap_comp_self]

omit [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] in
/-- For finite-dimensional subspaces of the same dimension, `U ⊓ Vᗮ` and `V ⊓ Uᗮ` have the same
dimension. -/
theorem finrank_inf_orthogonal_comm [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    Module.finrank 𝕜 ↥(U ⊓ Vᗮ) = Module.finrank 𝕜 ↥(V ⊓ Uᗮ) := by
  -- `U ⊓ Vᗮ` and `V ⊓ Uᗮ` are the kernels of `P_V|_U : U → V` and of its adjoint `P_U|_V`, and a
  -- map and its adjoint have the same rank.
  have hker (U V : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] :
      Module.finrank 𝕜 ↥(U ⊓ Vᗮ) = Module.finrank 𝕜
        (LinearMap.ker (V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype)) := by
    rw [LinearMap.ker_comp, ← map_comap_subtype, finrank_map_subtype_eq]
    exact congrArg (fun W : Submodule 𝕜 E ↦ Module.finrank 𝕜 (W.comap U.subtype))
      ker_orthogonalProjectionOnto.symm
  let T : U →ₗ[𝕜] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
  have hT : T.adjoint = U.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype :=
    ((LinearMap.eq_adjoint_iff _ _).2 fun v u ↦ by simp [T]).symm
  have h₁ := T.finrank_range_add_finrank_ker
  have h₂ := T.adjoint.finrank_range_add_finrank_ker
  rw [T.finrank_range_adjoint, hT, ← hker] at h₂
  rw [← hker] at h₁
  omega

/-- In a finite-dimensional inner product space, the orthogonal complement of the span of a
nonzero vector has codimension one. Unlike `Submodule.finrank_orthogonal_span_singleton`, the
dimension of the ambient space is not fixed in advance. -/
theorem finrank_orthogonal_span_singleton_eq_finrank_sub_one [FiniteDimensional 𝕜 E] {v : E}
    (hv : v ≠ 0) : Module.finrank 𝕜 (𝕜 ∙ v)ᗮ = Module.finrank 𝕜 E - 1 := by
  have := Module.finrank_pos_iff_exists_ne_zero (R := 𝕜).2 ⟨v, hv⟩
  exact finrank_add_finrank_orthogonal' <| by rw [finrank_span_singleton hv]; omega

/-- The span of finitely many vectors is complemented by its orthogonal complement. -/
theorem isCompl_orthogonal_span_of_finite {s : Set E} (hs : s.Finite) :
    IsCompl (span 𝕜 s) (span 𝕜 s)ᗮ :=
  have : FiniteDimensional 𝕜 (span 𝕜 s) := FiniteDimensional.span_of_finite 𝕜 hs
  (span 𝕜 s).isCompl_orthogonal

/-- For a finite-dimensional subspace `V` and a subspace `U` with `dim V ≤ dim U`, a lower bound
`k ‖u‖² ≤ ‖P_V u‖²` on the cosines of `U` towards `V` transfers to the same lower bound for `V`
towards `U`. -/
theorem mul_norm_sq_le_norm_starProjection_sq_of_finrank_le [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U) {k : ℝ}
    (hU : ∀ u ∈ U, k * ‖u‖ ^ 2 ≤ ‖V.starProjection u‖ ^ 2) {v : E} (hv : v ∈ V) :
    k * ‖v‖ ^ 2 ≤ ‖U.starProjection v‖ ^ 2 := by
  rcases le_or_gt k 0 with hk | hk
  · exact (mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)).trans (sq_nonneg _)
  -- If `V` is trivial then `v = 0`. Otherwise `U` has positive dimension, so it is
  -- finite-dimensional.
  rcases Nat.eq_zero_or_pos (Module.finrank 𝕜 V) with h0 | hpos
  · have hV := Submodule.finrank_eq_zero.1 h0
    rw [hV, Submodule.mem_bot] at hv
    simp [hv]
  have : FiniteDimensional 𝕜 U := Module.finite_of_finrank_pos (by omega)
  -- For `k > 0`, `P_V` maps `U` injectively, so `dim U ≤ dim V`; by the dimension hypothesis the
  -- dimensions agree and `P_V` maps `U` onto `V`.
  let T : U →ₗ[𝕜] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun u hu => ?_
    have h0 : V.starProjection u = 0 := by
      simpa [T] using congrArg (Subtype.val : V → E) hu
    have := hU u u.property
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    have : ‖(u : E)‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right this hk) (sq_nonneg _)
    simpa using this
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hT) h)).mp hT ⟨v, hv⟩
  have hPw : V.starProjection w = v := by
    simpa [T] using congrArg (Subtype.val : V → E) hw
  -- The preimage `w ∈ U` of `v` gives `‖v‖² = ⟪P_U v, w⟫ ≤ ‖P_U v‖ ‖w‖`.
  have hinner : ‖v‖ ^ 2 ≤ ‖U.starProjection v‖ * ‖(w : E)‖ := by
    have : ⟪U.starProjection v, (w : E)⟫_𝕜 = ⟪v, v⟫_𝕜 := calc
      _ = ⟪v, U.starProjection w⟫_𝕜 := inner_starProjection_left_eq_right U v w
      _ = ⟪V.starProjection v, (w : E)⟫_𝕜 := by
        rw [starProjection_eq_self_iff.mpr w.property, starProjection_eq_self_iff.mpr hv]
      _ = ⟪v, v⟫_𝕜 := by rw [inner_starProjection_left_eq_right, hPw]
    have h := norm_inner_le_norm (𝕜 := 𝕜) (U.starProjection v) (w : E)
    rwa [this, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  -- Combined with `k ‖w‖² ≤ ‖P_V w‖² = ‖v‖²`, this gives `k ‖v‖⁴ ≤ ‖P_U v‖² ‖v‖²`.
  have hw' := hU w w.property
  rw [hPw] at hw'
  rcases (norm_nonneg v).eq_or_lt with hv0 | hv0
  · rw [← hv0, zero_pow two_ne_zero, mul_zero]
    positivity
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith [norm_nonneg (U.starProjection v), norm_nonneg (w : E),
    mul_le_mul_of_nonneg_left hw' (sq_nonneg ‖U.starProjection v‖),
    pow_le_pow_left₀ (by positivity) hinner 2]

/-- A vector whose norm is at most that of its orthogonal projection onto `U` is that projection,
since the projection never increases the norm and only fixes the norm of vectors of `U`. -/
theorem eq_starProjection_of_norm_le {w : E} (hw : ‖w‖ ≤ ‖U.starProjection w‖) :
    w = U.starProjection w :=
  (starProjection_eq_self_iff.2 ((U.mem_iff_norm_starProjection w).2
    ((U.norm_starProjection_apply_le w).antisymm hw))).symm

/-- A vector lies in `U` if and only if adding a vector of `Uᗮ` never decreases its norm. -/
theorem mem_iff_forall_mem_orthogonal_norm_le_norm_add {v : E} :
    v ∈ U ↔ ∀ w ∈ Uᗮ, ‖v‖ ≤ ‖v + w‖ := by
  refine ⟨fun hv w hw ↦ ?_, fun h ↦ ?_⟩
  · -- Pythagoras: `‖v + w‖² = ‖v‖² + ‖w‖²`.
    refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v w
      (inner_right_of_mem_orthogonal hv hw)]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · have hle := h _ (sub_mem_comm_iff.1 (U.sub_starProjection_mem_orthogonal v))
    rw [add_sub_cancel] at hle
    rw [U.eq_starProjection_of_norm_le hle]
    exact U.starProjection_apply_mem v

/-- Perturbing a subspace in orthogonal-projection operator norm increases the distance from any
vector `w` to the subspace by at most `‖P_U - P_V‖ * ‖w‖`. -/
theorem infDist_le_add_norm_starProjection_sub_mul (w : E) :
    Metric.infDist w U ≤ Metric.infDist w V + ‖U.starProjection - V.starProjection‖ * ‖w‖ := by
  rw [← U.dist_starProjection_eq_infDist, ← V.dist_starProjection_eq_infDist,
    dist_eq_norm, dist_eq_norm]
  calc ‖w - U.starProjection w‖
      ≤ ‖w - V.starProjection w‖ + ‖V.starProjection w - U.starProjection w‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (w - V.starProjection w) (V.starProjection w - U.starProjection w)
    _ ≤ ‖w - V.starProjection w‖ + ‖U.starProjection - V.starProjection‖ * ‖w‖ := by
        rw [norm_sub_rev (V.starProjection w), ← sub_apply]
        gcongr
        exact le_opNorm _ w

omit [U.HasOrthogonalProjection] in
/-- The orthogonal projection onto `V` is injective on `U` exactly when `U ⊓ Vᗮ = ⊥`, since its
kernel is `Vᗮ`. -/
theorem injOn_starProjection_iff_disjoint : Set.InjOn V.starProjection U ↔ Disjoint U Vᗮ := by
  simpa using (LinearMap.disjoint_ker_iff_injOn (f := (V.starProjection : E →ₗ[𝕜] E))
    (p := U)).symm

omit [U.HasOrthogonalProjection] in
/-- If no nonzero vector of `U` is orthogonal to `V`, then the rank of `U` is at most that of `V`:
the orthogonal projection onto `V` is injective on `U`. -/
theorem rank_le_of_disjoint_orthogonal (h : Disjoint U Vᗮ) : Module.rank 𝕜 U ≤ Module.rank 𝕜 V := by
  refine LinearMap.rank_le_of_injective
    ((V.orthogonalProjectionOnto : E →ₗ[𝕜] V) ∘ₗ U.subtype) fun x y hxy ↦ ?_
  have hxy' : V.starProjection x = V.starProjection y := by
    rw [starProjection_apply, starProjection_apply]
    exact congr_arg ((↑) : V → E) hxy
  exact Subtype.ext <| (injOn_starProjection_iff_disjoint U V).2 h x.property y.property hxy'

/-- Compressing `(P_U - P_V)²` to `U` on the right gives `P_U - P_U P_V P_U`. -/
theorem starProjection_sub_starProjection_sq_mul_starProjection :
    (U.starProjection - V.starProjection) ^ 2 * U.starProjection =
      U.starProjection - U.starProjection * V.starProjection * U.starProjection := by
  have hP := U.isIdempotentElem_starProjection
  have hQ := V.isIdempotentElem_starProjection
  simp only [sq, sub_mul, mul_sub, mul_assoc, hP.eq, hQ.mul_self_mul]
  abel

/-- Compressing `(P_U - P_V)²` to `U` on the left gives `P_U - P_U P_V P_U`. -/
theorem starProjection_mul_starProjection_sub_starProjection_sq :
    U.starProjection * (U.starProjection - V.starProjection) ^ 2 =
      U.starProjection - U.starProjection * V.starProjection * U.starProjection := by
  have hP := U.isIdempotentElem_starProjection
  have hQ := V.isIdempotentElem_starProjection
  simp only [sq, sub_mul, mul_sub, mul_assoc, hP.eq, hQ.eq, hP.mul_self_mul]
  abel

/-- The range of the complementary projection `1 - P_U` is the orthogonal complement `Uᗮ`. -/
@[simp]
theorem range_one_sub_starProjection :
    LinearMap.range (1 - (U.starProjection : E →ₗ[𝕜] E)) = Uᗮ := by
  rw [← ContinuousLinearMap.toLinearMap_one, ← ContinuousLinearMap.toLinearMap_sub,
    ← starProjection_orthogonal', range_starProjection]

/-- Restricting the orthogonal projection onto `U` to `U` itself gives the identity map. -/
@[simp]
theorem orthogonalProjectionOnto_comp_subtypeL :
    U.orthogonalProjectionOnto ∘L U.subtypeL = ContinuousLinearMap.id 𝕜 U := by
  ext u
  exact congrArg Subtype.val (U.orthogonalProjectionOnto_mem_subspace_eq_self u)

section Norm

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Extending an operator on a subspace by precomposing with the orthogonal projection
does not change its norm. -/
@[simp]
theorem norm_comp_orthogonalProjectionOnto (S : U →L[𝕜] F) :
    ‖S ∘L U.orthogonalProjectionOnto‖ = ‖S‖ := by
  apply le_antisymm
  · exact (opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) U.orthogonalProjectionOnto_norm_le)
  · apply opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    simpa only [comp_apply, U.orthogonalProjectionOnto_mem_subspace_eq_self, norm_coe] using
      (S ∘L U.orthogonalProjectionOnto).le_opNorm (u : E)

/-- The norm of an operator composed with an orthogonal projection is its norm restricted to
the projected subspace. -/
theorem norm_comp_starProjection_eq_norm_comp_subtypeL (T : E →L[𝕜] F) :
    ‖T ∘L U.starProjection‖ = ‖T ∘L U.subtypeL‖ := by
  have h : T ∘L U.starProjection = (T ∘L U.subtypeL) ∘L U.orthogonalProjectionOnto := by
    ext x
    simp only [comp_apply, starProjection_apply, subtypeL_apply]
  rw [h, U.norm_comp_orthogonalProjectionOnto]

end Norm

/-- The orthogonal projection onto `U` of `x + y`, with `x ∈ U` and `y ∈ Uᗮ`, is `x`. -/
theorem orthogonalProjectionOnto_coe_add (x : U) (y : Uᗮ) :
    U.orthogonalProjectionOnto ((x : E) + y) = x := by
  rw [map_add, U.orthogonalProjectionOnto_mem_subspace_eq_self,
    U.orthogonalProjectionOnto_apply_of_mem_orthogonal y.property, add_zero]

/-- The orthogonal projection onto `Uᗮ` of `x + y`, with `x ∈ U` and `y ∈ Uᗮ`, is `y`. -/
theorem orthogonalProjectionOnto_orthogonal_coe_add (x : U) (y : Uᗮ) :
    Uᗮ.orthogonalProjectionOnto ((x : E) + y) = y := by
  rw [map_add, U.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property,
    Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]

/-- The inverse of the splitting `U × Uᗮ ≃ E` sends `v` to its orthogonal projections onto `U` and
onto `Uᗮ`. -/
theorem prodEquivOfIsCompl_orthogonal_symm_apply (v : E) :
    (U.prodEquivOfIsCompl Uᗮ U.isCompl_orthogonal).symm v =
      (U.orthogonalProjectionOnto v, Uᗮ.orthogonalProjectionOnto v) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (U.prodEquivOfIsCompl Uᗮ U.isCompl_orthogonal).surjective v
  rw [LinearEquiv.symm_apply_apply, coe_prodEquivOfIsCompl', orthogonalProjectionOnto_coe_add,
    orthogonalProjectionOnto_orthogonal_coe_add]

/-- The cylinder over `s ⊆ U` along `Uᗮ`, the set `{y + z | y ∈ s, z ∈ Uᗮ}`, is the preimage of
`s` under the orthogonal projection onto `U`. -/
theorem preimage_orthogonalProjectionOnto_eq (s : Set U) :
    U.orthogonalProjectionOnto ⁻¹' s = {x | ∃ y ∈ s, ∃ z ∈ Uᗮ, (y : E) + z = x} := by
  ext x
  refine ⟨fun hx => ⟨_, hx, x - U.orthogonalProjectionOnto x,
    U.sub_starProjection_mem_orthogonal x, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨y, hy, z, hz, rfl⟩
  rwa [Set.mem_preimage, map_add, U.orthogonalProjectionOnto_mem_subspace_eq_self,
    U.orthogonalProjectionOnto_eq_zero_iff.2 hz, add_zero]

/-- For `u ∈ U` and any predicate `p` on `𝕜`, the cylinder over `{y ∈ U | p ⟪y, u⟫}` is
`{x ∈ E | p ⟪x, u⟫}`. For instance, over `ℝ` with `p = (· < s)`, the cylinder over the
half-space `{y ∈ U | ⟪y, u⟫ < s}` of `U` is the half-space `{x ∈ E | ⟪x, u⟫ < s}` of `E`. -/
theorem preimage_orthogonalProjectionOnto_setOf_inner (u : U) (p : 𝕜 → Prop) :
    U.orthogonalProjectionOnto ⁻¹' {y | p ⟪y, u⟫_𝕜} = {x : E | p ⟪x, (u : E)⟫_𝕜} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- The adjoint of the inclusion `U → E` is the orthogonal projection `E → U`.
Both maps are regarded as finite-dimensional algebraic linear maps. -/
@[simp]
theorem adjoint_subtype [FiniteDimensional 𝕜 E] :
    LinearMap.adjoint U.subtype = U.orthogonalProjectionOnto.toLinearMap := by
  rw [eq_comm]
  apply (LinearMap.eq_adjoint_iff
    U.orthogonalProjectionOnto.toLinearMap U.subtype).2
  intro x y
  -- Identify the ambient action of the restricted orthogonal projection with
  -- `starProjection`; the inner-product identity is then a projection property.
  change ⟪U.starProjection x, (y : E)⟫_𝕜 = ⟪x, (y : E)⟫_𝕜
  rw [U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr y.property]

/-- The algebraic adjoint of the orthogonal projection `E → U` is the inclusion `U → E`.
This is the elementary simplification rule for the adjoints of cross-projections and
self-adjoint compressions, together with `LinearMap.adjoint_comp`. -/
@[simp]
theorem adjoint_orthogonalProjectionOnto_toLinearMap [FiniteDimensional 𝕜 E] :
    LinearMap.adjoint U.orthogonalProjectionOnto.toLinearMap = U.subtype := by
  rw [← U.adjoint_subtype, LinearMap.adjoint_adjoint]

/-- If the zeroth coordinate of `v` in a basis `b` is nonzero, then the orthogonal projections onto
`(𝕜 ∙ v)ᗮ` of the remaining basis vectors span `(𝕜 ∙ v)ᗮ`. -/
theorem span_range_starProjection_orthogonal_basis_succ
    {k : ℕ} (b : Module.Basis (Fin (k + 1)) 𝕜 E) {v : E} (hv : b.repr v 0 ≠ 0) :
    span 𝕜 (Set.range fun j : Fin k ↦ (𝕜 ∙ v)ᗮ.starProjection (b j.succ)) = (𝕜 ∙ v)ᗮ := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    exact starProjection_apply_mem _ _
  intro w hw
  set t := b.repr w 0 / b.repr v 0
  -- `w - t • v` has zeroth coordinate zero, so it is a combination of the other basis vectors.
  have h0 : b.repr (w - t • v) 0 = 0 := by
    simp only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, t]
    field_simp
    ring
  have hd : w - t • v = ∑ j : Fin k, b.repr (w - t • v) j.succ • b j.succ := by
    conv_lhs => rw [← b.sum_repr (w - t • v)]
    rw [Fin.sum_univ_succ, h0, zero_smul, zero_add]
  have hw' : w = ∑ j : Fin k, b.repr (w - t • v) j.succ • (𝕜 ∙ v)ᗮ.starProjection (b j.succ) :=
    calc w = (𝕜 ∙ v)ᗮ.starProjection w := (starProjection_eq_self_iff.mpr hw).symm
      _ = (𝕜 ∙ v)ᗮ.starProjection (w - t • v) + t • (𝕜 ∙ v)ᗮ.starProjection v := by
        rw [← map_smul, ← map_add, sub_add_cancel]
      _ = _ := by
        rw [starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
        conv_lhs => rw [hd]
        simp only [map_sum, map_smul]
  rw [hw']
  exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩)

/-- The orthogonal complement of `K` has the dimension of the quotient by `K`; in particular the
normal space of a hyperplane is a line. -/
theorem finrank_orthogonal_eq_finrank_quotient (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    Module.finrank 𝕜 Kᗮ = Module.finrank 𝕜 (E ⧸ K) :=
  (K.quotientEquivOfIsCompl Kᗮ K.isCompl_orthogonal).finrank_eq.symm

/-- A linear isometry equivalence `e` transports orthogonal projections: projecting `e x` onto
the image of `K` and pairing with `e y` gives the inner product of the projection of `x` onto `K`
with `y`. -/
theorem inner_starProjection_map_apply {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (e : E ≃ₗᵢ[𝕜] E') (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (x y : E) :
    ⟪(K.map (e.toLinearEquiv : E →ₗ[𝕜] E')).starProjection (e x), e y⟫_𝕜 =
      ⟪K.starProjection x, y⟫_𝕜 := by
  rw [starProjection_map_apply, e.symm_apply_apply, e.inner_map_map]

/-- The orthogonal projection onto `(𝕜 ∙ e)ᗮ` sends `x` to `y` exactly when `x` lies on the line
through `y` parallel to `e`. -/
theorem orthogonalProjectionOnto_orthogonal_span_singleton_eq_iff {e : E} (y : (𝕜 ∙ e)ᗮ)
    (x : E) : (𝕜 ∙ e)ᗮ.orthogonalProjectionOnto x = y ↔ ∃ t : 𝕜, (y : E) + t • e = x := by
  constructor
  · intro hx
    have hmem := (𝕜 ∙ e)ᗮ.sub_starProjection_mem_orthogonal x
    rw [orthogonal_orthogonal, starProjection_apply, hx] at hmem
    obtain ⟨t, ht⟩ := mem_span_singleton.1 hmem
    exact ⟨t, by rw [ht]; abel⟩
  · rintro ⟨t, rfl⟩
    rw [map_add, map_smul, orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
      smul_zero, add_zero, orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The norm of the projection of `w` onto the line spanned by `v` is `‖⟪v, w⟫‖ / ‖v‖`. This also
holds for `v = 0`, by the convention `x / 0 = 0`. -/
theorem norm_starProjection_singleton (v w : E) :
    ‖(𝕜 ∙ v).starProjection w‖ = ‖⟪v, w⟫_𝕜‖ / ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity)]
  field_simp

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (R : Submodule ℝ F) [R.HasOrthogonalProjection]

/-- Pythagoras for the squared distance from `b + c`, where `b ∈ R` and `c ∈ Rᗮ`: the
components of `v - (b + c)` along `R` and `Rᗮ` are `P v - b` and `v - P v - c`, where `P` is the
orthogonal projection onto `R`. -/
theorem norm_sub_add_sq_of_mem_of_mem_orthogonal (v : F) {b c : F} (hb : b ∈ R) (hc : c ∈ Rᗮ) :
    ‖v - (b + c)‖ ^ 2 = ‖R.starProjection v‖ ^ 2 + ‖v - R.starProjection v - c‖ ^ 2 -
      2 * ⟪b, R.starProjection v⟫_ℝ + ‖b‖ ^ 2 := by
  have hperp : v - R.starProjection v - c ∈ Rᗮ :=
    Rᗮ.sub_mem (R.sub_starProjection_mem_orthogonal v) hc
  have hsplit : v - (b + c) = (R.starProjection v - b) + (v - R.starProjection v - c) := by abel
  rw [hsplit, norm_add_sq_real,
    R.inner_right_of_mem_orthogonal (R.sub_mem (R.starProjection_apply_mem v) hb) hperp,
    norm_sub_sq_real, real_inner_comm]
  ring

/-- The squared norm of the orthogonal projection `P` onto `R` is the quadratic form of `P`:
`‖P v‖² = ⟪P v, v⟫`. -/
theorem norm_sq_starProjection_eq_inner (v : F) :
    ‖R.starProjection v‖ ^ 2 = ⟪R.starProjection v, v⟫_ℝ := by
  rw [← RCLike.re_to_real (x := ⟪_, _⟫_ℝ), R.re_inner_starProjection_eq_normSq,
    starProjection_apply, norm_coe]

omit R [R.HasOrthogonalProjection] in
/-- The inner product of the components of `v` and `w` orthogonal to a vector `u`:
`⟪v - P_u v, w - P_u w⟫ = ⟪v, w⟫ - ⟪v, u⟫ * ⟪w, u⟫ / ‖u‖²`. Holds for `u = 0` as well by the
division-by-zero convention `x / 0 = 0`. -/
theorem inner_sub_starProjection_singleton (u v w : F) :
    ⟪v - (ℝ ∙ u).starProjection v, w - (ℝ ∙ u).starProjection w⟫_ℝ =
      ⟪v, w⟫_ℝ - ⟪v, u⟫_ℝ * ⟪w, u⟫_ℝ / ‖u‖ ^ 2 := by
  have hperp : ⟪v - (ℝ ∙ u).starProjection v, (ℝ ∙ u).starProjection w⟫_ℝ = 0 :=
    (ℝ ∙ u).starProjection_inner_eq_zero v _ ((ℝ ∙ u).starProjection_apply_mem w)
  rw [inner_sub_right, hperp, sub_zero, inner_sub_left, Submodule.starProjection_singleton]
  simp only [RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left, real_inner_comm u v,
    real_inner_comm u w]
  ring

/-- For the orthogonal projection `P` onto a line, `⟪P x, y⟫ ⟪P y, z⟫ = ⟪P y, y⟫ ⟪P x, z⟫`: if `n`
spans the line, both sides are `⟪n, x⟫ ⟪n, y⟫² ⟪n, z⟫ / ‖n‖⁴`. In particular, lying strictly on the
same side of the orthogonal hyperplane is a transitive relation. -/
theorem inner_starProjection_mul_inner_starProjection_of_finrank_eq_one (L : Submodule ℝ F)
    [L.HasOrthogonalProjection] (hL : Module.finrank ℝ L = 1) (x y z : F) :
    ⟪L.starProjection x, y⟫_ℝ * ⟪L.starProjection y, z⟫_ℝ =
      ⟪L.starProjection y, y⟫_ℝ * ⟪L.starProjection x, z⟫_ℝ := by
  obtain ⟨n, hnL, hn⟩ := L.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at hL)
  obtain rfl := eq_span_singleton_of_mem_of_finrank_eq_one hL hnL hn
  simp only [starProjection_singleton, real_inner_smul_left, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- For the orthogonal projection `P` onto a line, `⟪P x, y⟫² = ⟪P x, x⟫ ⟪P y, y⟫`. In particular
`⟪P x, y⟫` vanishes exactly when `x` or `y` is orthogonal to the line. -/
theorem inner_starProjection_sq_of_finrank_eq_one (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    (hL : Module.finrank ℝ L = 1) (x y : F) :
    ⟪L.starProjection x, y⟫_ℝ ^ 2 = ⟪L.starProjection x, x⟫_ℝ * ⟪L.starProjection y, y⟫_ℝ := by
  have h := L.inner_starProjection_mul_inner_starProjection_of_finrank_eq_one hL x y x
  have hyx : ⟪L.starProjection y, x⟫_ℝ = ⟪L.starProjection x, y⟫_ℝ := by
    rw [inner_starProjection_left_eq_right, real_inner_comm]
  rw [hyx] at h
  rw [sq, h, mul_comm]

end Real

section Commute

/-- If an additive map `T` vanishes on `Uᗮ`, then `T (U.starProjection x) = T x` for every `x`. -/
theorem apply_starProjection_eq_of_forall_mem_orthogonal
    {F : Type*} [AddZeroClass F] {G : Type*} [FunLike G E F] [AddHomClass G E F]
    {U : Submodule 𝕜 E} [U.HasOrthogonalProjection] {T : G}
    (hker : ∀ x ∈ Uᗮ, T x = 0) (x : E) : T (U.starProjection x) = T x := by
  have h := congrArg T (sub_add_cancel x (U.starProjection x))
  rwa [map_add, hker _ (U.sub_starProjection_mem_orthogonal x), zero_add] at h

/-- A bilinear map `B` vanishing whenever either argument lies in `K` takes the same values on
vectors and on their projections onto `Kᗮ`: `B (P_{Kᗮ} x) (P_{Kᗮ} y) = B x y`. -/
theorem apply_starProjection_orthogonal_apply_starProjection_orthogonal
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {K : Submodule 𝕜 E} [K.HasOrthogonalProjection] {B : E →L[𝕜] E →L[𝕜] F}
    (hleft : ∀ k ∈ K, ∀ y, B k y = 0) (hright : ∀ k ∈ K, ∀ x, B x k = 0) (x y : E) :
    B (Kᗮ.starProjection x) (Kᗮ.starProjection y) = B x y := by
  rw [Kᗮ.apply_starProjection_eq_of_forall_mem_orthogonal (T := B) fun k hk ↦
      ContinuousLinearMap.ext (hleft k (K.orthogonal_orthogonal ▸ hk)),
    Kᗮ.apply_starProjection_eq_of_forall_mem_orthogonal (T := B x) fun k hk ↦
      hright k (K.orthogonal_orthogonal ▸ hk) x]

/-- A bounded operator vanishing on `Uᗮ` is fixed by right multiplication by `U.starProjection`. -/
theorem mul_starProjection_eq_self {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    {T : E →L[𝕜] E} (hker : ∀ x ∈ Uᗮ, T x = 0) : T * U.starProjection = T := by
  ext x
  simpa only [_root_.mul_apply_eq_comp] using
    U.apply_starProjection_eq_of_forall_mem_orthogonal hker x

/-- `T * U.starProjection` vanishes exactly when the bounded operator `T` vanishes on `U`. -/
theorem mul_starProjection_eq_zero_iff {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    {T : E →L[𝕜] E} : T * U.starProjection = 0 ↔ ∀ u ∈ U, T u = 0 :=
  ⟨fun h u hu ↦ by simpa [U.starProjection_eq_self_iff.2 hu] using congr($h u),
    fun h ↦ ContinuousLinearMap.ext fun x ↦ h _ (U.starProjection_apply_mem x)⟩

/-- An operator into `E` is fixed by left composition with `U.starProjection` exactly when its
range lies in `U`. -/
theorem starProjection_comp_eq_self_iff {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace F] {U : Submodule 𝕜 E} [U.HasOrthogonalProjection] {T : F →L[𝕜] E} :
    U.starProjection ∘L T = T ↔ T.range ≤ U := by
  refine ⟨?_, fun hT ↦ ContinuousLinearMap.ext fun x ↦
    U.starProjection_eq_self_iff.mpr (hT ⟨x, rfl⟩)⟩
  rintro hT _ ⟨x, rfl⟩
  rw [← hT]
  exact U.starProjection_apply_mem _

/-- A bounded operator commutes with `Uᗮ.starProjection` if and only if it commutes with
`U.starProjection`. -/
@[simp]
theorem commute_starProjection_orthogonal_iff {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    {y : E →L[𝕜] E} : Commute Uᗮ.starProjection y ↔ Commute U.starProjection y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (Commute.one_left y).sub_left h
    rwa [U.starProjection_orthogonal', sub_sub_cancel] at h'
  · rw [U.starProjection_orthogonal']
    exact (Commute.one_left y).sub_left h

/-- A bounded operator commuting with `U.starProjection` leaves `U` invariant. -/
theorem apply_mem_of_commute_starProjection {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    {y : E →L[𝕜] E} (hy : Commute U.starProjection y) {x : E} (hx : x ∈ U) :
    y x ∈ U := by
  rw [← U.starProjection_eq_self_iff, hy.apply_apply, U.starProjection_eq_self_iff.2 hx]

end Commute

/-- The kernel of `(1 - P_W) ∘L T` is the preimage `W.comap T`. -/
theorem ker_one_sub_starProjection_comp {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace F] (W : Submodule 𝕜 E) [W.HasOrthogonalProjection] (T : F →L[𝕜] E) :
    ((1 - W.starProjection) ∘L T).ker = W.comap (T : F →ₗ[𝕜] E) := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    _root_.sub_apply, one_apply_eq_self, Submodule.mem_comap, sub_eq_zero]
  exact eq_comm.trans W.starProjection_eq_self_iff

/-- The orthogonal projection onto `(ker ((1 - P_U) * P_V))ᗮ` is `P_V - P_{U ⊓ V}`. -/
theorem starProjection_orthogonal_ker_one_sub_mul [CompleteSpace E]
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [(U ⊓ V).HasOrthogonalProjection] :
    ((1 - U.starProjection) * V.starProjection).kerᗮ.starProjection =
      V.starProjection - (U ⊓ V).starProjection := by
  set x : E →L[𝕜] E := (1 - U.starProjection) * V.starProjection
  set r : E →L[𝕜] E := V.starProjection - (U ⊓ V).starProjection
  have hcomp' : (U ⊓ V).starProjection * V.starProjection = (U ⊓ V).starProjection := by
    rw [ContinuousLinearMap.mul_def]
    exact Submodule.starProjection_comp_starProjection_of_le inf_le_right
  have hr : IsStarProjection r :=
    isStarProjection_starProjection.sub_of_mul_eq_left isStarProjection_starProjection hcomp'
  have hr_eq : r = (1 - (U ⊓ V).starProjection) * V.starProjection := by
    rw [sub_mul, one_mul, hcomp']
  have hker : x.ker = r.ker := by
    simp only [x, hr_eq, ContinuousLinearMap.mul_def, ker_one_sub_starProjection_comp,
      Submodule.comap_inf]
    exact (inf_of_le_left fun ξ _ => V.starProjection_apply_mem ξ).symm
  obtain ⟨hr_has, hr_eq_proj⟩ := isStarProjection_iff_eq_starProjection_range.mp hr
  have hker_r : r.ker = r.rangeᗮ := by
    conv_lhs => rw [hr_eq_proj]
    exact Submodule.ker_starProjection r.range
  refine IsStarProjection.ext isStarProjection_starProjection hr ?_
  rw [Submodule.range_starProjection, hker, hker_r, Submodule.orthogonal_orthogonal]

end Submodule

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Composing with the projection onto a subspace of rank at most `n` has rank at most `n`.
The target needs only a topology and a module structure; no target norm is used. -/
theorem rank_comp_starProjection_le {F : Type*} [TopologicalSpace F] [AddCommMonoid F]
    [Module 𝕜 F] (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    [V.HasOrthogonalProjection] (hV : Module.rank 𝕜 V ≤ n) :
    (T ∘L V.starProjection).rank ≤ n := by
  rw [toLinearMap_comp]
  exact Cardinal.lift_le_natCast_iff.mp <|
    (V.lift_rank_comp_starProjection_le (T : E →ₗ[𝕜] F)).trans (by simpa using hV)

/-- The orthogonal projection onto the closure of the range of `a` lies under a star projection
`r` exactly when `r` fixes `a`: `r * a = a`. -/
theorem starProjection_topologicalClosure_range_le_iff [CompleteSpace E] {r : E →L[𝕜] E}
    (hr : IsStarProjection r) (a : E →L[𝕜] E) :
    a.range.topologicalClosure.starProjection ≤ r ↔ r * a = a := by
  have hclosed := IsIdempotentElem.isClosed_range hr.isIdempotentElem
  obtain ⟨_, hr'⟩ := isStarProjection_iff_eq_starProjection_range.1 hr
  rw [hr', Submodule.starProjection_le_starProjection_iff, mul_def,
    Submodule.starProjection_comp_eq_self_iff]
  exact ⟨(Submodule.le_topologicalClosure _).trans,
    fun h => Submodule.topologicalClosure_minimal _ h hclosed⟩

end ContinuousLinearMap

/-- The range of the complementary projection `1 - P` of a star projection `P` is the orthogonal
complement of the range of `P`. -/
theorem IsStarProjection.range_one_sub {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {P : E →L[𝕜] E} (hP : IsStarProjection P) :
    LinearMap.range (1 - (P : E →ₗ[𝕜] E)) = P.rangeᗮ := by
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  rw [h, Submodule.range_one_sub_starProjection, Submodule.range_starProjection]

/-- The kernel of a sum of two star projections is contained in the kernel of the first one. -/
theorem IsStarProjection.ker_add_le_ker_left {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {p q : E →L[𝕜] E} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : (p + q).ker ≤ p.ker := by
  rw [ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection] at hp hq
  rw [ContinuousLinearMap.toLinearMap_add, hp.isPositive.ker_add hq.isPositive]
  exact inf_le_left

/-- The kernel of a sum of two star projections is contained in the kernel of the second one. -/
theorem IsStarProjection.ker_add_le_ker_right {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {p q : E →L[𝕜] E} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : (p + q).ker ≤ q.ker := by
  rw [add_comm]
  exact hq.ker_add_le_ker_left hp

namespace Submodule

open InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The orthogonal projection onto `𝕜 ∙ v` is the rank-one operator of `v` scaled by
`‖v‖⁻²`. -/
theorem starProjection_span_singleton_eq_inv_norm_sq_smul_rankOne (v : E) :
    (𝕜 ∙ v).starProjection = (‖v‖ ^ 2 : 𝕜)⁻¹ • rankOne 𝕜 v v := by
  ext1 x
  rw [starProjection_singleton]
  simp [div_eq_inv_mul, mul_smul]

section OrthogonalFamily

open Finset

/-- The projection onto the span of a finite pairwise-orthogonal family is the sum of
its scalar projections. Zero vectors are allowed and contribute zero. -/
theorem starProjection_eq_sum_of_pairwise_orthogonal
    {ι : Type*} [Fintype ι] (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0)
    (hU : Submodule.span 𝕜 (Set.range v) = U) (M : E) :
    U.starProjection M =
      ∑ i, (⟪v i, M⟫_𝕜 / ⟪v i, v i⟫_𝕜) • v i := by
  classical
  subst hU
  let c (i : ι) : 𝕜 := ⟪v i, M⟫_𝕜 / ⟪v i, v i⟫_𝕜
  have hc (i : ι) : ⟪v i, M⟫_𝕜 = c i * ⟪v i, v i⟫_𝕜 := by
    by_cases h : ⟪v i, v i⟫_𝕜 = 0
    · have hi : v i = 0 := inner_self_eq_zero.mp h
      rw [hi, inner_zero_left, inner_zero_right, mul_zero]
    · exact (div_mul_cancel₀ _ h).symm
  let P := ∑ j, c j • v j
  have hsum (i : ι) : ∑ j, c j * ⟪v i, v j⟫_𝕜 = c i * ⟪v i, v i⟫_𝕜 := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [hv hji.symm, mul_zero]
    · simp
  have hgen (i : ι) : ⟪M - P, v i⟫_𝕜 = 0 := by
    apply inner_eq_zero_symm.mpr
    simp only [P, inner_sub_right, inner_sum, inner_smul_right]
    rw [hsum, hc, sub_self]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (v := P) ?_ ?_
  · exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro N hN
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hN
    simp only [inner_sum, inner_smul_right, hgen, mul_zero, sum_const_zero]

end OrthogonalFamily


end Submodule

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Conjugating the orthogonal projection onto `V` by a linear isometry equivalence `e` gives the
orthogonal projection onto the image of `V` under `e`. -/
theorem conjStarAlgEquiv_starProjection (e : E ≃ₗᵢ[𝕜] F) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] :
    e.conjStarAlgEquiv V.starProjection =
      (V.map (e.toLinearEquiv : E →ₗ[𝕜] F)).starProjection := by
  ext x
  simpa using (Submodule.starProjection_map_apply e V x).symm

end LinearIsometryEquiv

namespace ClosedSubmodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If a closed subspace admits an orthogonal projection, so does its orthogonal complement. -/
instance instHasOrthogonalProjectionOrthogonal (U : ClosedSubmodule 𝕜 E)
    [U.toSubmodule.HasOrthogonalProjection] : Uᗮ.toSubmodule.HasOrthogonalProjection := by
  rw [toSubmodule_orthogonal_eq]
  infer_instance

end ClosedSubmodule
