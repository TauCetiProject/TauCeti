/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT 5.6 High, OpenAI GPT-6
-/
module

public import Mathlib.Analysis.InnerProductSpace.Semisimple
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Reducing subspaces of inner-product spaces

A subspace reduces an endomorphism when both it and its orthogonal complement are invariant.
For a symmetric endomorphism, invariance of the subspace alone is enough; in particular a symmetric
endomorphism preserves the orthogonal complement of each of its eigenvectors
(`LinearMap.IsSymmetric.orthogonal_span_singleton_mem_invtSubmodule`). When an orthogonal
projection exists, reduction is equivalently commutation with that projection; in particular the
orthogonal projection onto a subspace invariant under a symmetric endomorphism commutes with it.
More generally, an idempotent whose range and kernel are orthogonal both for the inner product and
for the form of a symmetric endomorphism commutes with that endomorphism
(`LinearMap.IsSymmetric.commute_of_isIdempotentElem`).
A skew-adjoint endomorphism preserves the orthogonal complement of each subspace it preserves
(`Submodule.orthogonal_mem_invtSubmodule_of_inner_map_eq_neg`); in particular so does an
endomorphism preserving the inner product and squaring to `-1`, such as an orthogonal complex
structure (`Submodule.orthogonal_mem_invtSubmodule_of_inner_map_map`).

For a bounded operator `A` on a Hilbert space and a complete subspace invariant under both `A`
and its adjoint, the adjoint of the restriction of `A` is the restriction of the adjoint
(`ContinuousLinearMap.adjoint_restrict`), so the restriction of a normal operator is normal
(`IsStarNormal.restrict`). The restriction of a self-adjoint operator to a complete invariant
subspace is self-adjoint (`IsSelfAdjoint.restrict`). The formula for the adjoint of a restriction
also holds for an endomorphism of a finite-dimensional space and a subspace invariant under it and
its adjoint (`LinearMap.adjoint_restrict`).

A subspace invariant under a star homomorphism into the bounded operators on a Hilbert space is
reducing, so its orthogonal projection commutes with every operator in the image
(`NonUnitalStarAlgHom.commute_starProjection_of_forall_apply_mem`).

For a kernel, `Commute.starProjection_ker` deduces projection commutation
from commutation with the operator and its adjoint. This kernel-projection argument is adapted
from [AtiyahSinger/Analysis/FredholmPaths.lean][fredholm-paths] in Lean-Atiyah-Singer.

[fredholm-paths]: https://github.com/alpha-squared-labs/Lean-Atiyah-Singer/blob/09fc7bab3f9ff606901bde4b5a5580470da63a70/AtiyahSinger/Analysis/FredholmPaths.lean
-/

public section

open Module End

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A subspace is reducing for an endomorphism when both it and its orthogonal complement are
invariant under the endomorphism. -/
def IsReducing (U : Submodule 𝕜 E) (A : Module.End 𝕜 E) : Prop :=
  U ∈ A.invtSubmodule ∧ Uᗮ ∈ A.invtSubmodule

/-- A subspace is reducing exactly when it and its orthogonal complement are invariant. -/
theorem isReducing_iff (U : Submodule 𝕜 E) (A : Module.End 𝕜 E) :
    U.IsReducing A ↔ U ∈ A.invtSubmodule ∧ Uᗮ ∈ A.invtSubmodule :=
  Iff.rfl

/-- A reducing subspace is invariant under the endomorphism. -/
theorem IsReducing.mem_invtSubmodule {U : Submodule 𝕜 E} {A : Module.End 𝕜 E}
    (hU : U.IsReducing A) : U ∈ A.invtSubmodule :=
  hU.1

/-- The orthogonal complement of a reducing subspace is invariant under the endomorphism. -/
theorem IsReducing.orthogonal_mem_invtSubmodule {U : Submodule 𝕜 E} {A : Module.End 𝕜 E}
    (hU : U.IsReducing A) : Uᗮ ∈ A.invtSubmodule :=
  hU.2

/-- The orthogonal complement reduces an endomorphism exactly when the original subspace does. -/
@[simp]
theorem isReducing_orthogonal_iff (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    (A : Module.End 𝕜 E) : Uᗮ.IsReducing A ↔ U.IsReducing A := by
  rw [isReducing_iff, isReducing_iff, orthogonal_orthogonal]
  exact and_comm

/-- A subspace reduces a symmetric endomorphism exactly when it is invariant. -/
theorem _root_.LinearMap.IsSymmetric.isReducing_iff_mem_invtSubmodule {A : Module.End 𝕜 E}
    (hA : A.IsSymmetric) (U : Submodule 𝕜 E) :
    U.IsReducing A ↔ U ∈ A.invtSubmodule :=
  ⟨IsReducing.mem_invtSubmodule, fun hU ↦
    ⟨hU, hA.orthogonalComplement_mem_invtSubmodule hU⟩⟩

/-- A symmetric endomorphism preserves the orthogonal complement of each of its eigenvectors. -/
theorem _root_.LinearMap.IsSymmetric.orthogonal_span_singleton_mem_invtSubmodule
    {A : Module.End 𝕜 E} (hA : A.IsSymmetric) {e : E} {c : 𝕜} (he : A e = c • e) :
    (𝕜 ∙ e)ᗮ ∈ A.invtSubmodule :=
  hA.orthogonalComplement_mem_invtSubmodule <| (mem_invtSubmodule A).2 fun x hx ↦ by
    obtain ⟨d, rfl⟩ := mem_span_singleton.1 hx
    rw [mem_comap, map_smul, he, smul_smul]
    exact smul_mem _ _ (mem_span_singleton_self e)

/-- A subspace admitting an orthogonal projection reduces an endomorphism exactly when its
orthogonal projection commutes with that endomorphism. -/
theorem isReducing_iff_commute_starProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    (A : Module.End 𝕜 E) :
    U.IsReducing A ↔ Commute U.starProjection.toLinearMap A := by
  rw [isReducing_iff]
  simpa only [range_starProjection, ker_starProjection] using
    (LinearMap.IsIdempotentElem.commute_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap U.isIdempotentElem_starProjection)
    (T := A)).symm

open scoped InnerProductSpace in
/-- A skew-adjoint endomorphism preserves the orthogonal complement of every subspace it
preserves: for `w ∈ Uᗮ` and `t ∈ U`, `⟪t, A w⟫ = -⟪A t, w⟫ = 0`. This is the skew-adjoint
counterpart of `LinearMap.IsSymmetric.orthogonalComplement_mem_invtSubmodule`. -/
theorem orthogonal_mem_invtSubmodule_of_inner_map_eq_neg {U : Submodule 𝕜 E}
    {A : Module.End 𝕜 E} (hA : ∀ x y, ⟪A x, y⟫_𝕜 = -⟪x, A y⟫_𝕜)
    (hU : U ∈ A.invtSubmodule) : Uᗮ ∈ A.invtSubmodule := by
  refine (mem_invtSubmodule A).2 fun w hw ↦ ?_
  rw [mem_comap, mem_orthogonal]
  intro t ht
  rw [← neg_neg ⟪t, A w⟫_𝕜, ← hA t w,
    inner_right_of_mem_orthogonal (mem_comap.1 ((mem_invtSubmodule A).1 hU ht)) hw, neg_zero]

open scoped InnerProductSpace in
/-- An endomorphism that preserves the inner product and squares to `-1` is skew-adjoint, since
`⟪A x, y⟫ = ⟪A (A x), A y⟫ = -⟪x, A y⟫`, so it preserves the orthogonal complement of every
subspace it preserves. In particular, an orthogonal complex structure preserves the orthogonal
complement of each of its complex subspaces. -/
theorem orthogonal_mem_invtSubmodule_of_inner_map_map {U : Submodule 𝕜 E} {A : Module.End 𝕜 E}
    (hA : ∀ x y, ⟪A x, A y⟫_𝕜 = ⟪x, y⟫_𝕜) (hA2 : ∀ x, A (A x) = -x)
    (hU : U ∈ A.invtSubmodule) : Uᗮ ∈ A.invtSubmodule :=
  orthogonal_mem_invtSubmodule_of_inner_map_eq_neg
    (fun x y ↦ by rw [← hA (A x) y, hA2, inner_neg_left]) hU

/-- The orthogonal projection onto a subspace invariant under a symmetric endomorphism commutes
with that endomorphism. -/
theorem _root_.LinearMap.IsSymmetric.starProjection_apply_comm {A : Module.End 𝕜 E}
    (hA : A.IsSymmetric) {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (hU : U ∈ A.invtSubmodule) (x : E) : U.starProjection (A x) = A (U.starProjection x) := by
  have h := (U.isReducing_iff_commute_starProjection A).mp
    ((hA.isReducing_iff_mem_invtSubmodule U).mpr hU)
  simpa only [_root_.mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using congr($(h.eq) x)

open scoped InnerProductSpace in
/-- An idempotent endomorphism `p` whose range is orthogonal to its kernel, both for the inner
product and for the form `⟪A ·, ·⟫` of a symmetric endomorphism `A`, commutes with `A`: its range
and its kernel are invariant under `A`. -/
theorem _root_.LinearMap.IsSymmetric.commute_of_isIdempotentElem {A p : Module.End 𝕜 E}
    (hA : A.IsSymmetric) (hp : IsIdempotentElem p) (hpp : ∀ x y, ⟪p x, y - p y⟫_𝕜 = 0)
    (hAp : ∀ x y, ⟪A (p x), y - p y⟫_𝕜 = 0) : Commute p A := by
  refine (LinearMap.IsIdempotentElem.commute_iff hp).mpr
    ⟨(mem_invtSubmodule _).mpr ?_, (mem_invtSubmodule _).mpr ?_⟩
  · -- The component of `A (p x)` in the kernel of `p` is orthogonal to itself.
    rintro _ ⟨x, rfl⟩
    refine ⟨A (p x), (sub_eq_zero.mp (inner_self_eq_zero (𝕜 := 𝕜).mp ?_)).symm⟩
    rw [inner_sub_left, hAp, hpp, sub_zero]
  · -- For `k` in the kernel, `‖p (A k)‖² = ⟪A (p (A k)), k - p k⟫ = 0`.
    intro k hk
    rw [LinearMap.mem_ker] at hk
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    have h := hpp (A k) (A k)
    have hA' := hAp (A k) k
    rw [hk, sub_zero, hA (p (A k)) k] at hA'
    rw [inner_sub_right, sub_eq_zero, hA'] at h
    exact inner_self_eq_zero.mp h.symm


variable {U V : Submodule 𝕜 E} {A : End 𝕜 E}

/-- The zero subspace reduces every endomorphism. -/
@[simp]
theorem isReducing_bot : (⊥ : Submodule 𝕜 E).IsReducing A :=
  ⟨invtSubmodule.bot_mem A, by simp⟩

/-- The whole space reduces every endomorphism. -/
@[simp]
theorem isReducing_top : (⊤ : Submodule 𝕜 E).IsReducing A :=
  ⟨invtSubmodule.top_mem A, by simp⟩

/-- The supremum of a family of reducing subspaces is reducing. -/
theorem IsReducing.iSup {ι : Type*} {U : ι → Submodule 𝕜 E} (hU : ∀ i, (U i).IsReducing A) :
    (⨆ i, U i).IsReducing A := by
  refine ⟨(mem_invtSubmodule_iff_map_le A).mpr ?_, ?_⟩
  · rw [map_iSup]
    exact iSup_mono fun i ↦ (mem_invtSubmodule_iff_map_le A).mp (hU i).1
  · rw [← iInf_orthogonal, End.mem_invtSubmodule, comap_iInf]
    exact iInf_mono fun i ↦ (hU i).2

/-- The span of two reducing subspaces is reducing. -/
theorem IsReducing.sup (hU : U.IsReducing A) (hV : V.IsReducing A) : (U ⊔ V).IsReducing A := by
  rw [sup_eq_iSup]
  exact IsReducing.iSup (Bool.forall_bool.mpr ⟨hV, hU⟩)


end Submodule

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {U : Submodule 𝕜 E}

/-- A subspace with an orthogonal projection reduces a bounded operator `A` exactly when `A`
commutes with the orthogonal projection onto it. -/
theorem isReducing_coe_iff_commute_starProjection [U.HasOrthogonalProjection] {A : E →L[𝕜] E} :
    U.IsReducing A ↔ Commute U.starProjection A := by
  rw [ContinuousLinearMap.IsIdempotentElem.commute_iff (isIdempotentElem_starProjection U),
    isReducing_iff, range_starProjection, ker_starProjection]

end Submodule

open Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {U : Submodule 𝕜 E}

/-- A subspace with an orthogonal projection reduces a bounded operator `A` on a Hilbert space
exactly when it is invariant under both `A` and its adjoint. -/
theorem ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint [CompleteSpace E]
    [U.HasOrthogonalProjection] {A : E →L[𝕜] E} :
    U.IsReducing A ↔
      U ∈ invtSubmodule (A : End 𝕜 E) ∧ U ∈ invtSubmodule (A.adjoint : End 𝕜 E) := by
  rw [isReducing_iff, mem_invtSubmodule_adjoint_iff]

/-- A subspace with an orthogonal projection reduces the adjoint of a bounded operator `A` on a
Hilbert space exactly when it reduces `A`. -/
@[simp]
theorem ContinuousLinearMap.isReducing_adjoint_iff [CompleteSpace E] [U.HasOrthogonalProjection]
    {A : E →L[𝕜] E} : U.IsReducing A.adjoint ↔ U.IsReducing A := by
  rw [isReducing_iff_mem_invtSubmodule_adjoint, isReducing_iff_mem_invtSubmodule_adjoint,
    adjoint_adjoint, and_comm]

/-- A subspace invariant under a star representation `π` on a Hilbert space is reducing: its
orthogonal projection commutes with every operator `π a`. -/
theorem NonUnitalStarAlgHom.commute_starProjection_of_forall_apply_mem {D : Type*}
    [NonUnitalNonAssocSemiring D] [Module 𝕜 D] [Star D] [CompleteSpace E]
    [U.HasOrthogonalProjection] {π : D →⋆ₙₐ[𝕜] (E →L[𝕜] E)} (hU : ∀ a, ∀ x ∈ U, π a x ∈ U)
    (a : D) : Commute U.starProjection (π a) := by
  refine isReducing_coe_iff_commute_starProjection.1
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.2 ⟨hU a, ?_⟩)
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact hU (star a)

/-- A kernel invariant under an operator and its adjoint has a commuting projection. -/
theorem Commute.starProjection_ker [CompleteSpace E] {B T : E →L[𝕜] E}
    (hBT : Commute B T) (hBTstar : Commute B (star T)) :
    Commute B.ker.starProjection T := by
  have hker (S : E →L[𝕜] E) (hBS : Commute B S) :
      B.ker ∈ Module.End.invtSubmodule (S : Module.End 𝕜 E) := by
    intro x hx
    have hBx : B x = 0 := by
      simpa only [ContinuousLinearMap.coe_coe] using LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    calc
      B (S x) = S (B x) := congrArg (fun A : E →L[𝕜] E ↦ A x) hBS.eq
      _ = 0 := by rw [hBx, map_zero]
  apply Submodule.isReducing_coe_iff_commute_starProjection.mp
  exact ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
    ⟨hker T hBT, hker (star T) hBTstar⟩

/-- On a finite-dimensional space, a subspace reduces an endomorphism `A` exactly when it is
invariant under both `A` and its adjoint. -/
theorem Module.End.isReducing_iff_mem_invtSubmodule_adjoint [FiniteDimensional 𝕜 E]
    {A : End 𝕜 E} : U.IsReducing A ↔ U ∈ A.invtSubmodule ∧ U ∈ invtSubmodule A.adjoint := by
  rw [isReducing_iff, End.mem_invtSubmodule_adjoint_iff]

/-- On a finite-dimensional space, a subspace reduces the adjoint of an endomorphism `A` exactly
when it reduces `A`. -/
@[simp]
theorem Module.End.isReducing_adjoint_iff [FiniteDimensional 𝕜 E] {A : End 𝕜 E} :
    U.IsReducing A.adjoint ↔ U.IsReducing A := by
  rw [isReducing_iff_mem_invtSubmodule_adjoint, isReducing_iff_mem_invtSubmodule_adjoint,
    LinearMap.adjoint_adjoint, and_comm]

/-- For a subspace `U` reducing `A`, applying the orthogonal projection onto `Uᗮ` to the
residual `A X - X M` gives the residual of the projected trial map. No symmetry, isometry or
finite-dimensionality hypothesis is needed.

The corresponding DKPS projected-residual statement is in
`ForTauCeti/Analysis/InnerProductSpace/Residual/AngleEmbedding.lean` (Jon Crall and
GPT 5.6 High; Kitware, Apache-2.0). -/
theorem Submodule.IsReducing.sylvester_starProjection_orthogonal_comp
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] {A : E →ₗ[𝕜] E} {U : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] (hU : U.IsReducing A) (X : F →ₗ[𝕜] E) (M : F →ₗ[𝕜] F) :
    A ∘ₗ (Uᗮ.starProjection.toLinearMap ∘ₗ X) -
        (Uᗮ.starProjection.toLinearMap ∘ₗ X) ∘ₗ M =
      Uᗮ.starProjection.toLinearMap ∘ₗ (A ∘ₗ X - X ∘ₗ M) := by
  -- The projection onto `Uᗮ` commutes with `A`, since `Uᗮ` reduces `A` as well.
  have hcomm := (Uᗮ.isReducing_iff_commute_starProjection A).mp
    ((isReducing_orthogonal_iff U A).mpr hU)
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    ← _root_.mul_apply_eq_comp, hcomm.eq]

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {U : Submodule 𝕜 E} [CompleteSpace U] {A : E →L[𝕜] E}

/-- The adjoint of the restriction of a bounded operator `A` to a complete subspace invariant
under both `A` and its adjoint is the restriction of the adjoint. -/
theorem adjoint_restrict (hA : ∀ x ∈ U, A x ∈ U) (hA' : ∀ x ∈ U, adjoint A x ∈ U) :
    adjoint (A.restrict hA) = (adjoint A).restrict hA' :=
  ((eq_adjoint_iff _ _).mpr fun x y ↦ by
    simp only [Submodule.coe_inner, coe_restrict_apply, adjoint_inner_left]).symm

/-- The restriction of a normal operator to a complete subspace invariant under both the operator
and its adjoint is normal. -/
theorem _root_.IsStarNormal.restrict (hN : IsStarNormal A) (hA : ∀ x ∈ U, A x ∈ U)
    (hA' : ∀ x ∈ U, adjoint A x ∈ U) : IsStarNormal (A.restrict hA) := by
  rw [isStarNormal_iff_norm_eq_adjoint, adjoint_restrict hA hA']
  intro x
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_restrict_apply, coe_restrict_apply]
  exact isStarNormal_iff_norm_eq_adjoint.mp hN x

/-- The restriction of a self-adjoint operator to a complete invariant subspace is self-adjoint. -/
theorem _root_.IsSelfAdjoint.restrict (hS : IsSelfAdjoint A) (hA : ∀ x ∈ U, A x ∈ U) :
    IsSelfAdjoint (A.restrict hA) :=
  isSelfAdjoint_iff_isSymmetric.mpr (hS.isSymmetric.restrict_invariant hA)

end ContinuousLinearMap

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {U : Submodule 𝕜 E} {A : E →ₗ[𝕜] E}

/-- The adjoint of the restriction of an endomorphism `A` of a finite-dimensional inner product
space to a subspace invariant under both `A` and its adjoint is the restriction of the adjoint. -/
theorem adjoint_restrict (hA : ∀ x ∈ U, A x ∈ U) (hA' : ∀ x ∈ U, adjoint A x ∈ U) :
    adjoint (A.restrict hA) = (adjoint A).restrict hA' :=
  ((eq_adjoint_iff _ _).mpr fun x y ↦ by
    simp only [Submodule.coe_inner, coe_restrict_apply, adjoint_inner_left]).symm

end LinearMap
