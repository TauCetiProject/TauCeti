/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Stiefel.OrientedGrassmannian.Intrinsic
public import TauCeti.Geometry.Manifold.Instances.Stiefel.OrientedGrassmannian.Coordinates
public import TauCeti.Topology.Grassmannian.StarProjection.Basic

/-!
# Forgetting the orientation of the intrinsic Grassmannian

The underlying plane is represented by its orthogonal projection. This map commutes with
isometric coordinates, so the finite orientation double cover gives a two-sheeted covering
of the intrinsic Grassmannian in finite dimension.
-/

public section

noncomputable section

open Module

namespace TauCeti.orientedGrassmannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ+}

section CompleteSpace

variable [CompleteSpace E]

/-- Forget the orientation, representing the underlying plane by its orthogonal projection. -/
def forget (P : orientedGrassmannian E r) : Euclidean.grassmannian ℝ E r :=
  let S := (orientedSubspaceEquiv P).1
  letI := Module.finite_of_rank_eq_nat S.property
  ⟨S.val.starProjection,
    Euclidean.grassmannian.starProjection_mem (finrank_eq_of_rank_eq S.property)⟩

/-- The range of the orientation-forgetting projection is the underlying oriented subspace. -/
@[simp]
theorem range_forget (P : orientedGrassmannian E r) :
    (forget P).val.range = (orientedSubspaceEquiv P).1.val := by
  simp [forget]

/-- Forgetting the orientation of a frame gives the plane spanned by its vectors. -/
theorem range_forget_ofFrame (v : stiefel E r) :
    (forget (ofFrame v)).val.range = Submodule.span ℝ (Set.range v.val) := by
  simp

/-- The finite and intrinsic orientation-forgetting maps form a commuting square in isometric
coordinates. -/
@[simp]
theorem finiteGrassmannianHomeomorph_proj_finiteOrientedGrassmannianHomeomorph {N : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (P : orientedGrassmannian E r) :
    Euclidean.grassmannian.finiteGrassmannianHomeomorph r e
      (finiteOrientedGrassmannianHomeomorph e P).proj =
      forget P := by
  obtain ⟨v, rfl⟩ := surjective_ofFrame P
  apply Euclidean.grassmannian.ext_range
  rw [Euclidean.grassmannian.coe_finiteGrassmannianHomeomorph_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_starProjection, Submodule.range_starProjection,
    range_forget_ofFrame]
  simp only [finiteOrientedGrassmannianHomeomorph_ofFrame,
    finiteOrientedGrassmannian.proj_orientedFrameSpan,
    finiteGrassmannian.toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame,
    stiefel.coe_finiteOrthonormalFrameHomeomorph_apply,
    LinearIsometryEquiv.coe_stiefelHomeomorph_apply, WithLp.toLp_ofLp]
  rw [Submodule.map_span, ← Set.range_comp]
  simp [Function.comp_def]

end CompleteSpace

variable [FiniteDimensional ℝ E]

/-- Forgetting orientation is a covering map in finite dimension. -/
theorem isCoveringMap_forget :
    IsCoveringMap (forget : orientedGrassmannian E r → Euclidean.grassmannian ℝ E r) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have h := isCoveringMap_forget_comp_finiteOrientedGrassmannianHomeomorph (r := r) e
  convert h.homeomorph_comp
    (Euclidean.grassmannian.finiteGrassmannianHomeomorph r e) using 1
  ext P : 1
  simpa only [Function.comp_apply, finiteOrientedGrassmannian.forget_apply] using
    (finiteGrassmannianHomeomorph_proj_finiteOrientedGrassmannianHomeomorph e P).symm

/-- Forgetting orientation is continuous in finite dimension. -/
@[fun_prop]
theorem continuous_forget :
    Continuous (forget : orientedGrassmannian E r → Euclidean.grassmannian ℝ E r) :=
  isCoveringMap_forget.continuous

/-- Each intrinsic unoriented plane has exactly two orientations. -/
theorem encard_preimage_forget_singleton (P : Euclidean.grassmannian ℝ E r) :
    ((forget : orientedGrassmannian E r → Euclidean.grassmannian ℝ E r) ⁻¹' {P}).encard = 2 := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let h := Euclidean.grassmannian.finiteGrassmannianHomeomorph (r : ℕ) e
  have heq : (forget : orientedGrassmannian E r → Euclidean.grassmannian ℝ E r) =
      h ∘ finiteOrientedGrassmannian.forget ∘ finiteOrientedGrassmannianHomeomorph e := by
    funext Q
    simpa only [Function.comp_apply, finiteOrientedGrassmannian.forget_apply] using
      (finiteGrassmannianHomeomorph_proj_finiteOrientedGrassmannianHomeomorph e Q).symm
  have hP : h ⁻¹' {P} = {h.symm P} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact h.toEquiv.eq_symm_apply.symm
  rw [heq, Set.preimage_comp, hP]
  exact encard_preimage_forget_comp_finiteOrientedGrassmannianHomeomorph_singleton e (h.symm P)

end TauCeti.orientedGrassmannian
