/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Transport of faces along a linear embedding

When an embedding identifies a cone with a face of another cone, its faces correspond
to the faces of the target contained in the image. This lets one read incidence relations
in either ambient space.
-/

public section

namespace PointedCone.IsFaceOf

variable {R V W : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]
  {C : PointedCone R V} {D : PointedCone R W} {f : V →ₗ[R] W}

/-- The face lattice of the source identifies with the lower interval of the image face. -/
def faceOrderIso (h : (C.map f).IsFaceOf D) (hf : Function.Injective f) :
    C.Face ≃o Set.Iic (⟨_, h⟩ : D.Face) := by
  have image (G : Set.Iic (⟨_, h⟩ : D.Face)) :
      (G.val.toPointedCone.comap f).map f = G.val.toPointedCone := by
    apply Submodule.map_comap_eq_of_le (f := (f : V →ₗ[Nonneg R] W))
    exact le_trans (Face.toPointedCone_le_toPointedCone.mpr G.property)
      LinearMap.map_le_range
  exact
    { toFun := fun F ↦
        let hF := F.isFaceOf.map f hf
        ⟨⟨_, hF.trans h⟩, Face.toPointedCone_le_toPointedCone.mp hF.le⟩
      invFun := fun G ↦ ⟨G.val.toPointedCone.comap f, by
        apply IsFaceOf.of_map_injective hf
        rw [image G]
        exact (G.val.isFaceOf.isFaceOf_iff_le h).2
          (Face.toPointedCone_le_toPointedCone.mpr G.property)⟩
      left_inv := fun F ↦ PointedCone.Face.ext fun x ↦
        Set.ext_iff.mp (Set.preimage_image_eq (F.toPointedCone : Set V) hf) x
      right_inv := fun G ↦ Subtype.ext (PointedCone.Face.ext fun x ↦
        SetLike.ext_iff.mp (image G) x)
      map_rel_iff' := fun {F G} ↦ by
        rw [Subtype.mk_le_mk, ← Face.toPointedCone_le_toPointedCone,
          ← Face.toPointedCone_le_toPointedCone]
        exact Submodule.map_le_map_iff_of_injective (f := (f : V →ₗ[Nonneg R] W)) hf
          F.toPointedCone G.toPointedCone }

@[simp]
theorem faceOrderIso_apply (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (F : C.Face) :
    ((h.faceOrderIso hf F).val).toPointedCone = F.toPointedCone.map f := (rfl)

@[simp]
theorem faceOrderIso_symm_apply (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (G : Set.Iic (⟨_, h⟩ : D.Face)) :
    ((h.faceOrderIso hf).symm G).toPointedCone = G.val.toPointedCone.comap f := (rfl)

@[simp]
theorem mem_faceOrderIso (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (F : C.Face) {y : W} :
    y ∈ (h.faceOrderIso hf F).val ↔ ∃ x ∈ F, f x = y := by
  rw [← Face.mem_toPointedCone, faceOrderIso_apply, mem_map]
  simp only [Face.mem_toPointedCone]

@[simp]
theorem mem_faceOrderIso_symm (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (G : Set.Iic (⟨_, h⟩ : D.Face)) {x : V} :
    x ∈ (h.faceOrderIso hf).symm G ↔ f x ∈ G.val := by
  rw [← Face.mem_toPointedCone, faceOrderIso_symm_apply, mem_comap, Face.mem_toPointedCone]

/-- The face correspondence preserves the dimension of each face. -/
@[simp]
theorem faceOrderIso_finrank_span (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (F : C.Face) :
    Module.finrank R (Submodule.span R ((h.faceOrderIso hf F).val.toPointedCone : Set W)) =
      Module.finrank R (Submodule.span R (F.toPointedCone : Set V)) := by
  rw [faceOrderIso_apply, PointedCone.coe_map, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective _ hf _).finrank_eq.symm

end PointedCone.IsFaceOf
