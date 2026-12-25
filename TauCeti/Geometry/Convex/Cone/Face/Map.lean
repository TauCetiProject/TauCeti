/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Convex.Cone.Basic

/-!
# Transport of faces along a linear embedding

When an embedding identifies a cone with a face of another cone, its faces correspond
to the faces of the target contained in the image. This lets one read incidence relations
in either ambient space.

Faces are also transported along a linear map that is injective only on the span of a cone
(`PointedCone.isFaceOf_map_iff_of_injOn`): such a map restricts to a linear isomorphism of that
span onto its image, which is all the face relation sees. A typical case is the projection of a
cone in `V × ℝ` whose span meets the vertical line `0 × ℝ` only in `0`.
-/

public section

namespace PointedCone.IsFaceOf

variable {R V W : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]
  {C : PointedCone R V} {D : PointedCone R W} {f : V →ₗ[R] W}

/-- The composite maps the source onto a face when the second map is injective. -/
theorem map_comp {U : Type*} [AddCommMonoid U] [Module R U] {B : PointedCone R U}
    {g : U →ₗ[R] V} (hf : (C.map f).IsFaceOf D) (hg : (B.map g).IsFaceOf C)
    (hinj : Function.Injective f) : (B.map (f.comp g)).IsFaceOf D := by
  rw [← PointedCone.map_map]
  exact (hg.map f hinj).trans hf

private theorem image_comap_face (h : (C.map f).IsFaceOf D)
    (G : Set.Iic (⟨_, h⟩ : D.Face)) :
    (G.val.toPointedCone.comap f).map f = G.val.toPointedCone := by
  have hle : G.val.toPointedCone ≤ C.map f :=
    Face.toPointedCone_le_toPointedCone.mpr G.property
  apply map_comap_eq_of_le_range
  rw [LinearMap.coe_range]
  exact (SetLike.coe_subset_coe.mpr hle).trans (by
    rw [PointedCone.coe_map]
    exact Set.image_subset_range _ _)

/-- The face lattice of the source identifies with the lower interval of the image face. -/
def faceOrderIso (h : (C.map f).IsFaceOf D) (hf : Function.Injective f) :
    C.Face ≃o Set.Iic (⟨_, h⟩ : D.Face) where
  toFun F :=
    let hF := F.isFaceOf.map f hf
    ⟨⟨_, hF.trans h⟩, Face.toPointedCone_le_toPointedCone.mp hF.le⟩
  invFun G := ⟨G.val.toPointedCone.comap f, by
    apply IsFaceOf.of_map_injective hf
    rw [image_comap_face h G]
    exact (G.val.isFaceOf.isFaceOf_iff_le h).2
      (Face.toPointedCone_le_toPointedCone.mpr G.property)⟩
  left_inv F := by
    apply PointedCone.Face.ext
    intro x
    rw [← Face.mem_toPointedCone, ← Face.mem_toPointedCone]
    exact (mem_comap.trans (mem_map.trans hf.mem_set_image))
  right_inv G := Subtype.ext (PointedCone.Face.ext fun x ↦
    SetLike.ext_iff.mp (image_comap_face h G) x)
  map_rel_iff' {F G} := by
    rw [Subtype.mk_le_mk, ← Face.toPointedCone_le_toPointedCone,
      ← Face.toPointedCone_le_toPointedCone]
    exact PointedCone.map_le_map_iff_of_injective hf

@[simp]
theorem toPointedCone_faceOrderIso (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (F : C.Face) :
    ((h.faceOrderIso hf F).val).toPointedCone = F.toPointedCone.map f := (rfl)

@[simp]
theorem toPointedCone_faceOrderIso_symm (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (G : Set.Iic (⟨_, h⟩ : D.Face)) :
    ((h.faceOrderIso hf).symm G).toPointedCone = G.val.toPointedCone.comap f := (rfl)

@[simp]
theorem mem_faceOrderIso (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (F : C.Face) {y : W} :
    y ∈ (h.faceOrderIso hf F).val ↔ ∃ x ∈ F, f x = y := by
  rw [← Face.mem_toPointedCone, toPointedCone_faceOrderIso, mem_map]
  simp only [Face.mem_toPointedCone]

@[simp]
theorem mem_faceOrderIso_symm (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (G : Set.Iic (⟨_, h⟩ : D.Face)) {x : V} :
    x ∈ (h.faceOrderIso hf).symm G ↔ f x ∈ G.val := by
  rw [← Face.mem_toPointedCone, toPointedCone_faceOrderIso_symm, mem_comap, Face.mem_toPointedCone]

/-- The face correspondence preserves the dimension of each face. -/
@[simp]
theorem finrank_span_faceOrderIso (h : (C.map f).IsFaceOf D) (hf : Function.Injective f)
    (F : C.Face) :
    Module.finrank R (Submodule.span R ((h.faceOrderIso hf F).val.toPointedCone : Set W)) =
      Module.finrank R (Submodule.span R (F.toPointedCone : Set V)) := by
  rw [toPointedCone_faceOrderIso, PointedCone.coe_map, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective _ hf _).finrank_eq.symm

end PointedCone.IsFaceOf

namespace PointedCone

variable {R V W : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {C F : PointedCone R V} {f : V →ₗ[R] W}

/-- For a subcone `F` of `C` and a linear map `f` injective on the span of `C`, the image of `F`
is a face of the image of `C` exactly when `F` is a face of `C`. This generalises
`PointedCone.isFaceOf_map_iff`, which asks `f` to be injective everywhere. -/
theorem isFaceOf_map_iff_of_injOn (hf : Set.InjOn f (Submodule.span R (C : Set V)))
    (hFC : F ≤ C) : (F.map f).IsFaceOf (C.map f) ↔ F.IsFaceOf C := by
  have hC : ∀ {x : V}, x ∈ C → x ∈ (Submodule.span R (C : Set V) : Set V) :=
    fun hx ↦ Submodule.subset_span hx
  constructor
  · intro h
    refine ⟨hFC, fun {x y a} hx hy ha hxy ↦ ?_⟩
    have hmem : a • f x + f y ∈ F.map f := ⟨a • x + y, hxy, by simp⟩
    obtain ⟨z, hz, hzx⟩ := h.mem_of_smul_add_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hmem
    rwa [← hf (hC (hFC hz)) (hC hx) hzx]
  · intro h
    refine ⟨Submodule.map_mono hFC, ?_⟩
    rintro _ _ a ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha ⟨z, hz, hzxy⟩
    have hxy : a • x + y ∈ C := C.add_mem (PointedCone.smul_mem C ha.le hx) hy
    dsimp at hzxy
    rw [← map_smul, ← map_add] at hzxy
    exact ⟨x, h.mem_of_smul_add_mem hx hy ha (hf (hC (hFC hz)) (hC hxy) hzxy ▸ hz), rfl⟩

end PointedCone
