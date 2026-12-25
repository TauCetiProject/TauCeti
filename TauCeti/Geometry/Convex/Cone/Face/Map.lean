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

Every face of the image of a cone under any linear map is the image of a face
(`PointedCone.IsFaceOf.exists_isFaceOf_map_eq`). When the map is injective on the cone, faces of
the cone are exactly the subcones whose images are faces (`PointedCone.isFaceOf_map_iff_of_injOn`)
and inclusions of subcones are reflected (`PointedCone.map_le_map_iff_of_injOn`); injectivity on
the span preserves dimension (`PointedCone.finrank_span_map_of_injOn`). A typical case is the
projection of a cone in `V × ℝ` whose span meets the vertical line `0 × ℝ` only in `0`.
-/

public section

namespace PointedCone

variable {R V W : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {C E F : PointedCone R V} {f : V →ₗ[R] W}

/-- For a subcone `F` of `C` and a linear map `f` injective on `C`, the image of `F` is a face of
the image of `C` exactly when `F` is a face of `C`. This generalises
`PointedCone.isFaceOf_map_iff`, which asks `f` to be injective everywhere. -/
theorem isFaceOf_map_iff_of_injOn (hf : Set.InjOn f (C : Set V)) (hFC : F ≤ C) :
    (F.map f).IsFaceOf (C.map f) ↔ F.IsFaceOf C := by
  constructor
  · intro h
    refine ⟨hFC, fun {x y a} hx hy ha hxy ↦ ?_⟩
    have hmem : a • f x + f y ∈ F.map f := ⟨a • x + y, hxy, by simp⟩
    obtain ⟨z, hz, hzx⟩ := h.mem_of_smul_add_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hmem
    rwa [← hf (hFC hz) hx hzx]
  · intro h
    refine ⟨Submodule.map_mono hFC, ?_⟩
    rintro _ _ a ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha ⟨z, hz, hzxy⟩
    have hxy : a • x + y ∈ C := C.add_mem (PointedCone.smul_mem C ha.le hx) hy
    dsimp at hzxy
    rw [← map_smul, ← map_add] at hzxy
    exact ⟨x, h.mem_of_smul_add_mem hx hy ha (hf (hFC hz) hxy hzxy ▸ hz), rfl⟩

/-- Every face `G` of the image of `C` under a linear map `f` is the image of a face of `C`,
namely of `C ⊓ G.comap f`. -/
theorem IsFaceOf.exists_isFaceOf_map_eq {G : PointedCone R W} (hG : G.IsFaceOf (C.map f)) :
    ∃ F : PointedCone R V, F.IsFaceOf C ∧ F.map f = G := by
  refine ⟨C ⊓ G.comap f, ?_, le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right)
    fun y hy ↦ ?_⟩
  · refine ⟨inf_le_left, fun {x y a} hx hy ha hxy ↦ ⟨hx, ?_⟩⟩
    exact hG.mem_of_smul_add_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha (by simpa using hxy.2)
  · obtain ⟨x, hx, rfl⟩ := hG.le hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- A linear map injective on `C` reflects inclusions between subcones of `C`. -/
theorem map_le_map_iff_of_injOn (hf : Set.InjOn f (C : Set V)) (hEC : E ≤ C) (hFC : F ≤ C) :
    E.map f ≤ F.map f ↔ E ≤ F := by
  simpa only [← coe_map, SetLike.coe_subset_coe] using hf.image_subset_image_iff hEC hFC

/-- A linear map injective on the span of `C` preserves the dimension of `C`. -/
theorem finrank_span_map_of_injOn (hf : Set.InjOn f (Submodule.span R (C : Set V))) :
    Module.finrank R (Submodule.span R ((C.map f : PointedCone R W) : Set W)) =
      Module.finrank R (Submodule.span R (C : Set V)) := by
  rw [coe_map, ← Submodule.map_span, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj fun x y hxy ↦ Subtype.ext (hf x.property y.property hxy)

end PointedCone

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
  rw [toPointedCone_faceOrderIso]
  exact finrank_span_map_of_injOn hf.injOn

end PointedCone.IsFaceOf
