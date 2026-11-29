/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.MappingCone
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic

/-!
# Mapping-cone triangles of bounded complexes

The mapping cone of a morphism `φ : K ⟶ L` of bounded cochain complexes is bounded, so Mathlib's
mapping-cone triangle `K ⟶ L ⟶ cone φ ⟶ K⟦1⟧` is a triangle of bounded complexes,
`CochainComplex.Bounded.mappingConeTriangle φ`. Its image in the bounded homotopy category is
distinguished, and every distinguished triangle there is isomorphic to such an image
(`TauCeti.HomotopyCategory.Bounded.mem_distTriang_iff`). This is the bounded counterpart of the
definition of the distinguished triangles of Mathlib's `HomotopyCategory C (.up ℤ)`.

Consequently a functor out of the bounded homotopy category which commutes with the shift is a
triangle functor as soon as it sends the images of bounded mapping-cone triangles to
distinguished triangles (`TauCeti.HomotopyCategory.Bounded.isTriangulated_of_mappingConeTriangle`).
-/

public section

open CategoryTheory Limits Pretriangulated

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

namespace CochainComplex.Bounded

variable {K L : CochainComplex.Bounded C} (φ : K ⟶ L)

/-- The mapping cone of a morphism of bounded cochain complexes, as a bounded complex. -/
noncomputable abbrev mappingCone : CochainComplex.Bounded C :=
  ⟨CochainComplex.mappingCone φ.hom,
    CochainComplex.bounded_mappingCone φ.hom K.property L.property⟩

/-- The mapping-cone triangle `K ⟶ L ⟶ cone φ ⟶ K⟦1⟧` of a morphism of bounded cochain
complexes. Its third morphism is induced by the cocycle `-mappingCone.fst φ`, as in Mathlib's
`CochainComplex.mappingCone.triangle`, which is its image in all cochain complexes
(`CochainComplex.Bounded.ιMapTriangleMappingConeTriangleIso`). -/
noncomputable def mappingConeTriangle : Triangle (CochainComplex.Bounded C) :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle φ
    (CochainComplex.bounded_mappingCone φ.hom K.property L.property)

/-- First vertex of `CochainComplex.Bounded.mappingConeTriangle φ`. -/
@[simp]
lemma mappingConeTriangle_obj₁ : (mappingConeTriangle φ).obj₁ = K :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_obj₁ φ _

/-- Second vertex of `CochainComplex.Bounded.mappingConeTriangle φ`. -/
@[simp]
lemma mappingConeTriangle_obj₂ : (mappingConeTriangle φ).obj₂ = L :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_obj₂ φ _

/-- Third vertex of `CochainComplex.Bounded.mappingConeTriangle φ`. -/
@[simp]
lemma mappingConeTriangle_obj₃ : (mappingConeTriangle φ).obj₃ = mappingCone φ :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_obj₃ φ _

/-- First morphism of `CochainComplex.Bounded.mappingConeTriangle φ`. -/
@[simp]
lemma mappingConeTriangle_mor₁ :
    (mappingConeTriangle φ).mor₁ =
      eqToHom (mappingConeTriangle_obj₁ φ) ≫ φ ≫
        eqToHom (mappingConeTriangle_obj₂ φ).symm :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_mor₁ φ _

/-- Second morphism of `CochainComplex.Bounded.mappingConeTriangle φ`. -/
@[simp]
lemma mappingConeTriangle_mor₂ :
    (mappingConeTriangle φ).mor₂ =
      eqToHom (mappingConeTriangle_obj₂ φ) ≫
        (ObjectProperty.homMk (_root_.CochainComplex.mappingCone.inr φ.hom) :
          L ⟶ mappingCone φ) ≫
        eqToHom (mappingConeTriangle_obj₃ φ).symm :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_mor₂ φ _

/-- Second morphism of `CochainComplex.Bounded.mappingConeTriangle φ` on underlying complexes. -/
lemma mappingConeTriangle_mor₂_hom :
    (mappingConeTriangle φ).mor₂.hom =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₂ φ)) ≫
        _root_.CochainComplex.mappingCone.inr φ.hom ≫
        eqToHom (congrArg ObjectProperty.FullSubcategory.obj
          (mappingConeTriangle_obj₃ φ)).symm :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_mor₂_hom φ _

/-- Third morphism of `CochainComplex.Bounded.mappingConeTriangle φ`. -/
lemma mappingConeTriangle_mor₃ :
    (mappingConeTriangle φ).mor₃ =
      eqToHom (mappingConeTriangle_obj₃ φ) ≫
        (fullyFaithfulι C).preimage
          ((_root_.CochainComplex.mappingCone.triangle φ.hom).mor₃ ≫
            ((ι C).commShiftIso (1 : ℤ)).inv.app K) ≫
        eqToHom (congrArg (·⟦(1 : ℤ)⟧) (mappingConeTriangle_obj₁ φ)).symm :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_mor₃ φ _

/-- Third morphism of `CochainComplex.Bounded.mappingConeTriangle φ` on underlying complexes. -/
@[simp]
lemma mappingConeTriangle_mor₃_hom :
    (mappingConeTriangle φ).mor₃.hom =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ φ)) ≫
        (_root_.CochainComplex.mappingCone.triangle φ.hom).mor₃ ≫
        ((ι C).commShiftIso (1 : ℤ)).inv.app K ≫
        eqToHom (congrArg (fun X ↦ (X⟦(1 : ℤ)⟧).obj)
          (mappingConeTriangle_obj₁ φ)).symm :=
  (_root_.CochainComplex.bounded C).mappingConeTriangle_mor₃_hom φ _

/-- The mapping-cone triangle of a morphism of bounded complexes is Mathlib's mapping-cone
triangle of the underlying morphism of cochain complexes. -/
noncomputable def ιMapTriangleMappingConeTriangleIso :
    (ι C).mapTriangle.obj (mappingConeTriangle φ) ≅
      CochainComplex.mappingCone.triangle φ.hom :=
  (_root_.CochainComplex.bounded C).ιMapTriangleMappingConeTriangleIso φ
    (CochainComplex.bounded_mappingCone φ.hom K.property L.property)

/-- First forward component of `ιMapTriangleMappingConeTriangleIso φ`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₁ :
    (ιMapTriangleMappingConeTriangleIso φ).hom.hom₁ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₁ φ)) :=
  (_root_.CochainComplex.bounded C).ιMapTriangleMappingConeTriangleIso_hom_hom₁ φ _

/-- Second forward component of `ιMapTriangleMappingConeTriangleIso φ`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₂ :
    (ιMapTriangleMappingConeTriangleIso φ).hom.hom₂ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₂ φ)) :=
  (_root_.CochainComplex.bounded C).ιMapTriangleMappingConeTriangleIso_hom_hom₂ φ _

/-- Third forward component of `ιMapTriangleMappingConeTriangleIso φ`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₃ :
    (ιMapTriangleMappingConeTriangleIso φ).hom.hom₃ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ φ)) :=
  (_root_.CochainComplex.bounded C).ιMapTriangleMappingConeTriangleIso_hom_hom₃ φ _

/-- First inverse component of `ιMapTriangleMappingConeTriangleIso φ`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₁ :
    (ιMapTriangleMappingConeTriangleIso φ).inv.hom₁ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₁ φ)).symm :=
  (_root_.CochainComplex.bounded C).ιMapTriangleMappingConeTriangleIso_inv_hom₁ φ _

/-- Second inverse component of `ιMapTriangleMappingConeTriangleIso φ`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₂ :
    (ιMapTriangleMappingConeTriangleIso φ).inv.hom₂ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₂ φ)).symm :=
  (_root_.CochainComplex.bounded C).ιMapTriangleMappingConeTriangleIso_inv_hom₂ φ _

/-- Third inverse component of `ιMapTriangleMappingConeTriangleIso φ`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₃ :
    (ιMapTriangleMappingConeTriangleIso φ).inv.hom₃ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ φ)).symm :=
  (_root_.CochainComplex.bounded C).ιMapTriangleMappingConeTriangleIso_inv_hom₃ φ _

end CochainComplex.Bounded

namespace TauCeti.HomotopyCategory.Bounded

open CochainComplex.Bounded (mappingConeTriangle ιMapTriangleMappingConeTriangleIso)

variable [HasZeroObject C]

/-- The image in the bounded homotopy category of the mapping-cone triangle of a morphism of
bounded complexes is distinguished. -/
theorem quotient_mapTriangle_mappingConeTriangle_mem_distTriang
    {K L : CochainComplex.Bounded C} (φ : K ⟶ L) :
    (quotient C).mapTriangle.obj (mappingConeTriangle φ) ∈
      distTriang (HomotopyCategory.Bounded C) :=
  isomorphic_distinguished _
    (_root_.HomotopyCategory.mappingCone_triangleh_distinguished φ.hom) _
    ((Functor.mapTriangleCompIso (quotient C) (ι C)).symm.app _ ≪≫
      (Functor.mapTriangleIso (quotientCompιIso C)).app _ ≪≫
      (Functor.mapTriangleCompIso (CochainComplex.Bounded.ι C)
        (_root_.HomotopyCategory.quotient C (.up ℤ))).app _ ≪≫
      (_root_.HomotopyCategory.quotient C (.up ℤ)).mapTriangle.mapIso
        (ιMapTriangleMappingConeTriangleIso φ))

/-- A triangle in the bounded homotopy category is distinguished exactly when it is isomorphic to
the image of the mapping-cone triangle of a morphism of bounded complexes. -/
theorem mem_distTriang_iff (T : Triangle (HomotopyCategory.Bounded C)) :
    T ∈ distTriang (HomotopyCategory.Bounded C) ↔
      ∃ (K L : CochainComplex.Bounded C) (φ : K ⟶ L),
        Nonempty (T ≅ (quotient C).mapTriangle.obj (mappingConeTriangle φ)) := by
  refine ⟨fun hT ↦ ?_, fun ⟨K, L, φ, ⟨e⟩⟩ ↦ isomorphic_distinguished _
    (quotient_mapTriangle_mappingConeTriangle_mem_distTriang φ) _ e⟩
  let e₁ := (quotient C).objObjPreimageIso T.obj₁
  let e₂ := (quotient C).objObjPreimageIso T.obj₂
  obtain ⟨φ, hφ⟩ := (quotient C).map_surjective (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT
    (quotient_mapTriangle_mappingConeTriangle_mem_distTriang φ)
    (Arrow.isoMk
      (e₁.symm ≪≫ (quotient C).mapIso
        (eqToIso (CochainComplex.Bounded.mappingConeTriangle_obj₁ φ)).symm)
      (e₂.symm ≪≫ (quotient C).mapIso
        (eqToIso (CochainComplex.Bounded.mappingConeTriangle_obj₂ φ)).symm)
      (by simp [hφ]))
  exact ⟨_, _, φ, ⟨e⟩⟩

/-- A functor out of the bounded homotopy category which commutes with the shift is a triangle
functor when it sends the image of the mapping-cone triangle of every morphism of bounded
complexes to a distinguished triangle. -/
theorem isTriangulated_of_mappingConeTriangle {D : Type u'} [Category.{v'} D] [HasZeroObject D]
    [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : HomotopyCategory.Bounded C ⥤ D) [F.CommShift ℤ]
    (hF : ∀ {K L : CochainComplex.Bounded C} (φ : K ⟶ L),
      F.mapTriangle.obj ((quotient C).mapTriangle.obj (mappingConeTriangle φ)) ∈ distTriang D) :
    F.IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨K, L, φ, ⟨e⟩⟩ := (mem_distTriang_iff T).1 hT
    exact isomorphic_distinguished _ (hF φ) _ (F.mapTriangle.mapIso e)

end TauCeti.HomotopyCategory.Bounded
