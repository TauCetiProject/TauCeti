/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# Mapping cones and distinguished triangles in the derived category

A square of quasi-isomorphisms of cochain complexes in an abelian category, commuting up to a
homotopy, induces a quasi-isomorphism of mapping cones
(`CochainComplex.mappingCone.quasiIso_mapOfHomotopy`); in particular so does a commutative square
(`CochainComplex.mappingCone.quasiIso_map`). This is the five lemma for the morphism of
distinguished triangles in the derived category induced by the square.

The corresponding instance for mapping cocones follows by shifting the cone by `-1`.

A functor from a derived category to a pretriangulated category that commutes with shifts is
triangulated if it sends mapping cone triangles to distinguished triangles
(`CategoryTheory.Functor.isTriangulated_of_map_mappingCone_triangle_distinguished`). Between
derived categories, it is enough that a shift-commuting functor on complexes computes it,
preserves mapping cone triangles up to isomorphism and has a shift-compatible comparison
(`CategoryTheory.Functor.isTriangulated_of_mapTriangle_mappingCone_triangle`).
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C]

/-- **Five lemma for mapping cones.** The map of mapping cones induced by a square of
quasi-isomorphisms that commutes up to a homotopy `H` is a quasi-isomorphism: in the derived
category it is the third component of a morphism of distinguished triangles whose first two
components are isomorphisms. -/
instance quasiIso_mapOfHomotopy {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} {φ₁ : K₁ ⟶ L₁}
    {φ₂ : K₂ ⟶ L₂} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂))
    [QuasiIso a] [QuasiIso b] : QuasiIso (mapOfHomotopy H) := by
  let _ := HasDerivedCategory.standard C
  have e := DerivedCategory.quotientCompQhIso C
  have h₁ : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C _).map a)) :=
    (NatIso.isIso_map_iff e a).2 inferInstance
  have h₂ : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C _).map b)) :=
    (NatIso.isIso_map_iff e b).2 inferInstance
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← NatIso.isIso_map_iff e]
  exact Pretriangulated.isIso₃_of_isIso₁₂
    (DerivedCategory.Qh.mapTriangle.map (trianglehMapOfHomotopy H))
    (DerivedCategory.Qh.map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished φ₁))
    (DerivedCategory.Qh.map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished φ₂))
    h₁ h₂

/-- The map of mapping cones induced by a commutative square of quasi-isomorphisms is a
quasi-isomorphism. -/
instance quasiIso_map {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) [QuasiIso a] [QuasiIso b] :
    QuasiIso (map φ₁ φ₂ a b comm) :=
  map_eq_mapOfHomotopy φ₁ φ₂ a b comm ▸ inferInstance

end CochainComplex.mappingCone

open CochainComplex DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A shift-commuting functor `G` from the derived category of an abelian category to a
pretriangulated category is triangulated if it sends the cone triangle of every map of cochain
complexes to a distinguished triangle. -/
theorem isTriangulated_of_map_mappingCone_triangle_distinguished
    {T : Type*} [Category* T] [Preadditive T] [Limits.HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (G : DerivedCategory C ⥤ T) [G.CommShift ℤ]
    (h : ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L),
      G.mapTriangle.obj (Q.mapTriangle.obj (mappingCone.triangle f)) ∈ distTriang T) :
    G.IsTriangulated where
  map_distinguished A hA := by
    obtain ⟨K, L, f, ⟨e⟩⟩ := (mem_distTriang_iff A).mp hA
    exact isomorphic_distinguished _ (h f) _ (G.mapTriangle.mapIso e)

/-- Let `G` on derived categories and `F` on complexes commute with shifts, with a
shift-compatible isomorphism `Q ⋙ G ≅ F ⋙ Q`. If `F` takes the cone triangle of every
map `f` to a triangle isomorphic to the cone triangle of `F.map f`, then `G` is triangulated. -/
theorem isTriangulated_of_mapTriangle_mappingCone_triangle
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    (G : DerivedCategory C ⥤ DerivedCategory D) (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
    [G.CommShift ℤ] [F.CommShift ℤ] (i : Q ⋙ G ≅ F ⋙ Q) [NatTrans.CommShift i.hom ℤ]
    (cone : ∀ {K L} (f : K ⟶ L), F.mapTriangle.obj (mappingCone.triangle f) ≅
      mappingCone.triangle (F.map f)) : G.IsTriangulated :=
  G.isTriangulated_of_map_mappingCone_triangle_distinguished fun f ↦
    isomorphic_distinguished _ (mappingCone_triangle_distinguished (F.map f)) _
      ((mapTriangleCompIso Q G).symm.app _ ≪≫ (mapTriangleIso i).app _ ≪≫
        (mapTriangleCompIso F Q).app _ ≪≫ Q.mapTriangle.mapIso (cone f))

end CategoryTheory.Functor

namespace CochainComplex.mappingCocone

variable {C : Type*} [Category* C] [Abelian C]

/-- The map of mapping cocones induced by a commutative square with quasi-isomorphisms
on its vertical sides is a quasi-isomorphism. -/
instance quasiIso_map {K L K' L' : CochainComplex C ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (w : f ≫ b = a ≫ g) [QuasiIso a] [QuasiIso b] :
    QuasiIso (map f g a b w) := by
  rw [map_def]
  exact (quasiIso_shift_iff _ _).2 (mappingCone.quasiIso_map f g a b w)

end CochainComplex.mappingCocone
