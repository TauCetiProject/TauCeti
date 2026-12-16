/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Cube.Basic

/-!
# Additive functors and the totalization of cubes

An additive functor `G : C ⥤ D` between preadditive categories with finite biproducts commutes
with the signed totalization of a commutative cube: applying `G` degreewise to the cube complex of
`F : Finset ι ⥤ C` gives the cube complex of `F ⋙ G`
(`CategoryTheory.Functor.mapCubeComplexIso`). In each degree, `G` of the biproduct of the vertices
is the biproduct of their images, and on each vertex the comparison is the identity; the signs of
the edges are unchanged since `G` is additive.

For instance, extension of scalars along a ring map turns the totalization of a cube of modules
into the totalization of the cube of extended modules, so a change of coefficients in a complex
built from a cube, such as the Khovanov complex, reduces to a change of coefficients at the
vertices of the cube.
-/

public section

noncomputable section

open CategoryTheory Limits Finset

universe w v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  {ι : Type w} [Fintype ι] [LinearOrder ι]
  (G : C ⥤ D) [G.Additive] (F : Finset ι ⥤ C)

/-- In degree `r`, `G` of the biproduct of the vertices of `F` of height `r` is the biproduct of
their images under `G`. The two comparisons are inverse by additivity of `G`; this avoids a
preservation instance for biproducts indexed in the universe of `ι`. -/
private def mapCubeComplexXIso (r : ℤ) :
    G.obj (F.cubeComplex.X r) ≅ (F ⋙ G).cubeComplex.X r where
  hom := (F ⋙ G).cubeComplexLift fun S ↦ G.map (F.cubeComplexπ S)
  inv := (F ⋙ G).cubeComplexDesc fun S ↦ G.map (F.cubeComplexι S)
  hom_inv_id := by
    rw [← Category.id_comp (cubeComplexDesc _ _), ← (F ⋙ G).cubeComplex_total, ← G.map_id,
      ← F.cubeComplex_total, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Category.assoc, ι_cubeComplexDesc, cubeComplexLift_π_assoc, G.map_comp]
  inv_hom_id := by
    refine (F ⋙ G).cubeComplex_hom_ext fun S ↦ (F ⋙ G).cubeComplex_hom_ext' fun T ↦ ?_
    rw [ι_cubeComplexDesc_assoc, Category.assoc, cubeComplexLift_π, ← G.map_comp]
    by_cases h : S = T
    · subst h
      simp
    · simp [h]

/-- `G` of the inclusion of the vertex `F(S)`, followed by the degreewise comparison, is the
inclusion of the vertex `G(F(S))`. -/
private lemma map_cubeComplexι_comp_mapCubeComplexXIso_hom {r : ℤ}
    (S : {S : Finset ι // (#S : ℤ) = r}) :
    G.map (F.cubeComplexι S) ≫ (G.mapCubeComplexXIso F r).hom = (F ⋙ G).cubeComplexι S := by
  rw [← Iso.eq_comp_inv]
  exact ((F ⋙ G).ι_cubeComplexDesc (fun S ↦ G.map (F.cubeComplexι S)) S).symm

/-- Applying `G` degreewise to the cube complex of `F` gives the cube complex of `F ⋙ G`. -/
private def mapCubeComplexIsoSelf :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj F.cubeComplex ≅ (F ⋙ G).cubeComplex :=
  HomologicalComplex.Hom.isoOfComponents (G.mapCubeComplexXIso F) <| by
    rintro r _ rfl
    rw [← cancel_epi (G.mapCubeComplexXIso F r).inv, Iso.inv_hom_id_assoc]
    refine (F ⋙ G).cubeComplex_hom_ext fun S ↦ ?_
    rw [mapCubeComplexXIso, ι_cubeComplexDesc_assoc, mapHomologicalComplex_obj_d,
      ← G.map_comp_assoc, F.ι_cubeComplex_d, (F ⋙ G).ι_cubeComplex_d]
    simp only [G.map_sum, G.map_zsmul, Preadditive.sum_comp, Preadditive.zsmul_comp, G.map_comp,
      Category.assoc, map_cubeComplexι_comp_mapCubeComplexXIso_hom, comp_map]

variable {F} {F' : Finset ι ⥤ D}

/-- **An additive functor commutes with the totalization of cubes.** Applying an additive functor
`G` degreewise to the cube complex of `F` gives the cube complex of any cube `F'` isomorphic to
`F ⋙ G`, for instance `F ⋙ G` itself. On each vertex the comparison is the component of the
isomorphism `e : F ⋙ G ≅ F'`
(`CategoryTheory.Functor.map_cubeComplexι_comp_mapCubeComplexIso_hom_f`). -/
def mapCubeComplexIso (e : F ⋙ G ≅ F') :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj F.cubeComplex ≅ F'.cubeComplex :=
  G.mapCubeComplexIsoSelf F ≪≫
    { hom := NatTrans.cubeComplexMap e.hom
      inv := NatTrans.cubeComplexMap e.inv
      hom_inv_id := by
        rw [← NatTrans.cubeComplexMap_comp, e.hom_inv_id, NatTrans.cubeComplexMap_id]
      inv_hom_id := by
        rw [← NatTrans.cubeComplexMap_comp, e.inv_hom_id, NatTrans.cubeComplexMap_id] }

/-- On the vertex `F(S)`, the comparison `CategoryTheory.Functor.mapCubeComplexIso` is the
component of `e : F ⋙ G ≅ F'` at `S`: it sends `G` of the inclusion of `F(S)` to the component of
`e` followed by the inclusion of `F'(S)`. -/
@[reassoc (attr := simp)]
lemma map_cubeComplexι_comp_mapCubeComplexIso_hom_f (e : F ⋙ G ≅ F') {r : ℤ}
    (S : {S : Finset ι // (#S : ℤ) = r}) :
    G.map (F.cubeComplexι S) ≫ (G.mapCubeComplexIso e).hom.f r =
      e.hom.app S.val ≫ F'.cubeComplexι S := by
  rw [mapCubeComplexIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ← NatTrans.ι_cubeComplexMap_f, ← Category.assoc]
  exact congrArg (· ≫ _) (G.map_cubeComplexι_comp_mapCubeComplexXIso_hom F S)

/-- The inverse comparison `CategoryTheory.Functor.mapCubeComplexIso` sends the inclusion of the
vertex `F'(S)` to the inverse component of `e : F ⋙ G ≅ F'` at `S` followed by `G` of the inclusion
of `F(S)`. -/
@[reassoc (attr := simp)]
lemma cubeComplexι_comp_mapCubeComplexIso_inv_f (e : F ⋙ G ≅ F') {r : ℤ}
    (S : {S : Finset ι // (#S : ℤ) = r}) :
    F'.cubeComplexι S ≫ (G.mapCubeComplexIso e).inv.f r =
      e.inv.app S.val ≫ G.map (F.cubeComplexι S) := by
  rw [← cancel_mono ((G.mapCubeComplexIso e).hom.f r), Category.assoc, Category.assoc,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id,
    map_cubeComplexι_comp_mapCubeComplexIso_hom_f, Iso.inv_hom_id_app_assoc]

end CategoryTheory.Functor
