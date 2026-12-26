/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Iterated pullbacks of group objects in slice categories

For a commuting triangle, `mapGrpPullbackCompOfEq` identifies iterated with direct
pullback. The first projection of a composite through this comparison is the composite
of the first projections. This determines a group homomorphism into the pullback by
`pullback_mapGrp_hom_ext`. For three successive pullbacks, the comparisons agree by
`mapGrpPullbackCompOfEq_hom_app_comp`.
-/

public section

open CategoryTheory Limits

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {W X Y Z : C}

/-- A homomorphism into a pulled-back group is determined by its first projection. -/
theorem pullback_mapGrp_hom_ext {f : X ⟶ Y} {G : Grp (Over Y)} {H : Grp (Over X)}
    {p q : H ⟶ (pullback f).mapGrp.obj G}
    (h : p.hom.hom.left ≫ pullback.fst G.X.hom f = q.hom.hom.left ≫ pullback.fst G.X.hom f) :
    p = q :=
  -- mapGrp uses the chosen pullback with structure map pullback.snd. The implicit
  -- target of each slice morphism prevents rewriting that map in Over.w.
  Grp.hom_ext _ _ (OverMorphism.ext (pullback.hom_ext h ((Over.w _).trans (Over.w _).symm)))

/-- Composing through the group pullback comparison and projecting gives the same
underlying map as projecting after each step. The intermediate object and the source
need only be objects of the respective slices. -/
theorem mapGrpPullbackCompOfEq_hom_app_left_fst {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) (G : Grp (Over Z)) {B : Over Y} {A : Over X}
    (u : B ⟶ (pullback g).obj G.X) (v : A ⟶ (pullback f).obj B) :
    (v ≫ (pullback f).map u ≫ ((mapGrpPullbackCompOfEq f h).hom.app G).hom.hom).left ≫
      pullback.fst G.X.hom k =
        (v.left ≫ pullback.fst B.hom f) ≫ u.left ≫ pullback.fst G.X.hom g := by
  rw [mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app]
  -- The composite still has the target of mapGrp as its implicit slice object.
  -- Use the pullback of G.X so that simp can match Over.comp_left.
  change (v ≫ (pullback f).map u ≫ (pullbackCompIsoOfEq h).hom.app G.X).left ≫
    pullback.fst G.X.hom k = _
  simp

/-- For three successive base changes of a group object, the two composites of the
pullback comparisons agree. -/
@[reassoc]
theorem mapGrpPullbackCompOfEq_hom_app_comp {b : W ⟶ X} {a : X ⟶ Y} {f : Y ⟶ Z}
    {c : W ⟶ Y} {g : X ⟶ Z} {i : W ⟶ Z}
    (e : b ≫ a = c) (h : a ≫ f = g) (l : c ≫ f = i) (G : Grp (Over Z)) :
    (pullback b).mapGrp.map ((mapGrpPullbackCompOfEq a h).hom.app G) ≫
      (mapGrpPullbackCompOfEq b (Category.comp_eq_of_comp_eq e h l)).hom.app G =
        (mapGrpPullbackCompOfEq b e).hom.app ((pullback f).mapGrp.obj G) ≫
          (mapGrpPullbackCompOfEq c l).hom.app G := by
  have k := Category.comp_eq_of_comp_eq e h l
  have eq : (pullback b).map ((pullbackCompIsoOfEq h).hom.app G.X) ≫
      (pullbackCompIsoOfEq k).hom.app G.X =
        (pullbackCompIsoOfEq e).hom.app ((pullback f).obj G.X) ≫
          (pullbackCompIsoOfEq l).hom.app G.X := by
    rw [pullbackCompIsoOfEq_hom_app_eq e h l k, Iso.hom_inv_id_app_map_assoc]
  apply Grp.hom_ext
  -- Forgetting the group leaves the same pullbacks and their slice comparisons.
  simp only [Grp.comp_hom_hom, Functor.mapGrp_map_hom_hom,
    mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app]
  exact eq

end CategoryTheory.Over
