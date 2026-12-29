/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.Adjunction

/-!
# Pullbacks of group objects in slice categories

Let `p : S' ⟶ S`, let `G` be a group object over `S` and let `U` be an object over `S`.
For `V` over `U ×_S S'`, the `V`-points of `G ×_S S'` over `S'` correspond by inverse
transposition along `Over.map p ⊣ Over.pullback p` to the `V`-points of `G` over `S`,
where `V` is regarded over `S` through `S'`. This is an isomorphism of groups natural in
`V` (`CategoryTheory.Over.baseChangePointsIso`).

For a commuting triangle, `mapGrpPullbackCompOfEq` identifies iterated with direct
pullback. The first projection of a composite through this comparison is the composite
of the first projections. This determines a group homomorphism into the pullback by
`pullback_mapGrp_hom_ext`. For three successive pullbacks, the comparisons agree by
`mapGrpPullbackCompOfEq_hom_app_comp`. For a commuting square, `mapGrpPullbackPullbackIsoOfComm`
identifies the two iterated pullbacks, as for objects in `Over.pullbackPullbackIsoOfComm`.

Base change preserves the fibre of a morphism over the unit of a monoid object
(`isPullback_pullback_map_one`); for a homomorphism of group objects this fibre is the kernel.
-/

public section

open CategoryTheory Limits

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {W X Y Z : C}

open scoped MonObj Obj in
/-- **Base change of a kernel square.** If `i : A ⟶ B` is the fibre of `q : B ⟶ M` over the unit of
a monoid object `M` of `Over Y`, then its base change along `f : X ⟶ Y` is the fibre of the base
change of `q` over the unit of the base change of `M`. -/
theorem isPullback_pullback_map_one (f : X ⟶ Y) {A B M : Over Y} [MonObj M] {i : A ⟶ B}
    {q : B ⟶ M} (h : IsPullback i (CartesianMonoidalCategory.toUnit A) q η[M]) :
    IsPullback ((pullback f).map i) (CartesianMonoidalCategory.toUnit _)
      ((pullback f).map q) η[(pullback f).obj M] :=
  (h.map (pullback f)).of_iso (Iso.refl _) (Iso.refl _)
    (Functor.Monoidal.εIso (pullback f)).symm (Iso.refl _) (by simp)
    (CartesianMonoidalCategory.toUnit_unique _ _) (by simp) (by simp)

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

section CommSquare

variable {S S' s s' : C} {g : S' ⟶ S} {i : s ⟶ S} {i' : s' ⟶ S'} {t : s' ⟶ s}

/-- For a commuting square `i' ≫ g = t ≫ i`, base change of group objects along `g` and then along
`i'` is naturally isomorphic to base change along `i` and then along `t`: both are base change
along the diagonal `s' ⟶ S`. This is the group-object version of `Over.pullbackPullbackIsoOfComm`.
-/
noncomputable def mapGrpPullbackPullbackIsoOfComm (h : i' ≫ g = t ≫ i) :
    (pullback g).mapGrp ⋙ (pullback i').mapGrp ≅ (pullback i).mapGrp ⋙ (pullback t).mapGrp :=
  mapGrpPullbackCompOfEq i' h ≪≫ (mapGrpPullbackCompOfEq t rfl).symm

/-- `mapGrpPullbackPullbackIsoOfComm` commutes with the projections to the group object. -/
@[reassoc (attr := simp)]
theorem mapGrpPullbackPullbackIsoOfComm_hom_app_hom_hom_left_fst_fst (h : i' ≫ g = t ≫ i)
    (G : Grp (Over S)) :
    ((mapGrpPullbackPullbackIsoOfComm h).hom.app G).hom.hom.left ≫
        pullback.fst (pullback.snd G.X.hom i) t ≫ pullback.fst G.X.hom i =
      pullback.fst (pullback.snd G.X.hom g) i' ≫ pullback.fst G.X.hom g := by
  -- `Iso.trans_hom`, `NatTrans.comp_app`, `Grp.comp'`, `Mon.comp_hom'` and `Over.comp_left`
  -- hold by `rfl`. They cannot be applied by `rw` or `simp`: the objects of the composite are
  -- those of `CategoryTheory.Functor.mapGrp`, which agree with the pullbacks of `G.X` in the
  -- projection lemmas only after unfolding.
  have e : ((mapGrpPullbackPullbackIsoOfComm h).hom.app G).hom.hom.left =
      ((mapGrpPullbackCompOfEq i' h).hom.app G).hom.hom.left ≫
        ((mapGrpPullbackCompOfEq t (rfl : t ≫ i = _)).inv.app G).hom.hom.left :=
    (rfl)
  rw [e, mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app,
    mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]
  -- For the same reason we compose the projection lemmas rather than rewrite with them.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (pullbackCompIsoOfEq_inv_app_left_fst_fst _ G.X)).trans
      (pullbackCompIsoOfEq_hom_app_left_fst h G.X))

end CommSquare

section Points

open Opposite
open scoped Obj

variable {S S' : C} (p : S' ⟶ S) (U : Over S)

/-- For a group object `G` over `S` and `V` over `U ×_S S'`, inverse transposition along
`Over.map p ⊣ Over.pullback p` identifies the group of `V`-points of `G ×_S S'` over `S'`
with that of `G` over `S`, naturally in `V`. Here `V` maps to `S` through `S'`. -/
noncomputable def baseChangePointsIso (G : Over S) [GrpObj G] :
    (Over.forget ((Over.pullback p).obj U)).op ⋙ yonedaGrpObj ((Over.pullback p).obj G) ≅
      (baseChangeSliceFunctor p U).op ⋙ (Over.forget U).op ⋙ yonedaGrpObj G :=
  -- After forgetting the map to `U`, the counit drops out (`Over.mapForget_eq`) and
  -- `Over.post` acts by `Over.map p` on the source (`Over.post_forget_eq_forget_comp`).
  -- Both equalities are definitional, so whiskering has the stated target.
  Functor.isoWhiskerLeft (Over.forget ((Over.pullback p).obj U)).op
    ((Over.mapPullbackAdj p).compYonedaGrpIso.app (Grp.mk G))

/-- The forward components of `baseChangePointsIso` are inverse transposition along
`Over.map p ⊣ Over.pullback p`. -/
@[simp↓]
lemma baseChangePointsIso_hom_app_apply (G : Over S) [GrpObj G]
    (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (x : V.unop.left ⟶ (Over.pullback p).obj G) :
    ((baseChangePointsIso p U G).hom.app V).hom x =
      ((Over.mapPullbackAdj p).homEquiv V.unop.left G).symm x :=
  (Over.mapPullbackAdj p).compYonedaGrpIso_hom_app_app_apply (Grp.mk G) (op V.unop.left) x

/-- The inverse components of `baseChangePointsIso` are transposition along
`Over.map p ⊣ Over.pullback p`. -/
@[simp↓]
lemma baseChangePointsIso_inv_app_apply (G : Over S) [GrpObj G]
    (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (x : (Over.map p).obj V.unop.left ⟶ G) :
    ((baseChangePointsIso p U G).inv.app V).hom x =
      (Over.mapPullbackAdj p).homEquiv V.unop.left G x :=
  (Over.mapPullbackAdj p).compYonedaGrpIso_inv_app_app_apply (Grp.mk G) (op V.unop.left) x

end Points

end CategoryTheory.Over
