/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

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

For group objects over a common base, `pullbackYonedaGrpMap` sends points along a
homomorphism and a map between the two bases of pullback. It uses the Tau Ceti contributors'
comparison for iterated pullbacks `mapGrpPullbackCompOfEq` and their group-valued Yoneda
adjunction `Adjunction.compYonedaGrpIso`. Its first projection is postcomposition with the
homomorphism after projection. These maps respect identity and composition up to `mapId`
and `mapComp`.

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

variable {s : Y ⟶ X} {z : Z ⟶ X} {y : W ⟶ X} {G H L : Grp (Over X)}

/-- A homomorphism `H ⟶ G` over `X` and a morphism `f : Z ⟶ Y` over `X` send points of
the pullback of `H` to `Z` to points of the pullback of `G` to `Y`, viewing the test object
over `Y` via `f`. -/
noncomputable def pullbackYonedaGrpMap (ψ : H ⟶ G) (f : Z ⟶ Y) (w : f ≫ s = z) :
    yonedaGrp.obj ((pullback z).mapGrp.obj H) ⟶
      (map f).op ⋙ yonedaGrp.obj ((pullback s).mapGrp.obj G) :=
  yonedaGrp.map ((mapGrpPullbackCompOfEq f w).inv.app H ≫
    (pullback f).mapGrp.map ((pullback s).mapGrp.map ψ)) ≫
      (mapPullbackAdj f).compYonedaGrpIso.hom.app _

/-- Projecting the image of a point to `G` gives its projection to `H` followed by `ψ`. -/
@[reassoc (attr := simp↓)]
theorem pullbackYonedaGrpMap_app_apply_left_fst (ψ : H ⟶ G) (f : Z ⟶ Y)
    (w : f ≫ s = z) {T : Over Z} (b : T ⟶ (pullback z).obj H.X) :
    ((pullbackYonedaGrpMap ψ f w).app (op T) b).left ≫ Limits.pullback.fst G.X.hom s =
      b.left ≫ Limits.pullback.fst H.X.hom z ≫ ψ.hom.hom.left := by
  let u := (mapGrpPullbackCompOfEq f w).inv.app H ≫
    (pullback f).mapGrp.map ((pullback s).mapGrp.map ψ)
  -- Yoneda acts by postcomposition with the underlying morphism of `u`.
  have h := (mapPullbackAdj f).compYonedaGrpIso_hom_app_app_apply
    ((pullback s).mapGrp.obj G) (op T) (b ≫ u.hom.hom)
  refine (congrArg (· ≫ pullback.fst G.X.hom s) ((congrArg CommaMorphism.left h).trans
    (mapPullbackAdj_homEquiv_symm_left f _ T _))).trans ?_
  dsimp only [u]
  rw [Grp.comp_hom_hom, mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]
  -- Use slice objects throughout so the projection lemmas match the implicit targets.
  change ((b ≫ (pullbackCompIsoOfEq w).inv.app H.X ≫
    (pullback f).map ((pullback s).map ψ.hom.hom)).left ≫
      pullback.fst (pullback.snd G.X.hom s) f) ≫ pullback.fst G.X.hom s = _
  simp

/-- Under the slice adjunctions the map on points is postcomposition with `ψ`,
after identifying the two ways to view the test object over `X`. -/
theorem compYonedaGrpIso_hom_app_app_pullbackYonedaGrpMap_apply (ψ : H ⟶ G) (f : Z ⟶ Y)
    (w : f ≫ s = z) {T : Over Z} (b : T ⟶ (pullback z).obj H.X) :
    ((mapPullbackAdj s).compYonedaGrpIso.hom.app G).app (op ((map f).obj T))
        ((pullbackYonedaGrpMap ψ f w).app (op T) b) =
      (mapCompOfHom (homMk f w : mk z ⟶ mk s)).inv.app T ≫
        ((mapPullbackAdj z).compYonedaGrpIso.hom.app H).app (op T) b ≫ ψ.hom.hom := by
  refine ((mapPullbackAdj s).compYonedaGrpIso_hom_app_app_apply G _ _).trans ?_
  refine .trans ?_ (congrArg (fun k ↦ (mapCompOfHom (homMk f w : mk z ⟶ mk s)).inv.app T ≫
    k ≫ ψ.hom.hom) ((mapPullbackAdj z).compYonedaGrpIso_hom_app_app_apply H (op T) b).symm)
  apply OverMorphism.ext
  refine (mapPullbackAdj_homEquiv_symm_left s G.X _ _).trans <|
    (pullbackYonedaGrpMap_app_apply_left_fst ψ f w b).trans ?_
  simp only [mapCompOfHom, homMk_left, mk_hom, Functor.op_obj, map_obj_left, Functor.comp_obj,
    Iso.trans_inv, NatTrans.comp_app,
    Category.assoc, comp_left, mapComp_inv_app_left, mapCongr_inv_app_left, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ψ.hom.hom.left) (mapPullbackAdj_homEquiv_symm_left z H.X T b).symm)

/-- Identity maps of the group and base preserve points up to `mapId`. -/
@[simp↓]
theorem pullbackYonedaGrpMap_id_app_apply {T : Over Y}
    (b : T ⟶ (pullback s).obj G.X) :
    (pullbackYonedaGrpMap (𝟙 G) (𝟙 Y) (Category.id_comp s)).app (op T) b =
      (mapId Y).hom.app T ≫ b := by
  refine hom_ext_of_isPullback (G := G.X) (IsPullback.of_hasPullback G.X.hom s) ?_
  refine (pullbackYonedaGrpMap_app_apply_left_fst (𝟙 G) (𝟙 Y) _ b).trans ?_
  rw [Grp.id_hom_hom, id_left, Category.comp_id]
  exact (congrArg (· ≫ pullback.fst G.X.hom s) ((comp_left _ b).trans <|
    (congrArg (· ≫ b.left) (mapId_hom_app_left Y T)).trans (Category.id_comp _))).symm

/-- Applying two maps on points agrees with applying the composites of the group and
base morphisms, after identifying the test objects via `mapComp`. -/
theorem pullbackYonedaGrpMap_comp_app_apply (ψ' : L ⟶ H) (ψ : H ⟶ G)
    (g : W ⟶ Z) (f : Z ⟶ Y) (w' : g ≫ z = y) (w : f ≫ s = z)
    {T : Over W} (b : T ⟶ (pullback y).obj L.X) :
    (pullbackYonedaGrpMap ψ f w).app (op ((map g).obj T))
        ((pullbackYonedaGrpMap ψ' g w').app (op T) b) =
      (mapComp g f).inv.app T ≫
        (pullbackYonedaGrpMap (ψ' ≫ ψ) (g ≫ f) (by rw [Category.assoc, w, w'])).app (op T) b := by
  refine hom_ext_of_isPullback (G := G.X) (IsPullback.of_hasPullback G.X.hom s) ?_
  refine (pullbackYonedaGrpMap_app_apply_left_fst ψ f w _).trans ?_
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ ψ.hom.hom.left) (pullbackYonedaGrpMap_app_apply_left_fst ψ' g w' b)).trans ?_
  have wc : (g ≫ f) ≫ s = y := by rw [Category.assoc, w, w']
  -- Give the image its slice type so that `comp_left` matches the composite.
  let c : (map (g ≫ f)).obj T ⟶ (pullback s).obj G.X :=
    (pullbackYonedaGrpMap (ψ' ≫ ψ) (g ≫ f) wc).app (op T) b
  change _ = ((mapComp g f).inv.app T ≫ c).left ≫ pullback.fst G.X.hom s
  simp only [Functor.comp_obj, map_obj_left, comp_left, mapComp_inv_app_left, Category.id_comp]
  refine .trans ?_ (pullbackYonedaGrpMap_app_apply_left_fst (ψ' ≫ ψ) (g ≫ f) wc b).symm
  simp only [Grp.comp_hom_hom, comp_left, Category.assoc]

end Points

end CategoryTheory.Over
