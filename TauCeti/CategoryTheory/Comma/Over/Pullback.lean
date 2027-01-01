/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.EqToHom
import TauCeti.CategoryTheory.Adjunction.Mates
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Base change in over categories: coherence, commuting squares, faithfulness, and epimorphisms

Mathlib identifies base change `Over.pullback` along an identity with the identity functor
(`Over.pullbackId`) and base change along a composite with the composite of base changes
(`Over.pullbackComp`). This file records that these identifications are coherent, up to the
equalities `f ≫ 𝟙 Y = f`, `𝟙 X ≫ f = f` and `f ≫ g ≫ h = (f ≫ g) ≫ h`:

* `CategoryTheory.Over.pullbackComp_id_inv_app_comp_eqToHom`: `pullbackComp f (𝟙 Y)` is the base
  change along `f` of `pullbackId`;
* `CategoryTheory.Over.pullbackComp_id_left_hom_app_comp_pullbackId`: `pullbackComp (𝟙 X) f`
  followed by `pullbackId` is the identity of base change along `f`;
* `CategoryTheory.Over.pullbackCompIsoOfEq_hom_app_eq`: the two identifications of base
  change along `f ≫ g ≫ h` with the composite of the three base changes agree;
* `CategoryTheory.Over.pullback_iso_triangle`: for an isomorphism `e : X ≅ Y`, the unit and
  counit built from `pullbackId` and `pullbackComp` satisfy the triangle identity for
  `pullback e.hom` and `pullback e.inv`;
* `CategoryTheory.Over.pullbackMapIso`: pullback symmetry identifies the underlying base-change
  morphism `((Over.pullback t).map f).left` with the corresponding `pullback.map` as arrows;
* `CategoryTheory.Over.pullback_map_left_eq_whiskerRight_left`: for `R : Over S`, the morphism
  `((Over.pullback R.hom).map f).left` is `(f ▷ R).left`.

For a commuting square `i' ≫ g = t ≫ i`, the natural isomorphism
`CategoryTheory.Over.pullbackPullbackIsoOfComm` identifies base change along `g` and then along
`i'` with base change along `i` and then along `t`;
when `i` and `i'` are points, this says the fiber at `i'` of the base change along `g` is the base
change along `t` of the fiber at `i`. For a commuting triangle `a ≫ b = d`, the natural isomorphism
`CategoryTheory.Over.pullbackCompIsoOfEq` identifies base change along `b` and then along `a` with
base change along `d`, coherently for three composable morphisms
(`CategoryTheory.Over.pullbackCompIsoOfEq_hom_app_eq`). Hence if base change along `y` takes
`f : b^* A ⟶ b^* B` to `u` up to these identifications and `x ≫ a = y`, then base change along
`x` takes the base change of `f` along `a` to `u`
(`CategoryTheory.Over.pullback_map_comp_pullbackCompIsoOfEq_hom_app`). In particular, morphisms
which agree after base change along `b` agree after base change along `d`
(`CategoryTheory.Over.pullback_map_eq_map_of_comp_eq`). For a cone `c` over a diagram `D`, the
predicate `CategoryTheory.Limits.Cone.LiftsAlong` says that a morphism between base changes to the
cone point is, up to these identifications, the base change of a morphism between base changes to a
member of `D`. Lifts are stable under passage to later members
(`CategoryTheory.Limits.Cone.LiftsAlong.precomp`) and under composition
(`CategoryTheory.Limits.Cone.liftsAlong_comp`). For a chosen lift,
`CategoryTheory.Limits.Cone.overPullback_map_comp_eq_precomp` gives the comparison equation
for its base change to a later member.

It also establishes faithfulness and epimorphism preservation for the base-change functors
`Over.pullback f : Over Y ⥤ Over X` and `Over.star X : C ⥤ Over X`:

* `CategoryTheory.Over.preservesEpimorphisms_pullback`: when epimorphisms in `C` are stable under
  base change and `Over.forget Y` preserves epimorphisms, `Over.pullback f` preserves epimorphisms;
* `CategoryTheory.Over.faithful_star` and `CategoryTheory.Over.jointlyFaithful_star`: `Over.star X`
  is faithful when the second projections `X ⨯ Y ⟶ Y` are epimorphisms (and jointly faithful for a
  family `U` whose second projections are jointly epimorphic);
* `CategoryTheory.Over.preservesEpimorphisms_star`: `Over.star X` preserves epimorphisms whenever
  `X ⨯ -` does (in particular when epimorphisms in `C` are stable under base change).

The underlying morphism of the transpose along `Over.map s ⊣ Over.pullback s` of a morphism into a
base change is its composite with the first pullback projection
(`CategoryTheory.Over.mapPullbackAdj_homEquiv_symm_left`). Conversely, the transpose `A ⟶ s^* B` of
`φ : s_! A ⟶ B` has components `φ` and the structure morphism of `A`
(`CategoryTheory.Over.mapPullbackAdj_homEquiv_left_fst`,
`CategoryTheory.Over.mapPullbackAdj_homEquiv_left_snd`), and it is an isomorphism exactly when the
square formed by `φ` and `s` is cartesian
(`CategoryTheory.Over.isIso_mapPullbackAdj_homEquiv_iff`). For a monomorphism `g`, the unit of
`Over.map g ⊣ Over.pullback g` is an isomorphism
(`CategoryTheory.Over.isIso_mapPullbackAdj_unit_app`). Base change along `f` is bijective on
morphisms out of `A` exactly when precomposition with the counit of `Over.map f ⊣ Over.pullback f`
at `A` is (`CategoryTheory.Over.bijective_pullback_map_iff_bijective_counit_comp`), and two
morphisms agree after base change along `f` exactly when they agree after precomposition with this
counit (`CategoryTheory.Over.pullback_map_eq_map_iff_counit_comp_eq`). In terms of the underlying
morphisms, base change along `f` is bijective on morphisms `A ⟶ B` exactly when every morphism from
the pullback of `A` to `B` over the base extends uniquely to `A`
(`CategoryTheory.Over.bijective_pullback_map_iff_existsUnique_hom`).

When the slice over `B` is cartesian closed, base change along `f : A ⟶ B` followed by the
forgetful functor is a left adjoint
(`CategoryTheory.Over.isLeftAdjoint_pullback_comp_forget_of_monoidalClosed`).

A morphism over `S'` to the base change of an object over `S` is determined by its composite with
the projection (`CategoryTheory.Over.hom_ext_of_isPullback`). A morphism
`t : T ⟶ S'` lifts to the base change of `X` along `p : S' ⟶ S` exactly when `t ≫ p` lifts to `X`
(`CategoryTheory.Over.exists_comp_pullback_obj_hom_eq_iff`).

Finally, `CategoryTheory.IsPullback.overPullbackCompMapIso` is the Beck–Chevalley isomorphism of a
pullback square `fst ≫ f = snd ≫ g`: `Over.pullback fst ⋙ Over.map snd ≅ Over.map f ⋙
Over.pullback g`. Consequently base change along `fst` is bijective on morphisms `B ⟶ f^* A`
exactly when base change along `g` is bijective on morphisms `f_! B ⟶ A`
(`CategoryTheory.IsPullback.bijective_over_pullback_map_iff`). The isomorphism is compatible with
the counits of `Over.map g ⊣ Over.pullback g` and `Over.map fst ⊣ Over.pullback fst`
(`CategoryTheory.IsPullback.map_overPullbackCompMapIso_hom_app_comp_counit`). An isomorphism over
`T` from `Z ⟶ T` to the base change of `Y ⟶ S` along `T ⟶ S` exhibits `Z` as a pullback of `Y`
(`CategoryTheory.IsPullback.of_over_pullback_iso`).

The map `CategoryTheory.Over.pullbackLeftMap` gives the underlying map of a base change written
with the new base as the first factor. `CategoryTheory.Over.pullbackLeftMapIso` specializes
this comparison to an isomorphism over the base. The isomorphism
`CategoryTheory.Over.pullbackLeftIso` exchanges the factors in the slice, naturally in the family
(`CategoryTheory.Over.pullbackLeftHom_comp_pullbackLeftIso_hom` and
`CategoryTheory.Over.pullback_map_comp_pullbackLeftIso_inv`). It generalizes exchanges for schemes
from #20291, #47401, #51372 and #65152.

An arrow over `S` induces a natural transformation between the functors that pull back along the
two structure maps and then map back to `Over S` (`CategoryTheory.Over.pullbackCompMapNatTrans`).
Its components commute with the counit projections onto the original object
(`CategoryTheory.Over.pullbackCompMapNatTrans_counit`).
-/

public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

namespace Over

variable {C : Type u} [Category.{v} C]

/-- A morphism `t : T ⟶ S'` lifts to the base change of `X` along `p : S' ⟶ S` if and only if
`t ≫ p` lifts to `X`. For `t = 𝟙 S'`, the base change of `X` along `p` has a section if and only if
`p` lifts to `X`. -/
theorem exists_comp_pullback_obj_hom_eq_iff {S S' T : C} (p : S' ⟶ S) [HasPullbacksAlong p]
    (X : Over S) (t : T ⟶ S') :
    (∃ s, s ≫ ((Over.pullback p).obj X).hom = t) ↔ ∃ s : T ⟶ X.left, s ≫ X.hom = t ≫ p := by
  simp only [pullback_obj_hom]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s ≫ pullback.fst _ _, ?_⟩, fun ⟨s, hs⟩ ↦
    ⟨pullback.lift s t hs, pullback.lift_snd ..⟩⟩
  rw [Category.assoc, pullback.condition, reassoc_of% hs]

/-- A morphism over `S'` to a base change is determined by its composite with the projection. -/
theorem hom_ext_of_isPullback {S S' : C} {f : S' ⟶ S} {G : Over S} {G' : Over S'}
    {g : G'.left ⟶ G.left} (hg : IsPullback g G'.hom G.hom f) {T : Over S'} {x y : T ⟶ G'}
    (h : x.left ≫ g = y.left ≫ g) : x = y := by
  ext1
  exact hg.hom_ext h ((Over.w x).trans (Over.w y).symm)

section PullbackCompMap

variable [HasPullbacks C] {S X Y : C} {r : X ⟶ S} {s : Y ⟶ S}

/-- A map over `S` induces a map between base changes, viewed again in `Over S`. -/
noncomputable def pullbackCompMapNatTrans (f : X ⟶ Y) (h : f ≫ s = r) :
    Over.pullback r ⋙ Over.map r ⟶ Over.pullback s ⋙ Over.map s where
  app U := Over.homMk (pullback.map U.hom r U.hom s (𝟙 _) f (𝟙 _)
    (by simp) (by simpa using h.symm)) (by simp [Category.assoc, h])
  naturality _ _ g := by
    ext
    apply pullback.hom_ext <;> simp [Category.assoc]

/-- On underlying objects, the comparison is the pullback map over the unchanged factor. -/
@[simp]
lemma pullbackCompMapNatTrans_app_left (f : X ⟶ Y) (h : f ≫ s = r) (U : Over S) :
    ((pullbackCompMapNatTrans f h).app U).left =
      pullback.map U.hom r U.hom s (𝟙 _) f (𝟙 _) (by simp) (by simpa using h.symm) :=
  by simp [pullbackCompMapNatTrans]

/-- The comparison between base changes commutes with projection onto the original object. -/
@[reassoc (attr := simp↓)]
lemma pullbackCompMapNatTrans_counit (f : X ⟶ Y) (h : f ≫ s = r) (U : Over S) :
    (pullbackCompMapNatTrans f h).app U ≫ (Over.mapPullbackAdj s).counit.app U =
      (Over.mapPullbackAdj r).counit.app U := by
  ext
  simp

end PullbackCompMap

section MonoidalClosed

open MonoidalCategory

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

/-- For a morphism `f : A ⟶ B` in a category with pullbacks and binary products whose slice over
`B` is cartesian closed, the functor sending an object `P` over `B` to the pullback `P ×_B A` is a
left adjoint: it is the product with `f` in the slice over `B` followed by the forgetful functor,
and both have right adjoints. -/
theorem isLeftAdjoint_pullback_comp_forget_of_monoidalClosed [HasPullbacks C] [HasBinaryProducts C]
    {A B : C} (f : A ⟶ B) [MonoidalClosed (Over B)] :
    (Over.pullback f ⋙ Over.forget A).IsLeftAdjoint := by
  -- The base change `P ×_B A` is the product of `P` and `A` in the category of objects over `B`:
  -- both are the chosen pullback of `P ⟶ B` and `f`, so the components are identities.
  let e₀ : Over.pullback f ⋙ Over.forget A ≅ tensorRight (Over.mk f) ⋙ Over.forget B :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦ by
      apply pullback.hom_ext
      · simp only [Functor.comp_map, forget_map, Iso.refl_hom, Category.comp_id, Category.id_comp,
          mk_hom, pullback_map_left, pullback.lift_fst]
        exact (whiskerRight_left_fst (R := Over.mk f) g).symm
      · simp only [Functor.comp_map, forget_map, Iso.refl_hom, Category.comp_id, Category.id_comp,
          mk_hom, pullback_map_left, pullback.lift_snd]
        exact (whiskerRight_left_snd (R := Over.mk f) g).symm)
  let e : Over.pullback f ⋙ Over.forget A ≅ tensorLeft (Over.mk f) ⋙ Over.forget B :=
    e₀ ≪≫ Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight (Over.mk f)).symm
      (Over.forget B)
  exact (((ihom.adjunction (Over.mk f)).comp (Over.forgetAdjStar B)).ofNatIsoLeft
    e.symm).isLeftAdjoint

end MonoidalClosed

section

attribute [local instance] hasPullback_symmetry

/-- Pullback symmetry identifies the pullback map with the base first and the underlying
morphism obtained by applying `Over.pullback`. -/
noncomputable def pullbackMapIso {S T : C} (t : T ⟶ S) [HasPullbacksAlong t]
    {X Y : Over S} (f : X ⟶ Y) :
    Arrow.mk (pullback.map t X.hom t Y.hom (𝟙 T) f.left (𝟙 S) (by simp) (by simp)) ≅
      Arrow.mk ((pullback t).map f).left :=
  Arrow.isoMk (pullbackSymmetry t X.hom) (pullbackSymmetry t Y.hom) (by
    apply pullback.hom_ext <;> simp)

variable {S T : C} (t : T ⟶ S) [HasPullbacksAlong t] {X Y : Over S} (f : X ⟶ Y)

@[simp]
theorem pullbackMapIso_hom_left :
    (pullbackMapIso t f).hom.left = (pullbackSymmetry t X.hom).hom := by
  simp only [pullbackMapIso, Arrow.isoMk_hom_left]

@[simp]
theorem pullbackMapIso_hom_right :
    (pullbackMapIso t f).hom.right = (pullbackSymmetry t Y.hom).hom := by
  simp only [pullbackMapIso, Arrow.isoMk_hom_right]

@[simp]
theorem pullbackMapIso_inv_left :
    (pullbackMapIso t f).inv.left = (pullbackSymmetry t X.hom).inv := by
  simp only [pullbackMapIso, Arrow.isoMk_inv_left]

@[simp]
theorem pullbackMapIso_inv_right :
    (pullbackMapIso t f).inv.right = (pullbackSymmetry t Y.hom).inv := by
  simp only [pullbackMapIso, Arrow.isoMk_inv_right]

end

/-- The map on underlying objects of slice base change is the corresponding pullback map. -/
theorem pullback_map_left_eq_pullback_map {S T : C} (t : T ⟶ S) [HasPullbacksAlong t]
    {X Y : Over S} (f : X ⟶ Y) :
    ((Over.pullback t).map f).left =
      pullback.map X.hom t Y.hom t f.left (𝟙 T) (𝟙 S) (by simp) (by simp) := by
  apply pullback.hom_ext <;> simp [Over.pullback_map_left]

section Whiskering

open MonoidalCategory

attribute [local instance] Over.cartesianMonoidalCategory

/-- The map on underlying objects of base change along the structure morphism of `R : Over S` is
right whiskering with `R`. -/
theorem pullback_map_left_eq_whiskerRight_left [HasPullbacks C] {S : C} (R : Over S) {X Y : Over S}
    (f : X ⟶ Y) : ((Over.pullback R.hom).map f).left = (f ▷ R).left :=
  (pullback_map_left_eq_pullback_map R.hom f).trans (whiskerRight_left f).symm

end Whiskering

section LeftOrdered

variable {S T : C} (g : T ⟶ S) {X Y : Over S} [HasPullback g X.hom] [HasPullback g Y.hom]

/-- The underlying map on a base change written with the new base as the first factor. -/
noncomputable def pullbackLeftMap (h : X ⟶ Y) :
    Limits.pullback g X.hom ⟶ Limits.pullback g Y.hom :=
  Limits.pullback.map _ _ _ _ (𝟙 T) h.left (𝟙 S) (by simp) (by simp)

/-- The left-ordered base-change map is the map on pullbacks induced by the slice morphism. -/
theorem pullbackLeftMap_def (h : X ⟶ Y) :
    pullbackLeftMap g h =
      Limits.pullback.map g X.hom g Y.hom (𝟙 T) h.left (𝟙 S) (by simp) (by simp) :=
  (rfl)

/-- The left-ordered base-change map preserves the first projection. -/
@[reassoc (attr := simp)]
theorem pullbackLeftMap_fst (h : X ⟶ Y) :
    pullbackLeftMap g h ≫ pullback.fst g Y.hom = pullback.fst g X.hom := by
  simp [pullbackLeftMap]

/-- The second projection of the left-ordered base-change map recovers the given morphism. -/
@[reassoc (attr := simp)]
theorem pullbackLeftMap_snd (h : X ⟶ Y) :
    pullbackLeftMap g h ≫ pullback.snd g Y.hom = pullback.snd g X.hom ≫ h.left := by
  simp [pullbackLeftMap]

/-- Left-ordered base change preserves identity maps. -/
@[simp]
theorem pullbackLeftMap_id (X : Over S) [HasPullback g X.hom] :
    pullbackLeftMap g (𝟙 X) = 𝟙 (Limits.pullback g X.hom) := by
  simpa only [pullbackLeftMap_def, Over.id_left] using
    (pullback.map_id (f := g) (g := X.hom))

/-- Left-ordered base change preserves composition of the underlying maps. -/
@[reassoc]
theorem pullbackLeftMap_comp {Z : Over S} [HasPullback g Z.hom] (h : X ⟶ Y) (k : Y ⟶ Z) :
    pullbackLeftMap g (h ≫ k) = pullbackLeftMap g h ≫ pullbackLeftMap g k := by
  simpa only [pullbackLeftMap_def, Over.comp_left, Category.id_comp] using
    (pullback.map_comp (f := g) (g := X.hom) (f' := g) (g' := Y.hom) (f'' := g)
      (g'' := Z.hom) (𝟙 T) (𝟙 T) h.left k.left (𝟙 S) (𝟙 S)
      (by simp) (by simp) (by simp) (by simp)).symm

/-- Base change of a slice morphism written with the new base as the first factor. -/
noncomputable def pullbackLeftHom (h : X ⟶ Y) :
    Over.mk (pullback.fst g X.hom) ⟶ Over.mk (pullback.fst g Y.hom) :=
  Over.homMk (pullbackLeftMap g h) (pullbackLeftMap_fst g h)

/-- The underlying arrow of the left-ordered base change of a slice morphism. -/
@[simp]
theorem pullbackLeftHom_left (h : X ⟶ Y) :
    (pullbackLeftHom g h).left = pullbackLeftMap g h :=
  (rfl)

/-- Left-ordered base change preserves identities in the slice category. -/
@[simp]
theorem pullbackLeftHom_id (X : Over S) [HasPullback g X.hom] :
    pullbackLeftHom g (𝟙 X) = 𝟙 (Over.mk (pullback.fst g X.hom)) := by
  ext1
  simp

/-- Left-ordered base change preserves composition in the slice category. -/
@[reassoc]
theorem pullbackLeftHom_comp {Z : Over S} [HasPullback g Z.hom] (h : X ⟶ Y) (k : Y ⟶ Z) :
    pullbackLeftHom g (h ≫ k) = pullbackLeftHom g h ≫ pullbackLeftHom g k := by
  ext1
  simp [pullbackLeftMap_comp]

/-- The iterated pullback comparison is natural in the family over the original base. -/
@[reassoc]
theorem pullbackRightPullbackFstIso_inv_naturality
    {P : C} (p : P ⟶ T) (h : X ⟶ Y)
    [HasPullback (p ≫ g) X.hom] [HasPullback (p ≫ g) Y.hom]
    [HasPullback p (pullback.fst g X.hom)] [HasPullback p (pullback.fst g Y.hom)] :
    (pullbackRightPullbackFstIso g X.hom p).inv ≫
        @pullbackLeftMap _ _ _ _ p _ _ ‹HasPullback p (pullback.fst g X.hom)›
          ‹HasPullback p (pullback.fst g Y.hom)› (pullbackLeftHom g h) =
      pullbackLeftMap (p ≫ g) h ≫ (pullbackRightPullbackFstIso g Y.hom p).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa only [pullbackLeftMap_def, pullbackLeftHom_left, mk_hom] using
    pullbackRightPullbackFstIso_hom_naturality X.hom Y.hom g p h.left h.w

end LeftOrdered

section FactorExchange

variable {S T : C} (g : T ⟶ S)

attribute [local instance] hasPullback_symmetry

variable {Z : C} (f : Z ⟶ S) [HasPullback g f]

/-- Exchanging the factors identifies `T ×_S Z` and `Z ×_S T` over `T`. When pullbacks along `g`
exist, the target is `(Over.pullback g).obj (Over.mk f)` by definition. -/
noncomputable def pullbackLeftIso :
    Over.mk (pullback.fst g f) ≅ Over.mk (pullback.snd f g) :=
  Over.isoMk (pullbackSymmetry g f) (pullbackSymmetry_hom_comp_snd g f)

/-- The forward map of the factor exchange over `T` is pullback symmetry. -/
@[simp]
theorem pullbackLeftIso_hom_left :
    (pullbackLeftIso g f).hom.left = (pullbackSymmetry g f).hom := by
  simp only [pullbackLeftIso, Over.isoMk_hom_left]

/-- The inverse map of the factor exchange over `T` is inverse pullback symmetry. -/
@[simp]
theorem pullbackLeftIso_inv_left :
    (pullbackLeftIso g f).inv.left = (pullbackSymmetry g f).inv := by
  simp only [pullbackLeftIso, Over.isoMk_inv_left]

/-- When pullbacks along `g` exist, exchanging the factors is natural in the family over `S`. -/
@[reassoc]
theorem pullbackLeftHom_comp_pullbackLeftIso_hom [HasPullbacksAlong g] {X Y : Over S}
    (h : X ⟶ Y) :
    pullbackLeftHom g h ≫ (pullbackLeftIso g Y.hom).hom =
      (pullbackLeftIso g X.hom).hom ≫ (Over.pullback g).map h := by
  apply Over.OverMorphism.ext
  simpa only [Over.comp_left, pullbackLeftHom_left, pullbackLeftMap_def, pullbackLeftIso_hom_left,
    Arrow.mk_hom, pullbackMapIso_hom_left, pullbackMapIso_hom_right] using
      (Arrow.w (pullbackMapIso g h).hom).symm

/-- When pullbacks along `g` exist, the inverse exchange of the factors is natural in the family
over `S`. -/
@[reassoc]
theorem pullback_map_comp_pullbackLeftIso_inv [HasPullbacksAlong g] {X Y : Over S} (h : X ⟶ Y) :
    (Over.pullback g).map h ≫ (pullbackLeftIso g Y.hom).inv =
      (pullbackLeftIso g X.hom).inv ≫ pullbackLeftHom g h := by
  rw [Iso.comp_inv_eq, Category.assoc, pullbackLeftHom_comp_pullbackLeftIso_hom,
    Iso.inv_hom_id_assoc]

end FactorExchange

section RightIso

variable {S : C} {Y Z : Over S} (e : Y ≅ Z) (T : Over S)
  [HasPullback T.hom Y.hom] [HasPullback T.hom Z.hom]

/-- An isomorphism in the over category induces an isomorphism between pullbacks with a
fixed first leg. -/
noncomputable def pullbackLeftMapIso :
    Limits.pullback T.hom Y.hom ≅ Limits.pullback T.hom Z.hom := by
  letI : IsIso (pullbackLeftMap T.hom e.hom) := by
    rw [pullbackLeftMap_def]
    infer_instance
  exact asIso (pullbackLeftMap T.hom e.hom)

/-- The forward comparison preserves the first pullback projection. -/
@[reassoc (attr := simp)]
theorem pullbackLeftMapIso_hom_fst :
    (pullbackLeftMapIso e T).hom ≫ pullback.fst T.hom Z.hom = pullback.fst T.hom Y.hom := by
  simp [pullbackLeftMapIso]

/-- The second projection of the forward comparison uses the given isomorphism. -/
@[reassoc (attr := simp)]
theorem pullbackLeftMapIso_hom_snd :
    (pullbackLeftMapIso e T).hom ≫ pullback.snd T.hom Z.hom =
      pullback.snd T.hom Y.hom ≫ e.hom.left := by
  simp [pullbackLeftMapIso]

/-- The inverse comparison preserves the first pullback projection. -/
@[reassoc (attr := simp)]
theorem pullbackLeftMapIso_inv_fst :
    (pullbackLeftMapIso e T).inv ≫ pullback.fst T.hom Y.hom = pullback.fst T.hom Z.hom := by
  rw [Iso.inv_comp_eq, pullbackLeftMapIso_hom_fst]

/-- The second projection of the inverse comparison uses the inverse isomorphism. -/
@[reassoc (attr := simp)]
theorem pullbackLeftMapIso_inv_snd :
    (pullbackLeftMapIso e T).inv ≫ pullback.snd T.hom Y.hom =
      pullback.snd T.hom Z.hom ≫ e.inv.left := by
  rw [Iso.inv_comp_eq, pullbackLeftMapIso_hom_snd_assoc, ← Over.comp_left]
  simp

omit [HasPullback T.hom Y.hom] [HasPullback T.hom Z.hom] in
/-- The comparison induced by an isomorphism of the second legs is natural in the first leg. -/
@[reassoc]
theorem pullbackLeftMapIso_hom_naturality [HasPullbacksAlong Y.hom] [HasPullbacksAlong Z.hom]
    {T' : Over S} (f : T' ⟶ T) :
    (pullbackLeftMapIso e T').hom ≫ ((Over.pullback Z.hom).map f).left =
      ((Over.pullback Y.hom).map f).left ≫ (pullbackLeftMapIso e T).hom := by
  apply pullback.hom_ext <;> simp [Over.pullback_map_left]

end RightIso

section Coherence

attribute [local instance] hasPullback_of_right_iso

/-- Transposing a morphism into successive pullbacks agrees with transposing into the pullback
along the composite, after identifying the two objects over the base. -/
@[simp]
theorem pullbackComp_homEquiv_symm {S S' S'' : C} (g : S' ⟶ S) (h : S'' ⟶ S')
    [HasPullbacksAlong g] [HasPullbacksAlong h] (T : Over S'') (P : Over S)
    (ψ : T ⟶ (pullback h).obj ((pullback g).obj P)) :
    ((mapPullbackAdj (h ≫ g)).homEquiv T P).symm
      (ψ ≫ (pullbackComp h g).inv.app P) =
      (mapComp h g).hom.app T ≫
        ((mapPullbackAdj g).homEquiv ((map h).obj T) P).symm
          (((mapPullbackAdj h).homEquiv T ((pullback g).obj P)).symm ψ) := by
  let adjIter := (mapPullbackAdj h).comp (mapPullbackAdj g)
  let adjComp := mapPullbackAdj (h ≫ g)
  have hinv : (pullbackComp h g).inv = conjugateEquiv adjIter adjComp (mapComp h g).hom := by
    rw [pullbackComp, conjugateIsoEquiv_apply_inv, Iso.symm_inv]
  let ψAdj := (adjIter.homEquiv T P).symm ψ
  have hψ := Adjunction.homEquiv_conjugateEquiv adjIter adjComp (mapComp h g).hom ψAdj
  have he : adjIter.homEquiv T P ψAdj = ψ := (adjIter.homEquiv T P).apply_symm_apply ψ
  rw [he, ← hinv] at hψ
  apply (adjComp.homEquiv T P).symm_apply_eq.mpr
  simpa only [adjIter, ψAdj, Adjunction.comp_homEquiv, Equiv.symm_trans, Equiv.trans_apply]
    using hψ

/-- Reassociating a base change past two successive pullbacks agrees with first
identifying the composite in the slice category and then applying the pullback map. -/
theorem pullback_map_mapComp_inv_app_left_comp {X S S' S'' : C}
    (f : X ⟶ S) [HasPullbacksAlong f] (g : S' ⟶ S) (h : S'' ⟶ S') (T : Over S'') :
    ((pullback f).map ((mapComp h g).inv.app T)).left ≫
        (pullbackRightPullbackFstIso (h ≫ g) f T.hom).inv ≫
          Limits.pullback.map T.hom (Limits.pullback.fst (h ≫ g) f)
            T.hom (Limits.pullback.fst h (Limits.pullback.fst g f))
            (𝟙 T.left) (pullbackRightPullbackFstIso g f h).inv (𝟙 S'') (by simp) (by simp) =
      (pullbackRightPullbackFstIso g f (T.hom ≫ h)).inv ≫
        (pullbackRightPullbackFstIso h (Limits.pullback.fst g f) T.hom).inv := by
  apply Limits.pullback.hom_ext
  · simp [Category.assoc]
  · apply Limits.pullback.hom_ext
    · simp [Category.assoc]
    · apply Limits.pullback.hom_ext <;> simp [Category.assoc]

/-- The underlying morphism of the identity pullback comparison is the first projection. -/
@[simp]
theorem pullbackId_hom_app_left {X : C} (A : Over X) :
    (Over.pullbackId.hom.app A).left = pullback.fst A.hom (𝟙 X) := by
  simp [Over.pullbackId, Over.mapId]

/-- Base change along `f : X ⟶ Y` of the identification `pullbackId` of base change along the
identity is the composition isomorphism `pullbackComp f (𝟙 Y)`, up to the equality
`f ≫ 𝟙 Y = f`. -/
@[reassoc]
theorem pullbackComp_id_inv_app_comp_eqToHom {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    (A : Over Y) :
    (pullbackComp f (𝟙 Y)).inv.app A ≫ eqToHom (by simp) =
      (pullback f).map (pullbackId.hom.app A) := by
  -- The identity is checked on the two projections out of `A ×_Y X`.
  ext1
  apply pullback.hom_ext
  · simp [pullbackComp, pullbackId, eqToHom_comp_pullback_fst A.hom (Category.comp_id f)]
  · simp [pullbackComp, pullbackId, eqToHom_comp_pullback_snd A.hom (Category.comp_id f)]

/-- Base change along `f` followed by base change along `𝟙 X` is base change along `𝟙 X ≫ f`: the
composition isomorphism `pullbackComp (𝟙 X) f` followed by `pullbackId` is the identity, up to the
equality `𝟙 X ≫ f = f`. -/
@[reassoc]
theorem pullbackComp_id_left_hom_app_comp_pullbackId {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    (A : Over Y) :
    (pullbackComp (𝟙 X) f).hom.app A ≫ pullbackId.hom.app ((pullback f).obj A) =
      eqToHom (by simp) := by
  -- As above, the identity is checked on the two projections out of `A ×_Y X`.
  ext1
  apply pullback.hom_ext
  · simp [pullbackComp, pullbackId, eqToHom_comp_pullback_fst A.hom (Category.id_comp f)]
  · simp [pullbackComp, pullbackId, eqToHom_comp_pullback_snd A.hom (Category.id_comp f)]

/-- For an isomorphism `e : X ≅ Y`, the unit and counit built from `pullbackId` and `pullbackComp`
for `pullback e.hom` and `pullback e.inv` satisfy the triangle identity on every object `A` of
`Over Y`. -/
@[reassoc]
theorem pullback_iso_triangle {X Y : C} (e : X ≅ Y) (A : Over Y) :
    (pullback e.hom).map
        (pullbackId.inv.app A ≫ eqToHom (by simp) ≫ (pullbackComp e.inv e.hom).hom.app A) ≫
      (pullbackComp e.hom e.inv).inv.app ((pullback e.hom).obj A) ≫
        eqToHom (by simp) ≫ pullbackId.hom.app ((pullback e.hom).obj A) =
      𝟙 ((pullback e.hom).obj A) := by
  -- As above, the identity is checked on the two projections out of `A ×_Y X`.
  ext1
  apply pullback.hom_ext
  · simp [pullbackComp, pullbackId,
      eqToHom_comp_pullback_fst_assoc (pullback.snd A.hom e.hom) e.hom_inv_id,
      eqToHom_comp_pullback_fst A.hom e.inv_hom_id.symm]
  · exact (Over.w _).trans (Category.id_comp _).symm

end Coherence

section CommSquare

variable {S S' s s' : C} {g : S' ⟶ S} {i : s ⟶ S} {i' : s' ⟶ S'} {t : s' ⟶ s}
  [HasPullbacksAlong g] [HasPullbacksAlong i] [HasPullbacksAlong i'] [HasPullbacksAlong t]

/-- For a commuting square `i' ≫ g = t ≫ i`, base change along `g : S' ⟶ S` and then along
`i' : s' ⟶ S'` is naturally isomorphic to base change along `i : s ⟶ S` and then along
`t : s' ⟶ s`. When `i` and `i'` are points, this is the **fiber of a base change**: the fiber at
`i'` of the base change of `A` along `g` is the base change along `t` of the fiber of `A` at `i`. -/
noncomputable def pullbackPullbackIsoOfComm (h : i' ≫ g = t ≫ i) :
    pullback g ⋙ pullback i' ≅ pullback i ⋙ pullback t :=
  (pullbackComp i' g).symm ≪≫ eqToIso (by simp only [h]) ≪≫ pullbackComp t i

/-- `pullbackPullbackIsoOfComm` is `pullbackComp i' g` inverted, followed by `pullbackComp t i`,
up to the equality `i' ≫ g = t ≫ i`. -/
theorem pullbackPullbackIsoOfComm_hom_app (h : i' ≫ g = t ≫ i) (A : Over S) :
    (pullbackPullbackIsoOfComm h).hom.app A =
      (pullbackComp i' g).inv.app A ≫ eqToHom (by simp only [h]) ≫
        (pullbackComp t i).hom.app A := by
  simp [pullbackPullbackIsoOfComm, eqToHom_app]

/-- `pullbackPullbackIsoOfComm` commutes with the projections to `A`. -/
@[reassoc (attr := simp)]
theorem pullbackPullbackIsoOfComm_hom_app_left_fst (h : i' ≫ g = t ≫ i) (A : Over S) :
    ((pullbackPullbackIsoOfComm h).hom.app A).left ≫ pullback.fst (pullback.snd A.hom i) t ≫
        pullback.fst A.hom i =
      pullback.fst (pullback.snd A.hom g) i' ≫ pullback.fst A.hom g := by
  simp only [pullbackPullbackIsoOfComm_hom_app, comp_left, eqToHom_left, Category.assoc]
  have h₁ : ((pullbackComp t i).hom.app A).left ≫ pullback.fst (pullback.snd A.hom i) t ≫
      pullback.fst A.hom i = pullback.fst A.hom (t ≫ i) := by
    simp [pullbackComp]
  have h₂ : ((pullbackComp i' g).inv.app A).left ≫ pullback.fst A.hom (i' ≫ g) =
      pullback.fst (pullback.snd A.hom g) i' ≫ pullback.fst A.hom g := by
    simp [pullbackComp]
  rw [h₁, eqToHom_comp_pullback_fst A.hom h, h₂]

/-- `pullbackPullbackIsoOfComm` commutes with the projections to `s'`. -/
@[reassoc (attr := simp)]
theorem pullbackPullbackIsoOfComm_hom_app_left_snd (h : i' ≫ g = t ≫ i) (A : Over S) :
    ((pullbackPullbackIsoOfComm h).hom.app A).left ≫ pullback.snd (pullback.snd A.hom i) t =
      pullback.snd (pullback.snd A.hom g) i' :=
  Over.w ((pullbackPullbackIsoOfComm h).hom.app A)

end CommSquare

section Triangle

variable {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z} [HasPullbacksAlong a]
  [HasPullbacksAlong b] [HasPullbacksAlong d]

/-- For a commuting triangle `a ≫ b = d`, base change along `b` and then along `a` is naturally
isomorphic to base change along `d`. This is `pullbackComp a b`, inverted and transported along
the equality `a ≫ b = d`. -/
noncomputable def pullbackCompIsoOfEq (h : a ≫ b = d) : pullback b ⋙ pullback a ≅ pullback d :=
  (pullbackComp a b).symm ≪≫ eqToIso (by subst h; rfl)

/-- For a reflexive triangle, the comparison is the inverse of `pullbackComp`. -/
@[simp]
theorem pullbackCompIsoOfEq_rfl :
    pullbackCompIsoOfEq (a := a) (b := b) rfl = (pullbackComp a b).symm := by
  simp [pullbackCompIsoOfEq]

/-- The component of the triangle comparison is `pullbackComp` inverted, followed by transport
along the triangle equality. -/
theorem pullbackCompIsoOfEq_hom_app (h : a ≫ b = d) (A : Over Z) :
    (pullbackCompIsoOfEq h).hom.app A =
      (pullbackComp a b).inv.app A ≫ eqToHom (by subst h; rfl) := by
  simp [pullbackCompIsoOfEq, eqToHom_app]

/-- The inverse component of the triangle comparison is transport along the triangle equality,
followed by `pullbackComp`. -/
theorem pullbackCompIsoOfEq_inv_app (h : a ≫ b = d) (A : Over Z) :
    (pullbackCompIsoOfEq h).inv.app A =
      eqToHom (by subst h; rfl) ≫ (pullbackComp a b).hom.app A := by
  simp [pullbackCompIsoOfEq, eqToHom_app]

/-- `pullbackCompIsoOfEq` commutes with the projections to `A`. -/
@[reassoc (attr := simp)]
theorem pullbackCompIsoOfEq_hom_app_left_fst (h : a ≫ b = d) (A : Over Z) :
    ((pullbackCompIsoOfEq h).hom.app A).left ≫ pullback.fst A.hom d =
      pullback.fst (pullback.snd A.hom b) a ≫ pullback.fst A.hom b := by
  subst h
  simp [pullbackCompIsoOfEq, pullbackComp]

/-- `pullbackCompIsoOfEq` commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem pullbackCompIsoOfEq_hom_app_left_snd (h : a ≫ b = d) (A : Over Z) :
    ((pullbackCompIsoOfEq h).hom.app A).left ≫ pullback.snd A.hom d =
      pullback.snd (pullback.snd A.hom b) a :=
  Over.w ((pullbackCompIsoOfEq h).hom.app A)

/-- For a triangle `a ≫ b = d`, exchanging the pullback factors identifies the projection
from the iterated pullback to the pullback along `b` with the map induced by `a`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_hom_app_left_symmetry_inv_map (h : a ≫ b = d) (A : Over Z)
    [HasPullback d A.hom] [HasPullback b A.hom] :
    ((pullbackCompIsoOfEq h).hom.app A).left ≫ (pullbackSymmetry d A.hom).inv ≫
        pullback.map d A.hom b A.hom a (𝟙 _) (𝟙 _) (by simp [h]) (by simp) =
      pullback.fst (pullback.snd A.hom b) a ≫ (pullbackSymmetry b A.hom).inv := by
  apply pullback.hom_ext
  · simp [pullback.condition]
  · simp

/-- The inverse of `pullbackCompIsoOfEq` commutes with the projections to `A`. -/
@[reassoc (attr := simp)]
theorem pullbackCompIsoOfEq_inv_app_left_fst_fst (h : a ≫ b = d) (A : Over Z) :
    ((pullbackCompIsoOfEq h).inv.app A).left ≫ pullback.fst (pullback.snd A.hom b) a ≫
      pullback.fst A.hom b = pullback.fst A.hom d := by
  subst h
  simp [pullbackCompIsoOfEq, pullbackComp]

/-- The inverse of `pullbackCompIsoOfEq` commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem pullbackCompIsoOfEq_inv_app_left_snd (h : a ≫ b = d) (A : Over Z) :
    ((pullbackCompIsoOfEq h).inv.app A).left ≫ pullback.snd (pullback.snd A.hom b) a =
      pullback.snd A.hom d :=
  Over.w ((pullbackCompIsoOfEq h).inv.app A)

/-- The identifications `pullbackCompIsoOfEq` are coherent for three composable morphisms
`x ≫ a ≫ b`: identifying base change along `x ≫ (a ≫ b)` in one step agrees with identifying it
first along `a ≫ b` and then along `(x ≫ a) ≫ b`. -/
theorem pullbackCompIsoOfEq_hom_app_eq {W : C} {x : W ⟶ X} {y : W ⟶ Y} {v : X ⟶ Z} {w : W ⟶ Z}
    [HasPullbacksAlong x] [HasPullbacksAlong y] [HasPullbacksAlong v] [HasPullbacksAlong w]
    (hxa : x ≫ a = y) (hab : a ≫ b = v) (hyb : y ≫ b = w) (hxv : x ≫ v = w) (A : Over Z) :
    (pullbackCompIsoOfEq hxv).hom.app A =
      (pullback x).map ((pullbackCompIsoOfEq hab).inv.app A) ≫
        (pullbackCompIsoOfEq hxa).hom.app ((pullback b).obj A) ≫
          (pullbackCompIsoOfEq hyb).hom.app A := by
  -- The identity is checked on the two projections out of `A ×_Z W`; the projection lemmas for
  -- the middle factor are stated for `A ×_Z Y` as an object of `Over Y`.
  have h₁ := pullbackCompIsoOfEq_hom_app_left_fst_assoc hxa ((pullback b).obj A)
    (pullback.fst A.hom b)
  have h₂ := pullbackCompIsoOfEq_hom_app_left_snd hxa ((pullback b).obj A)
  dsimp only [pullback_obj_hom] at h₁ h₂
  ext1
  apply pullback.hom_ext
  · simp [h₁]
  · simp [h₂]

/-- Let `x ≫ a = y`, `a ≫ b = v`, `y ≫ b = w` and `x ≫ v = w`. If base change along `y` takes
`f : b^* A ⟶ b^* B` to `u : w^* A ⟶ w^* B` up to the comparison isomorphisms, then base change
along `x` takes the base change of `f` along `a`, transported to `v^* A ⟶ v^* B`, to `u`. -/
theorem pullback_map_comp_pullbackCompIsoOfEq_hom_app {W : C} {x : W ⟶ X} {y : W ⟶ Y}
    {v : X ⟶ Z} {w : W ⟶ Z} [HasPullbacksAlong x] [HasPullbacksAlong y] [HasPullbacksAlong v]
    [HasPullbacksAlong w] (hxa : x ≫ a = y) (hab : a ≫ b = v) (hyb : y ≫ b = w)
    (hxv : x ≫ v = w) {A B : Over Z} {f : (pullback b).obj A ⟶ (pullback b).obj B}
    {u : (pullback w).obj A ⟶ (pullback w).obj B}
    (hf : (pullback y).map f ≫ (pullbackCompIsoOfEq hyb).hom.app B =
      (pullbackCompIsoOfEq hyb).hom.app A ≫ u) :
    (pullback x).map ((pullbackCompIsoOfEq hab).inv.app A ≫ (pullback a).map f ≫
        (pullbackCompIsoOfEq hab).hom.app B) ≫ (pullbackCompIsoOfEq hxv).hom.app B =
      (pullbackCompIsoOfEq hxv).hom.app A ≫ u := by
  simp [pullbackCompIsoOfEq_hom_app_eq hxa hab hyb hxv, ← hf,
    ← (pullbackCompIsoOfEq hxa).hom.naturality_assoc f]

/-- For a commuting triangle `a ≫ b = d`, morphisms which agree after base change along `b` agree
after base change along `d`. -/
theorem pullback_map_eq_map_of_comp_eq (h : a ≫ b = d) {A B : Over Z} {u v : A ⟶ B}
    (huv : (pullback b).map u = (pullback b).map v) : (pullback d).map u = (pullback d).map v := by
  rw [← cancel_epi ((pullbackCompIsoOfEq h).hom.app A), ← (pullbackCompIsoOfEq h).hom.naturality,
    ← (pullbackCompIsoOfEq h).hom.naturality]
  simp [huv]

end Triangle

/-- Two arrows agree after base change precisely when their underlying arrows agree after
precomposition with the projection from the base-changed source. -/
theorem pullback_map_eq_map_iff {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    {A B : Over Y} (u v : A ⟶ B) :
    (pullback f).map u = (pullback f).map v ↔
      pullback.fst A.hom f ≫ u.left = pullback.fst A.hom f ≫ v.left := by
  constructor
  · intro h
    simpa using congrArg (fun w ↦ w.left ≫ pullback.fst B.hom f) h
  · intro h
    ext1
    apply pullback.hom_ext
    · simpa using h
    · simp

/-- The underlying morphism of the inverse pullback-adjunction equivalence is postcomposition with
the first pullback projection. -/
@[simp]
theorem mapPullbackAdj_homEquiv_symm_left {X Y : C} (s : Y ⟶ X) [HasPullbacksAlong s]
    (G : Over X) (T : Over Y) (p : T ⟶ (pullback s).obj G) :
    (((mapPullbackAdj s).homEquiv T G).symm p).left = p.left ≫ pullback.fst G.hom s := by
  rw [Adjunction.homEquiv_counit]
  simp

section Transpose

variable {X Y : C} (s : Y ⟶ X) [HasPullbacksAlong s] {A : Over Y} {B : Over X}
  (φ : (Over.map s).obj A ⟶ B)

/-- The first component of the transpose `A ⟶ s^* B` of `φ : s_! A ⟶ B` is `φ`. -/
@[reassoc (attr := simp)]
theorem mapPullbackAdj_homEquiv_left_fst :
    ((mapPullbackAdj s).homEquiv A B φ).left ≫ pullback.fst B.hom s = φ.left := by
  rw [← mapPullbackAdj_homEquiv_symm_left, Equiv.symm_apply_apply]

/-- The second component of the transpose `A ⟶ s^* B` of `φ : s_! A ⟶ B` is the structure morphism
of `A`. -/
@[reassoc (attr := simp)]
theorem mapPullbackAdj_homEquiv_left_snd :
    ((mapPullbackAdj s).homEquiv A B φ).left ≫ pullback.snd B.hom s = A.hom :=
  Over.w ((mapPullbackAdj s).homEquiv A B φ)

/-- The transpose `A ⟶ s^* B` of `φ : s_! A ⟶ B` is an isomorphism if and only if `φ` exhibits `A`
as the pullback of `B` along `s`. -/
theorem isIso_mapPullbackAdj_homEquiv_iff :
    IsIso ((mapPullbackAdj s).homEquiv A B φ) ↔ IsPullback φ.left A.hom B.hom s := by
  have hfst := mapPullbackAdj_homEquiv_left_fst s φ
  have hsnd := mapPullbackAdj_homEquiv_left_snd s φ
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · exact .of_iso_pullback ⟨Over.w φ⟩ (asIso ((mapPullbackAdj s).homEquiv A B φ).left) hfst hsnd
  · have e : (Over.forget Y).map ((mapPullbackAdj s).homEquiv A B φ) = h.isoPullback.hom :=
      pullback.hom_ext (hfst.trans h.isoPullback_hom_fst.symm)
        (hsnd.trans h.isoPullback_hom_snd.symm)
    have : IsIso ((Over.forget Y).map ((mapPullbackAdj s).homEquiv A B φ)) :=
      e ▸ h.isoPullback.isIso_hom
    exact isIso_of_reflects_iso _ (Over.forget Y)

end Transpose

/-- Base change `Over.pullback f : Over Y ⥤ Over X` preserves epimorphisms whenever `Over.forget Y`
does and epimorphisms in `C` are stable under base change. -/
instance preservesEpimorphisms_pullback {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    [(forget Y).PreservesEpimorphisms]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange] :
    (pullback f).PreservesEpimorphisms where
  preserves k _ :=
    have : Epi k.left := (forget Y).map_epi k
    (forget X).epi_of_epi_map <|
      MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
        (isPullback_pullback_map_left f k).flip ‹_›

/-- For a monomorphism `g`, the unit `A ⟶ g^*(g_! A)` of `Over.map g ⊣ Over.pullback g` is an
isomorphism: the square with sides `𝟙 A`, `A ⟶ X`, `A ⟶ Y` and `g` is a pullback. -/
instance isIso_mapPullbackAdj_unit_app {X Y : C} (g : X ⟶ Y) [HasPullbacksAlong g] [Mono g]
    (A : Over X) : IsIso ((mapPullbackAdj g).unit.app A) := by
  have h : IsPullback (𝟙 A.left) A.hom (A.hom ≫ g) g :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have hl : ((mapPullbackAdj g).unit.app A).left = h.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  have : IsIso ((forget X).map ((mapPullbackAdj g).unit.app A)) := by
    rw [forget_map, hl]
    infer_instance
  exact isIso_of_reflects_iso _ (forget X)

/-- Base change along `f` is bijective on morphisms `A ⟶ B` exactly when precomposition with the
counit `(Over.map f).obj ((Over.pullback f).obj A) ⟶ A` of `Over.map f ⊣ Over.pullback f` is a
bijection onto the morphisms `(Over.map f).obj ((Over.pullback f).obj A) ⟶ B`. -/
theorem bijective_pullback_map_iff_bijective_counit_comp {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] (A B : Over Y) :
    Function.Bijective ((pullback f).map : (A ⟶ B) → _) ↔
      Function.Bijective fun u : A ⟶ B ↦ (mapPullbackAdj f).counit.app A ≫ u := by
  -- Precomposition with the counit is base change followed by the adjunction bijection.
  have key : (fun u : A ⟶ B ↦ (mapPullbackAdj f).counit.app A ≫ u) =
      ((mapPullbackAdj f).homEquiv _ _).symm ∘ (pullback f).map := by
    ext1 u
    rw [Function.comp_apply, Adjunction.homEquiv_counit]
    exact ((mapPullbackAdj f).counit.naturality u).symm
  rw [key, (Equiv.bijective _).of_comp_iff']

/-- Base change along `f` is bijective on morphisms `A ⟶ B` over `Y` exactly when every morphism
over `Y` from the pullback of `A` along `f` to `B` extends uniquely to `A`. -/
theorem bijective_pullback_map_iff_existsUnique_hom {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] (A B : Over Y) :
    Function.Bijective ((pullback f).map : (A ⟶ B) → _) ↔
      ∀ v : Limits.pullback A.hom f ⟶ B.left, v ≫ B.hom = pullback.fst _ _ ≫ A.hom →
        ∃! g : A.left ⟶ B.left, g ≫ B.hom = A.hom ∧ pullback.fst _ _ ≫ g = v := by
  rw [bijective_pullback_map_iff_bijective_counit_comp, Function.bijective_iff_existsUnique]
  refine ⟨fun H v hv ↦ ?_, fun H v ↦ ?_⟩
  · obtain ⟨g, hg, huniq⟩ := H (Over.homMk v (hv.trans pullback.condition))
    refine ⟨g.left, ⟨Over.w g, by simpa using congr($(hg).left)⟩, fun g' hg' ↦ ?_⟩
    have : Over.homMk g' hg'.1 = g := huniq _ (by ext1; simpa using hg'.2)
    exact congr($(this).left)
  · obtain ⟨g, ⟨hg, hgv⟩, huniq⟩ := H v.left ((Over.w v).trans pullback.condition.symm)
    refine ⟨Over.homMk g hg, by ext1; simpa using hgv, fun g' hg' ↦ ?_⟩
    ext1
    exact huniq g'.left ⟨Over.w g', by simpa using congr($(hg').left)⟩

/-- Two morphisms `A ⟶ B` agree after base change along `f` exactly when they agree after
precomposition with the counit `(Over.map f).obj ((Over.pullback f).obj A) ⟶ A` of
`Over.map f ⊣ Over.pullback f`. -/
theorem pullback_map_eq_map_iff_counit_comp_eq {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    {A B : Over Y} (u v : A ⟶ B) :
    (pullback f).map u = (pullback f).map v ↔
      (mapPullbackAdj f).counit.app A ≫ u = (mapPullbackAdj f).counit.app A ≫ v := by
  -- Both sides are the transposes of the two base changes under the adjunction bijection.
  rw [← ((mapPullbackAdj f).homEquiv _ _).symm.injective.eq_iff, Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit, Adjunction.counit_naturality, Adjunction.counit_naturality]

section HasBinaryProducts

variable [HasBinaryProducts C]

/-- `Over.star X : C ⥤ Over X` is faithful when every second projection `X ⨯ Y ⟶ Y` is an
epimorphism. -/
instance faithful_star (X : C) [∀ Y : C, Epi (prod.snd : X ⨯ Y ⟶ Y)] : (star X).Faithful := by
  have (Y : C) : Epi ((forgetAdjStar X).counit.app Y) := by
    rw [forgetAdjStar_counit_app]
    exact inferInstanceAs (Epi (prod.snd : X ⨯ Y ⟶ Y))
  exact (forgetAdjStar X).faithful_R_of_epi_counit_app

/-- A family of base-change functors `Over.star (U i) : C ⥤ Over (U i)` is jointly faithful when
the second projections `U i ⨯ Z ⟶ Z` are jointly epimorphic for every `Z : C`. -/
theorem jointlyFaithful_star {I : Type*} (U : I → C)
    (hU : ∀ {Z W : C} (a b : Z ⟶ W),
      (∀ i, (prod.snd : U i ⨯ Z ⟶ Z) ≫ a = prod.snd ≫ b) → a = b) :
    JointlyFaithful (fun i ↦ star (U i)) where
  map_injective {Z W a b} h := hU a b fun i ↦ by
    have hi := ((forgetAdjStar (U i)).counit.naturality a).symm.trans <|
      (congrArg (fun k ↦ (forget (U i)).map k ≫ (forgetAdjStar (U i)).counit.app W) (h i)).trans
        ((forgetAdjStar (U i)).counit.naturality b)
    rwa [Functor.id_map, Functor.id_map, forgetAdjStar_counit_app] at hi

/-- `Over.star X : C ⥤ Over X` preserves epimorphisms whenever `X ⨯ -` does (in particular when
epimorphisms in `C` are stable under base change). -/
instance preservesEpimorphisms_star (X : C) [(prod.functor.obj X).PreservesEpimorphisms] :
    (star X).PreservesEpimorphisms where
  preserves f _ := (forget X).epi_of_epi_map ((prod.functor.obj X).map_epi f)

end HasBinaryProducts

end Over

namespace Limits.Cone

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {J : Type*} [Category* J] {D : J ⥤ C}

section LiftsAlong

variable (c : Cone D)

/-- The morphism `u` between base changes to the cone point lifts to a morphism between the base
changes to `D.obj k` along `g : k ⟶ i`: the base change of the lift to the cone point is `u`, up to
the comparison isomorphisms `Over.pullbackCompIsoOfEq`. -/
def LiftsAlong {i : J} {A B : Over (D.obj i)}
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B) {k : J}
    (g : k ⟶ i) : Prop :=
  ∃ v : (Over.pullback (D.map g)).obj A ⟶ (Over.pullback (D.map g)).obj B,
    (Over.pullback (c.π.app k)).map v ≫ (Over.pullbackCompIsoOfEq (c.w g)).hom.app B =
      (Over.pullbackCompIsoOfEq (c.w g)).hom.app A ≫ u

variable {c}

/-- A lift is a morphism whose base change agrees with the given arrow under the canonical
comparison isomorphisms. -/
theorem liftsAlong_iff {i : J} {A B : Over (D.obj i)}
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B) {k : J}
    (g : k ⟶ i) : c.LiftsAlong u g ↔
      ∃ v : (Over.pullback (D.map g)).obj A ⟶ (Over.pullback (D.map g)).obj B,
        (Over.pullback (c.π.app k)).map v ≫ (Over.pullbackCompIsoOfEq (c.w g)).hom.app B =
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app A ≫ u := Iff.rfl

/-- Identity morphisms lift along every morphism to `i`. -/
@[simp]
theorem liftsAlong_id {i : J} (A : Over (D.obj i)) {k : J} (g : k ⟶ i) :
    c.LiftsAlong (𝟙 ((Over.pullback (c.π.app i)).obj A)) g :=
  ⟨𝟙 _, by simp⟩

/-- Lifts of two composable morphisms along the same morphism to `i` compose to a lift of their
composite. -/
theorem liftsAlong_comp {i : J} {A B E : Over (D.obj i)}
    {u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B}
    {u' : (Over.pullback (c.π.app i)).obj B ⟶ (Over.pullback (c.π.app i)).obj E} {k : J}
    {g : k ⟶ i} (hu : c.LiftsAlong u g) (hu' : c.LiftsAlong u' g) :
    c.LiftsAlong (u ≫ u') g := by
  obtain ⟨v, hv⟩ := hu
  obtain ⟨v', hv'⟩ := hu'
  exact ⟨v ≫ v', by simp [hv', reassoc_of% hv]⟩

omit [HasPullbacks C] in
variable (c) in
/-- If `v` lifts `u` along `g`, its base change along `h`, transported by the comparison
isomorphism for `D.map (h ≫ g)`, pulls back to `u` over the cone point. -/
theorem overPullback_map_comp_eq_precomp {i k l : J} {g : k ⟶ i} (h : l ⟶ k)
    [HasPullbacksAlong (c.π.app i)] [HasPullbacksAlong (c.π.app k)]
    [HasPullbacksAlong (c.π.app l)] [HasPullbacksAlong (D.map g)]
    [HasPullbacksAlong (D.map h)] [HasPullbacksAlong (D.map (h ≫ g))]
    {A B : Over (D.obj i)}
    {u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B}
    {v : (Over.pullback (D.map g)).obj A ⟶ (Over.pullback (D.map g)).obj B}
    (hv : (Over.pullback (c.π.app k)).map v ≫ (Over.pullbackCompIsoOfEq (c.w g)).hom.app B =
      (Over.pullbackCompIsoOfEq (c.w g)).hom.app A ≫ u) :
    (Over.pullback (c.π.app l)).map
        ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).inv.app A ≫
          (Over.pullback (D.map h)).map v ≫
          (Over.pullbackCompIsoOfEq (D.map_comp h g).symm).hom.app B) ≫
      (Over.pullbackCompIsoOfEq (c.w (h ≫ g))).hom.app B =
        (Over.pullbackCompIsoOfEq (c.w (h ≫ g))).hom.app A ≫ u :=
  Over.pullback_map_comp_pullbackCompIsoOfEq_hom_app (c.w h) (D.map_comp h g).symm (c.w g)
    (c.w (h ≫ g)) hv

/-- A lift along `g` base changes to a lift along `h ≫ g`. -/
theorem LiftsAlong.precomp {i : J} {A B : Over (D.obj i)}
    {u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B} {k l : J}
    {g : k ⟶ i} (h : l ⟶ k) (hg : c.LiftsAlong u g) : c.LiftsAlong u (h ≫ g) := by
  obtain ⟨v, hv⟩ := hg
  exact ⟨_, c.overPullback_map_comp_eq_precomp h hv⟩

end LiftsAlong

end Limits.Cone

namespace IsPullback

variable {C : Type u} [Category.{v} C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
  {g : Y ⟶ Z} [HasPullbacksAlong fst] [HasPullbacksAlong g]

/-- The Beck–Chevalley isomorphism of a pullback square `fst ≫ f = snd ≫ g`: base change along
`fst` followed by composition with `snd` is composition with `f` followed by base change along
`g`. On an object `A ⟶ X` it identifies `A ×_X P`, regarded over `Y` through `snd`, with
`A ×_Z Y`. -/
noncomputable def overPullbackCompMapIso (sq : IsPullback fst snd f g) :
    Over.pullback fst ⋙ Over.map snd ≅ Over.map f ⋙ Over.pullback g :=
  NatIso.ofComponents
    (fun A ↦ Over.isoMk ((IsPullback.of_hasPullback A.hom fst).paste_vert sq).isoPullback
      (by simp))
    (fun u ↦ by ext1; apply pullback.hom_ext <;> simp)

@[reassoc (attr := simp)]
theorem overPullbackCompMapIso_hom_app_left_fst (sq : IsPullback fst snd f g) (A : Over X) :
    (sq.overPullbackCompMapIso.hom.app A).left ≫ pullback.fst (A.hom ≫ f) g =
      pullback.fst A.hom fst := by
  simp [overPullbackCompMapIso]

@[reassoc (attr := simp)]
theorem overPullbackCompMapIso_hom_app_left_snd (sq : IsPullback fst snd f g) (A : Over X) :
    (sq.overPullbackCompMapIso.hom.app A).left ≫ pullback.snd (A.hom ≫ f) g =
      pullback.snd A.hom fst ≫ snd := by
  simp [overPullbackCompMapIso]

/-- The Beck–Chevalley isomorphism is compatible with the counits of the adjunctions between
composition and base change, up to the identification of the two composites around the square. -/
theorem map_overPullbackCompMapIso_hom_app_comp_counit (sq : IsPullback fst snd f g)
    (A : Over X) :
    (Over.map g).map (sq.overPullbackCompMapIso.hom.app A) ≫
        (Over.mapPullbackAdj g).counit.app ((Over.map f).obj A) =
      ((Over.mapComp snd g).inv.app ((Over.pullback fst).obj A) ≫
        (Over.mapCongr (snd ≫ g) (fst ≫ f) sq.w.symm).hom.app ((Over.pullback fst).obj A) ≫
        (Over.mapComp fst f).hom.app ((Over.pullback fst).obj A)) ≫
        (Over.map f).map ((Over.mapPullbackAdj fst).counit.app A) := by
  ext1
  simp

/-- For a pullback square `fst ≫ f = snd ≫ g`, an object `A` over `Z` and an object `B` over
`X`, base change along `fst` is bijective on morphisms `B ⟶ f^* A` exactly when base change along
`g` is bijective on morphisms `f_! B ⟶ A`. -/
theorem bijective_over_pullback_map_iff [HasPullbacksAlong f] (sq : IsPullback fst snd f g)
    (A : Over Z) (B : Over X) :
    Function.Bijective ((Over.pullback fst).map : (B ⟶ (Over.pullback f).obj A) → _) ↔
      Function.Bijective ((Over.pullback g).map : ((Over.map f).obj B ⟶ A) → _) := by
  rw [Over.bijective_pullback_map_iff_bijective_counit_comp,
    Over.bijective_pullback_map_iff_bijective_counit_comp]
  -- Pushed forward along `f`, the counit for `fst` at `B` is the counit for `g` at `B` viewed
  -- over `Z`, up to the Beck–Chevalley isomorphism of the square.
  obtain ⟨e, he⟩ : ∃ e : (Over.map f).obj ((Over.map fst).obj ((Over.pullback fst).obj B)) ≅
      (Over.map g).obj ((Over.pullback g).obj ((Over.map f).obj B)),
      e.hom ≫ (Over.mapPullbackAdj g).counit.app ((Over.map f).obj B) =
        (Over.map f).map ((Over.mapPullbackAdj fst).counit.app B) :=
    ⟨Over.isoMk ((Over.forget _).mapIso (sq.overPullbackCompMapIso.app B)) (by simp [sq.w]),
      by ext1; simp⟩
  -- Under `Over.map f ⊣ Over.pullback f`, precomposition with the counit for `fst` becomes
  -- precomposition with `e.hom` and the counit for `g`.
  rw [← (Over.mapPullbackAdj f).map_comp_bijective_iff, ← he]
  simp_rw [Category.assoc]
  exact (Iso.homFromEquiv (Z := A) e.symm).bijective.of_comp_iff' _

/-- Let `Z` over `T` be identified with the base change of `Y` over `S` along `f : T ⟶ S` by an
isomorphism `e` over `T`. Then `Z`, mapped into `Y` through `e`, is the base change of `Y` along
`f`. When `Z` is itself the base change of some `Y'` along `T ⟶ S'`, this is the cartesian square
over `f` needed to glue `Y'` and `Y` along `e`.

`CategoryTheory.IsPullback.of_over_iso` is the analogue with the base map as the first factor of
the pullback. For an isomorphism over `T` it assumes pullbacks along `Y.hom`. Here the base map is
the second factor, as in `Over.pullback`, and pullbacks along `f` suffice. -/
theorem of_over_pullback_iso {S T : C} {f : T ⟶ S} [HasPullbacksAlong f] {Z : Over T} {Y : Over S}
    (e : Z ≅ (Over.pullback f).obj Y) :
    IsPullback (e.hom.left ≫ pullback.fst Y.hom f) Z.hom Y.hom f := by
  -- The structure map of `(Over.pullback f).obj Y` is `pullback.snd Y.hom f` by definition.
  have hw : e.hom.left ≫ pullback.snd Y.hom f = Z.hom := Over.w e.hom
  exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hw]⟩
    ((Over.forget _).mapIso e) rfl hw

end IsPullback

end CategoryTheory
