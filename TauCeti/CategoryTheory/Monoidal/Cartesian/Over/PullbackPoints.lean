/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.BaseChange

/-!
# Sections of the base changes of a monoid object, as points

Let `G` be a monoid object over `S`, for instance a monoid scheme. For `T` over `S`, the sections of
the base change `G ×_S T` over `T` are the points of `G` with values in `T`
(`CategoryTheory.Over.sectionsMulEquivPoints`). This is the isomorphism
`CategoryTheory.Over.sectionsMulEquivOfIsPullback` for the chosen pullbacks.

For a morphism `f : T' ⟶ T` over `S`, the restriction of points along `f` corresponds to the base
change of sections along `f`, for the transition morphism `G ×_S T' ⟶ G ×_S T`, which is Mathlib's
`CategoryTheory.Limits.pullback.mapSnd` (`CategoryTheory.Over.sectionsMulEquivPoints_eq_comp_iff`,
`CategoryTheory.Over.sectionsMulEquivPoints_sectionsPullback`). The transition morphism is
compatible with the multiplications (`CategoryTheory.Over.mul_left_comp_mapSnd`), so it intertwines
the translations by sections which correspond to each other
(`CategoryTheory.Over.leftTranslation_hom_left_comp_mapSnd`).

## Main definitions

* `CategoryTheory.Over.sectionsMulEquivPoints G T`: the isomorphism between the monoid of sections
  of `G ×_S T` over `T` and the monoid of `T`-points of `G`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.Obj

namespace CategoryTheory.Over

attribute [local instance] Over.cartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S : C} {G : Over S} {T T' : Over S}

section Monoid

variable [MonObj G]

variable (G T) in
/-- The sections of `G ×_S T` over `T` are the `T`-points of `G`: a section corresponds to its
composite with the projection to `G`. -/
noncomputable def sectionsMulEquivPoints :
    (𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G) ≃* (T ⟶ G) :=
  sectionsMulEquivOfIsPullback (IsPullback.of_hasPullback G.hom T.hom)
    (mul_left_pullback_fst T.hom G)

/-- The `T`-point of a section is its composite with the projection to `G`. -/
@[simp]
theorem sectionsMulEquivPoints_apply_left (x : 𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G) :
    (sectionsMulEquivPoints G T x).left = x.left ≫ pullback.fst G.hom T.hom :=
  sectionsMulEquivOfIsPullback_apply_left _ _ x

/-- The section of a `T`-point `y` lies over `y`. -/
@[reassoc (attr := simp)]
theorem sectionsMulEquivPoints_symm_apply_left_comp (y : T ⟶ G) :
    ((sectionsMulEquivPoints G T).symm y).left ≫ pullback.fst G.hom T.hom = y.left := by
  rw [← sectionsMulEquivPoints_apply_left, MulEquiv.apply_symm_apply]

/-- For `f : T' ⟶ T` over `S`, the point of a section `x'` of `G ×_S T'` is the restriction along
`f` of the point of a section `x` of `G ×_S T` exactly when `x'` lies over `x`. -/
theorem sectionsMulEquivPoints_eq_comp_iff (f : T' ⟶ T)
    {x' : 𝟙_ (Over T'.left) ⟶ (Over.pullback T'.hom).obj G}
    {x : 𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G} :
    sectionsMulEquivPoints G T' x' = f ≫ sectionsMulEquivPoints G T x ↔
      x'.left ≫ pullback.mapSnd G.hom T.hom T'.hom f.left (Over.w f) = f.left ≫ x.left := by
  have h : x.left ≫ pullback.snd G.hom T.hom = 𝟙 T.left := by simpa using Over.w x
  have h' : x'.left ≫ pullback.snd G.hom T'.hom = 𝟙 T'.left := by simpa using Over.w x'
  rw [Over.OverMorphism.ext_iff, Over.comp_left, sectionsMulEquivPoints_apply_left,
    sectionsMulEquivPoints_apply_left]
  refine ⟨fun hx ↦ pullback.hom_ext (by simpa using hx) ?_, fun hx ↦ ?_⟩
  · rw [Category.assoc, pullback.mapSnd_snd, reassoc_of% h', Category.assoc, h]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · simpa using hx =≫ pullback.fst G.hom T.hom

/-- The transition morphism `G ×_S T' ⟶ G ×_S T` of a morphism `T' ⟶ T` over `S` is compatible with
the multiplications. -/
@[reassoc]
theorem mul_left_comp_mapSnd (f : T' ⟶ T) :
    μ[(Over.pullback T'.hom).obj G].left ≫
        pullback.mapSnd G.hom T.hom T'.hom f.left (Over.w f) =
      pullback.map ((Over.pullback T'.hom).obj G).hom ((Over.pullback T'.hom).obj G).hom
        ((Over.pullback T.hom).obj G).hom ((Over.pullback T.hom).obj G).hom
        (pullback.mapSnd G.hom T.hom T'.hom f.left (Over.w f))
        (pullback.mapSnd G.hom T.hom T'.hom f.left (Over.w f)) f.left
        (isPullback_mapSnd_snd f.left T.hom (Over.w f) G.hom).w.symm
        (isPullback_mapSnd_snd f.left T.hom (Over.w f) G.hom).w.symm ≫
        μ[(Over.pullback T.hom).obj G].left :=
  mul_left_comp_of_mul_left_comp_comp (A := (Over.pullback T'.hom).obj G)
    (P := (Over.pullback T.hom).obj G) (pr := pullback.fst G.hom T.hom)
    pullback.condition (mul_left_pullback_fst T.hom G) (fun h h' ↦ pullback.hom_ext h h')
    (isPullback_mapSnd_snd f.left T.hom (Over.w f) G.hom).w (ψ := pullback.fst G.hom T'.hom)
    (pullback.mapSnd_fst ..) (u := T'.hom) pullback.condition (mul_left_pullback_fst T'.hom G)

/-- The point of the base change of a section `x` along `f : T' ⟶ T` is the restriction of its
point. -/
@[simp]
theorem sectionsMulEquivPoints_sectionsPullback (f : T' ⟶ T)
    (x : 𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G) :
    sectionsMulEquivPoints G T' (sectionsPullback
      (isPullback_mapSnd_snd f.left T.hom (Over.w f) G.hom) (mul_left_comp_mapSnd f) x) =
        f ≫ sectionsMulEquivPoints G T x :=
  (sectionsMulEquivPoints_eq_comp_iff f).2 (sectionsPullback_left_comp _ _ x)

end Monoid

/-- The transition morphism `G ×_S T' ⟶ G ×_S T` of a morphism `f : T' ⟶ T` over `S` intertwines the
translation by a section `x'` of `G ×_S T'` with the translation by a section `x` of `G ×_S T`, when
the point of `x'` is the restriction along `f` of the point of `x`. -/
@[reassoc]
theorem leftTranslation_hom_left_comp_mapSnd [GrpObj G] (f : T' ⟶ T)
    {x' : 𝟙_ (Over T'.left) ⟶ (Over.pullback T'.hom).obj G}
    {x : 𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G}
    (h : sectionsMulEquivPoints G T' x' = f ≫ sectionsMulEquivPoints G T x) :
    (TauCeti.leftTranslation x').hom.left ≫
        pullback.mapSnd G.hom T.hom T'.hom f.left (Over.w f) =
      pullback.mapSnd G.hom T.hom T'.hom f.left (Over.w f) ≫
        (TauCeti.leftTranslation x).hom.left := by
  simpa only [TauCeti.leftTranslation_hom] using TauCeti.MonObj.mulLeft_left_comp_of_mul_left_comp
    (G := (Over.pullback T.hom).obj G) (G' := (Over.pullback T'.hom).obj G) _
    (isPullback_mapSnd_snd f.left T.hom (Over.w f) G.hom).w (mul_left_comp_mapSnd f)
    ((sectionsMulEquivPoints_eq_comp_iff f).1 h)

end CategoryTheory.Over
