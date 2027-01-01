/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Etale.ExtensionByZero
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Restriction
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Composition and base change for extension by zero on the small étale site

Extension by zero `j_!` along an étale morphism `j` is left adjoint to the inverse image `j^*`.
Comparisons between inverse images therefore give comparisons between extensions by zero.

* **Composition**: `(𝟙 X)_! ≅ 𝟭` and `(j ≫ k)_! ≅ j_! ⋙ k_!` correspond under the adjunctions to
  the comparisons `(𝟙 X)^* ≅ 𝟭` and `(j ≫ k)^* ≅ k^* ⋙ j^*`. They satisfy the two unit laws and the
  associativity law of a pseudofunctor.
* **Base change**: a commutative square `g' ≫ j = j' ≫ g` with `j` and `j'` étale gives a map
  `j'_! g'^* F ⟶ g^* j_! F`, natural in `F`. It is the mate of the comparison
  `g'^* j^* ≅ j'^* g^*`. If the square is Cartesian, the map is an isomorphism, for an arbitrary
  morphism `g`. Indeed, it is conjugate to the base-change map `j^* g_* ⟶ g'_* j'^*` of direct
  images.
* **Pasting**: the base-change maps are compatible with composition of the morphisms `g` and with
  composition of the étale morphisms `j`.

The coefficients are an arbitrary category `A` for which the functors involved exist.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroId` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroComp`: extension by zero along an identity
  and along a composite.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroCongr`: extension by zero along equal
  morphisms.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroComp_id_left`,
  `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroComp_id_right` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroComp_assoc`: the unit and associativity
  laws.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroBaseChangeMap`: the base-change map.
* `AlgebraicGeometry.Scheme.Hom.isIso_smallEtaleExtensionByZeroBaseChangeMap_of_isPullback` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroBaseChangeIso`: the base-change map of a
  Cartesian square is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroBaseChangeMap_paste` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroBaseChangeMap_comp`: pasting of squares.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroBaseChangeMap_id_right` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroBaseChangeMap_id_left`: the base-change
  maps of the squares with `g = 𝟙 X` and with `j = 𝟙 X`.

## References

* The Stacks Project, Section 59.70, Extension by zero (tag 03S2).
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

variable (A : Type*) [Category* A]

section Composition

variable {W X Y Z : Scheme.{u}}

/-- Extension by zero along `𝟙 X` exists for every coefficient category. -/
instance isRightAdjoint_sheafPushforwardContinuous_smallEtaleMap_id (X : Scheme.{u}) :
    ((𝟙 X : X ⟶ X).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology X)).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso
    (Functor.sheafPushforwardContinuousId' (smallEtaleMapId X) A (smallEtaleTopology X)).symm

/-- Extension by zero along `𝟙 X` is naturally isomorphic to the identity functor. -/
noncomputable def smallEtaleExtensionByZeroId (X : Scheme.{u}) :
    (𝟙 X : X ⟶ X).smallEtaleExtensionByZero A ≅ 𝟭 (Sheaf (smallEtaleTopology X) A) :=
  Functor.sheafPullbackId' (smallEtaleMapId X) A (smallEtaleTopology X)

/-- The comparison `(𝟙 X)_! ≅ 𝟭` is the comparison of sheaf pullbacks along
`smallEtaleMapId X`. -/
theorem smallEtaleExtensionByZeroId_def (X : Scheme.{u}) :
    smallEtaleExtensionByZeroId A X =
      Functor.sheafPullbackId' (smallEtaleMapId X) A (smallEtaleTopology X) := (rfl)

/-- Passing from `j_! ⊣ j^*` to the adjunction of `j_!` with restriction along `j.smallEtaleMap`
is the identification of `j^*` with that restriction. -/
private theorem conjugateEquiv_smallEtaleExtensionByZeroAdjunction_id (j : X ⟶ Y) [Etale j]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint] :
    conjugateEquiv (j.smallEtaleExtensionByZeroAdjunction A)
        (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X) (smallEtaleTopology Y))
        (𝟙 (j.smallEtaleExtensionByZero A)) =
      (j.smallEtalePullbackIsoMapPushforward A).hom := by
  rw [smallEtaleExtensionByZeroAdjunction_def, Adjunction.conjugateEquiv_ofNatIsoRight_self,
    Iso.symm_inv]

/-- The inverse of `conjugateEquiv_smallEtaleExtensionByZeroAdjunction_id`. -/
private theorem conjugateEquiv_sheafAdjunctionContinuous_smallEtaleMap_id (j : X ⟶ Y) [Etale j]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint] :
    conjugateEquiv
        (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X) (smallEtaleTopology Y))
        (j.smallEtaleExtensionByZeroAdjunction A) (𝟙 (j.smallEtaleExtensionByZero A)) =
      (j.smallEtalePullbackIsoMapPushforward A).inv := by
  rw [smallEtaleExtensionByZeroAdjunction_def, Adjunction.conjugateEquiv_self_ofNatIsoRight,
    Iso.symm_hom]

/-- Under the adjunctions, the comparison `(𝟙 X)_! ≅ 𝟭` corresponds to the inverse of
`(𝟙 X)^* ≅ 𝟭`. -/
@[simp]
theorem conjugateEquiv_smallEtaleExtensionByZeroId_hom (X : Scheme.{u}) :
    conjugateEquiv .id ((𝟙 X : X ⟶ X).smallEtaleExtensionByZeroAdjunction A)
        (smallEtaleExtensionByZeroId A X).hom =
      (smallEtalePullbackId X A).inv := by
  rw [← Category.id_comp (smallEtaleExtensionByZeroId A X).hom,
    ← conjugateEquiv_comp _ ((𝟙 X : X ⟶ X).smallEtaleMap.sheafAdjunctionContinuous A
      (smallEtaleTopology X) (smallEtaleTopology X)),
    conjugateEquiv_sheafAdjunctionContinuous_smallEtaleMap_id, smallEtaleExtensionByZeroId_def,
    Functor.conjugateEquiv_sheafPullbackId'_hom]
  exact congrArg Iso.inv (Iso.ext (smallEtalePullbackId_hom_eq A X) : smallEtalePullbackId X A =
    (𝟙 X : X ⟶ X).smallEtalePullbackIsoMapPushforward A ≪≫
      Functor.sheafPushforwardContinuousId' (smallEtaleMapId X) A (smallEtaleTopology X)).symm

/-- Under the adjunctions, the inverse of the comparison `(𝟙 X)_! ≅ 𝟭` corresponds to
`(𝟙 X)^* ≅ 𝟭`. -/
@[simp]
theorem conjugateEquiv_smallEtaleExtensionByZeroId_inv (X : Scheme.{u}) :
    conjugateEquiv ((𝟙 X : X ⟶ X).smallEtaleExtensionByZeroAdjunction A) .id
        (smallEtaleExtensionByZeroId A X).inv =
      (smallEtalePullbackId X A).hom :=
  congrArg Iso.inv (Iso.ext (conjugateEquiv_smallEtaleExtensionByZeroId_hom A X) :
    conjugateIsoEquiv _ _ (smallEtaleExtensionByZeroId A X) = (smallEtalePullbackId X A).symm)

section Comp

variable (j : X ⟶ Y) (k : Y ⟶ Z) [Etale j] [Etale k]
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]
  [(k.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology Y)
    (smallEtaleTopology Z)).IsRightAdjoint]

/-- If extension by zero exists along the étale morphisms `j` and `k`, then it exists along
`j ≫ k`. -/
theorem isRightAdjoint_sheafPushforwardContinuous_smallEtaleMap_comp :
    ((j ≫ k).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Z)).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso
    (Functor.sheafPushforwardContinuousComp' (smallEtaleMapComp j k).symm A
      (smallEtaleTopology X) (smallEtaleTopology Y) (smallEtaleTopology Z))

variable [((j ≫ k).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Z)).IsRightAdjoint]

/-- **Composition of extensions by zero**: `(j ≫ k)_! ≅ j_! ⋙ k_!` for étale `j` and `k`. -/
noncomputable def smallEtaleExtensionByZeroComp :
    (j ≫ k).smallEtaleExtensionByZero A ≅
      j.smallEtaleExtensionByZero A ⋙ k.smallEtaleExtensionByZero A :=
  (Functor.sheafPullbackComp' (smallEtaleMapComp j k).symm A (smallEtaleTopology X)
    (smallEtaleTopology Y) (smallEtaleTopology Z)).symm

/-- The comparison `(j ≫ k)_! ≅ j_! ⋙ k_!` is the comparison of sheaf pullbacks along
`smallEtaleMapComp j k`. -/
theorem smallEtaleExtensionByZeroComp_def :
    j.smallEtaleExtensionByZeroComp A k =
      (Functor.sheafPullbackComp' (smallEtaleMapComp j k).symm A (smallEtaleTopology X)
        (smallEtaleTopology Y) (smallEtaleTopology Z)).symm := (rfl)

/-- Under the adjunctions, the comparison `(j ≫ k)_! ≅ j_! ⋙ k_!` corresponds to the inverse of
`(j ≫ k)^* ≅ k^* ⋙ j^*`. -/
@[simp]
theorem conjugateEquiv_smallEtaleExtensionByZeroComp_hom :
    conjugateEquiv
        ((j.smallEtaleExtensionByZeroAdjunction A).comp (k.smallEtaleExtensionByZeroAdjunction A))
        ((j ≫ k).smallEtaleExtensionByZeroAdjunction A)
        (j.smallEtaleExtensionByZeroComp A k).hom =
      (j.smallEtalePullbackComp k A).inv := by
  let aj := j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)
  let ak := k.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology Y)
    (smallEtaleTopology Z)
  let ajk := (j ≫ k).smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Z)
  have h : (j.smallEtaleExtensionByZeroComp A k).hom =
      𝟙 _ ≫ (j.smallEtaleExtensionByZeroComp A k).hom ≫
        Functor.whiskerRight (𝟙 (j.smallEtaleExtensionByZero A)) _ ≫
          Functor.whiskerLeft _ (𝟙 (k.smallEtaleExtensionByZero A)) := by simp
  rw [h, ← conjugateEquiv_comp _ ajk, ← conjugateEquiv_comp _ (aj.comp ak),
    ← conjugateEquiv_comp _ ((j.smallEtaleExtensionByZeroAdjunction A).comp ak),
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    conjugateEquiv_smallEtaleExtensionByZeroAdjunction_id,
    conjugateEquiv_smallEtaleExtensionByZeroAdjunction_id,
    conjugateEquiv_sheafAdjunctionContinuous_smallEtaleMap_id, smallEtaleExtensionByZeroComp_def,
    Iso.symm_hom, Functor.conjugateEquiv_sheafPullbackComp'_inv, Iso.comp_inv_eq,
    Iso.eq_inv_comp, ← smallEtalePullbackComp_hom_comp_smallEtalePullbackIsoMapPushforward]
  simp

/-- Under the adjunctions, the inverse of the comparison `(j ≫ k)_! ≅ j_! ⋙ k_!` corresponds to
`(j ≫ k)^* ≅ k^* ⋙ j^*`. -/
@[simp]
theorem conjugateEquiv_smallEtaleExtensionByZeroComp_inv :
    conjugateEquiv ((j ≫ k).smallEtaleExtensionByZeroAdjunction A)
        ((j.smallEtaleExtensionByZeroAdjunction A).comp (k.smallEtaleExtensionByZeroAdjunction A))
        (j.smallEtaleExtensionByZeroComp A k).inv =
      (j.smallEtalePullbackComp k A).hom :=
  congrArg Iso.inv (Iso.ext (j.conjugateEquiv_smallEtaleExtensionByZeroComp_hom A k) :
    conjugateIsoEquiv _ _ (j.smallEtaleExtensionByZeroComp A k) =
      (j.smallEtalePullbackComp k A).symm)

end Comp

section Congr

variable {j j' : X ⟶ Y} [Etale j] [Etale j']
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]
  [(j'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]

/-- Equal étale morphisms have naturally isomorphic extensions by zero. -/
noncomputable def smallEtaleExtensionByZeroCongr (h : j = j') :
    j.smallEtaleExtensionByZero A ≅ j'.smallEtaleExtensionByZero A :=
  Functor.sheafPullbackIso (smallEtaleMapCongr h) A (smallEtaleTopology X) (smallEtaleTopology Y)

omit [(j'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint] in
/-- `smallEtaleExtensionByZeroCongr` at `rfl` is the identity. -/
@[simp]
theorem smallEtaleExtensionByZeroCongr_refl :
    smallEtaleExtensionByZeroCongr A (rfl : j = j) = Iso.refl _ := by
  rw [smallEtaleExtensionByZeroCongr, smallEtaleMapCongr_refl, Functor.sheafPullbackIso_refl]

/-- The comparison `j_! ≅ j'_!` for `j = j'` is the comparison of sheaf pullbacks along
`smallEtaleMapCongr h`. -/
theorem smallEtaleExtensionByZeroCongr_def (h : j = j') :
    smallEtaleExtensionByZeroCongr A h =
      Functor.sheafPullbackIso (smallEtaleMapCongr h) A (smallEtaleTopology X)
        (smallEtaleTopology Y) := (rfl)

/-- `smallEtaleExtensionByZeroCongr` sends the reversed equality to the inverse isomorphism. -/
@[simp]
theorem smallEtaleExtensionByZeroCongr_symm (h : j = j') :
    (smallEtaleExtensionByZeroCongr A h).symm = smallEtaleExtensionByZeroCongr A h.symm := by
  subst h
  simp

/-- The morphism-level form of `smallEtaleExtensionByZeroCongr_symm`. -/
@[simp]
theorem smallEtaleExtensionByZeroCongr_inv (h : j = j') :
    (smallEtaleExtensionByZeroCongr A h).inv = (smallEtaleExtensionByZeroCongr A h.symm).hom := by
  rw [← Iso.symm_hom, smallEtaleExtensionByZeroCongr_symm]

section Trans

variable {j'' : X ⟶ Y} [Etale j'']
  [(j''.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]

/-- `smallEtaleExtensionByZeroCongr` sends a composite of equalities to the composite
isomorphism. -/
@[simp]
theorem smallEtaleExtensionByZeroCongr_trans (h : j = j') (h' : j' = j'') :
    smallEtaleExtensionByZeroCongr A h ≪≫ smallEtaleExtensionByZeroCongr A h' =
      smallEtaleExtensionByZeroCongr A (h.trans h') := by
  subst h h'
  simp

/-- The morphism-level form of `smallEtaleExtensionByZeroCongr_trans`. -/
@[reassoc (attr := simp)]
theorem smallEtaleExtensionByZeroCongr_hom_comp_hom (h : j = j') (h' : j' = j'') :
    (smallEtaleExtensionByZeroCongr A h).hom ≫ (smallEtaleExtensionByZeroCongr A h').hom =
      (smallEtaleExtensionByZeroCongr A (h.trans h')).hom := by
  rw [← Iso.trans_hom, smallEtaleExtensionByZeroCongr_trans]

end Trans

/-- Under the adjunctions, the comparison `j_! ≅ j'_!` for `j = j'` corresponds to the comparison
`j'^* ≅ j^*`. -/
@[simp]
theorem conjugateEquiv_smallEtaleExtensionByZeroCongr_hom (h : j = j') :
    conjugateEquiv (j'.smallEtaleExtensionByZeroAdjunction A)
        (j.smallEtaleExtensionByZeroAdjunction A) (smallEtaleExtensionByZeroCongr A h).hom =
      (smallEtalePullbackCongr h.symm A).hom := by
  subst h
  simp

end Congr

section Coherence

/-- The comparison along a factorization `jk = j ≫ k`, as a comparison of sheaf pullbacks. -/
private theorem sheafPullbackComp'_smallEtaleMapComp (j : X ⟶ Y) (k : Y ⟶ Z) (jk : X ⟶ Z)
    [Etale j] [Etale k] [Etale jk] (h : j ≫ k = jk)
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [(k.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology Y)
      (smallEtaleTopology Z)).IsRightAdjoint]
    [((j ≫ k).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Z)).IsRightAdjoint]
    [(jk.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Z)).IsRightAdjoint] :
    Functor.sheafPullbackComp' ((smallEtaleMapComp j k).symm ≪≫ smallEtaleMapCongr h) A
        (smallEtaleTopology X) (smallEtaleTopology Y) (smallEtaleTopology Z) =
      (j.smallEtaleExtensionByZeroComp A k).symm ≪≫ smallEtaleExtensionByZeroCongr A h := by
  subst h
  simp [smallEtaleExtensionByZeroComp_def]

/-- **Left unit law** for extension by zero along `𝟙 X ≫ j = j`. -/
theorem smallEtaleExtensionByZeroComp_id_left (j : X ⟶ Y) [Etale j]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [((𝟙 X ≫ j).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint] :
    (smallEtaleExtensionByZeroComp A (𝟙 X) j).symm ≪≫
        smallEtaleExtensionByZeroCongr A (Category.id_comp j) =
      Functor.isoWhiskerRight (smallEtaleExtensionByZeroId A X) (j.smallEtaleExtensionByZero A) ≪≫
        Functor.leftUnitor _ := by
  rw [← sheafPullbackComp'_smallEtaleMapComp, smallEtaleExtensionByZeroId_def]
  refine Functor.sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId' _ _ A _ _ fun V ↦ ?_
  apply Etale.hom_ext
  simp only [Functor.id_obj, Functor.comp_obj, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Category.assoc, Etale.comp_left, smallEtaleMapCongr_inv_app_left,
    smallEtaleMapComp_hom_app_left, smallEtaleMap_map_left, smallEtaleMapId_hom_app_left,
    Etale.id_left]
  -- What is left is a composite of identities, on objects `((smallEtaleMap _).obj V).left`. These
  -- are `V.left` by `smallEtaleMap_obj_left`, which is not a `dsimp` lemma, so `simp` cannot rewrite
  -- them in the types of the morphisms and does not match `id_comp`.
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- **Right unit law** for extension by zero along `j ≫ 𝟙 Y = j`. -/
theorem smallEtaleExtensionByZeroComp_id_right (j : X ⟶ Y) [Etale j]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [((j ≫ 𝟙 Y).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint] :
    (j.smallEtaleExtensionByZeroComp A (𝟙 Y)).symm ≪≫
        smallEtaleExtensionByZeroCongr A (Category.comp_id j) =
      Functor.isoWhiskerLeft (j.smallEtaleExtensionByZero A) (smallEtaleExtensionByZeroId A Y) ≪≫
        Functor.rightUnitor _ := by
  rw [← sheafPullbackComp'_smallEtaleMapComp, smallEtaleExtensionByZeroId_def]
  refine Functor.sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId' _ _ A _ _ fun V ↦ ?_
  apply Etale.hom_ext
  simp only [Functor.id_obj, Functor.comp_obj, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Category.assoc, Etale.comp_left, smallEtaleMapCongr_inv_app_left,
    smallEtaleMapComp_hom_app_left, smallEtaleMapId_hom_app_left, Etale.id_left]
  -- What is left is a composite of identities, on objects `((smallEtaleMap _).obj V).left`. These
  -- are `V.left` by `smallEtaleMap_obj_left`, which is not a `dsimp` lemma, so `simp` cannot rewrite
  -- them in the types of the morphisms and does not match `id_comp`.
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- **Associativity** of the composition of extensions by zero: the two identifications
`i_! ⋙ j_! ⋙ k_! ≅ (i ≫ j ≫ k)_!`, through `(j ≫ k)_!` and through `(i ≫ j)_!`, agree. -/
theorem smallEtaleExtensionByZeroComp_assoc (i : W ⟶ X) (j : X ⟶ Y) (k : Y ⟶ Z)
    [Etale i] [Etale j] [Etale k]
    [(i.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology W)
      (smallEtaleTopology X)).IsRightAdjoint]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [(k.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology Y)
      (smallEtaleTopology Z)).IsRightAdjoint]
    [((i ≫ j).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology W)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [((j ≫ k).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Z)).IsRightAdjoint]
    [(((i ≫ j) ≫ k).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology W)
      (smallEtaleTopology Z)).IsRightAdjoint]
    [((i ≫ j ≫ k).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology W)
      (smallEtaleTopology Z)).IsRightAdjoint] :
    Functor.isoWhiskerLeft (i.smallEtaleExtensionByZero A)
          (j.smallEtaleExtensionByZeroComp A k).symm ≪≫
        (i.smallEtaleExtensionByZeroComp A (j ≫ k)).symm =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (i.smallEtaleExtensionByZeroComp A j).symm
            (k.smallEtaleExtensionByZero A) ≪≫
          ((i ≫ j).smallEtaleExtensionByZeroComp A k).symm ≪≫
            smallEtaleExtensionByZeroCongr A (Category.assoc i j k) := by
  rw [← sheafPullbackComp'_smallEtaleMapComp, smallEtaleExtensionByZeroComp_def,
    smallEtaleExtensionByZeroComp_def, smallEtaleExtensionByZeroComp_def]
  refine Functor.sheafPullbackComp'_assoc _ _ _ _ A _ _ _ _ fun V ↦ ?_
  apply Etale.hom_ext
  simp only [Functor.comp_obj, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc,
    Etale.comp_left, smallEtaleMapCongr_inv_app_left, smallEtaleMapComp_hom_app_left,
    smallEtaleMap_map_left]
  -- What is left is a composite of identities, on objects `((smallEtaleMap _).obj V).left`. These
  -- are `V.left` by `smallEtaleMap_obj_left`, which is not a `dsimp` lemma, so `simp` cannot rewrite
  -- them in the types of the morphisms and does not match `id_comp`.
  exact Category.id_comp _

end Coherence

end Composition

section BaseChange

variable {U X U' X' : Scheme.{u}} (j : U ⟶ X) (g : X' ⟶ X) (j' : U' ⟶ X') (g' : U' ⟶ U)
  [Etale j] [Etale j']
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
    (smallEtaleTopology X)).IsRightAdjoint]
  [(j'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U')
    (smallEtaleTopology X')).IsRightAdjoint]
  [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]

/-- **The base-change map for extension by zero.** For a commutative square `g' ≫ j = j' ≫ g` with
`j` and `j'` étale, this is the natural map `j'_! g'^* F ⟶ g^* j_! F`. It is the mate of the
comparison `g'^* j^* ≅ j'^* g^*` of inverse images. -/
noncomputable def smallEtaleExtensionByZeroBaseChangeMap (w : g' ≫ j = j' ≫ g) :
    g'.smallEtalePullback A ⋙ j'.smallEtaleExtensionByZero A ⟶
      j.smallEtaleExtensionByZero A ⋙ g.smallEtalePullback A :=
  (mateEquiv (j.smallEtaleExtensionByZeroAdjunction A)
    (j'.smallEtaleExtensionByZeroAdjunction A)).symm (g.smallEtalePullbackSquareIso j g' j' A w).hom

/-- The mate of the base-change map for extension by zero is the comparison of inverse images. -/
theorem mateEquiv_smallEtaleExtensionByZeroBaseChangeMap (w : g' ≫ j = j' ≫ g) :
    mateEquiv (j.smallEtaleExtensionByZeroAdjunction A) (j'.smallEtaleExtensionByZeroAdjunction A)
        (j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' w) =
      (g.smallEtalePullbackSquareIso j g' j' A w).hom :=
  Equiv.apply_symm_apply _ _

/-- The transpose of the base-change map `j'_! g'^* F ⟶ g^* j_! F` is the composite
`g'^* F ⟶ g'^* j^* j_! F ≅ j'^* g^* j_! F` of the unit and the comparison of inverse images. -/
@[reassoc]
theorem unit_smallEtaleExtensionByZeroBaseChangeMap_app (w : g' ≫ j = j' ≫ g)
    (F : Sheaf (smallEtaleTopology U) A) :
    (j'.smallEtaleExtensionByZeroAdjunction A).unit.app ((g'.smallEtalePullback A).obj F) ≫
        (j'.smallEtalePullback A).map
          ((j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' w).app F) =
      (g'.smallEtalePullback A).map ((j.smallEtaleExtensionByZeroAdjunction A).unit.app F) ≫
        (g.smallEtalePullbackSquareIso j g' j' A w).hom.app
          ((j.smallEtaleExtensionByZero A).obj F) :=
  (unit_mateEquiv_symm (j.smallEtaleExtensionByZeroAdjunction A)
    (j'.smallEtaleExtensionByZeroAdjunction A) _ F).symm

/-- The base-change map followed by `g^*` of the counit `j_! j^* F ⟶ F` is the composite
`j'_! g'^* j^* F ≅ j'_! j'^* g^* F ⟶ g^* F` of the comparison of inverse images and the counit. -/
@[reassoc]
theorem smallEtaleExtensionByZeroBaseChangeMap_app_counit (w : g' ≫ j = j' ≫ g)
    (F : Sheaf (smallEtaleTopology X) A) :
    (j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' w).app ((j.smallEtalePullback A).obj F) ≫
        (g.smallEtalePullback A).map ((j.smallEtaleExtensionByZeroAdjunction A).counit.app F) =
      (j'.smallEtaleExtensionByZero A).map
          ((g.smallEtalePullbackSquareIso j g' j' A w).hom.app F) ≫
        (j'.smallEtaleExtensionByZeroAdjunction A).counit.app ((g.smallEtalePullback A).obj F) :=
  (mateEquiv_counit_symm (j.smallEtaleExtensionByZeroAdjunction A)
    (j'.smallEtaleExtensionByZeroAdjunction A) _ F).symm

/-- The base-change map `j'_! g'^* ⟶ g^* j_!` for extension by zero is conjugate to the base-change
map `j^* g_* ⟶ g'_* j'^*` for direct images. -/
@[simp]
theorem conjugateEquiv_smallEtaleExtensionByZeroBaseChangeMap (w : g' ≫ j = j' ≫ g) :
    conjugateEquiv ((j.smallEtaleExtensionByZeroAdjunction A).comp (g.smallEtaleAdjunction A))
        ((g'.smallEtaleAdjunction A).comp (j'.smallEtaleExtensionByZeroAdjunction A))
        (j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' w) =
      g.smallEtalePushforwardBaseChangeMap j g' j' A w := by
  rw [← iterated_mateEquiv_conjugateEquiv, mateEquiv_smallEtaleExtensionByZeroBaseChangeMap,
    smallEtalePushforwardBaseChangeMap_def]

variable {j g j' g'}

/-- **Base change for extension by zero.** For a Cartesian square with `j` étale and `g` arbitrary,
the base-change map `j'_! g'^* ⟶ g^* j_!` is an isomorphism. -/
theorem isIso_smallEtaleExtensionByZeroBaseChangeMap_of_isPullback (sq : IsPullback g' j' j g) :
    IsIso (j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' sq.w) := by
  have := isIso_smallEtalePushforwardBaseChangeMap_of_isPullback sq A
  rw [← conjugateEquiv_smallEtaleExtensionByZeroBaseChangeMap] at this
  exact conjugateEquiv_of_iso
    ((j.smallEtaleExtensionByZeroAdjunction A).comp (g.smallEtaleAdjunction A))
    ((g'.smallEtaleAdjunction A).comp (j'.smallEtaleExtensionByZeroAdjunction A)) _

/-- **Base change for extension by zero**, as an isomorphism `j'_! g'^* ≅ g^* j_!`, for a Cartesian
square with `j` étale and `g` arbitrary. -/
noncomputable def smallEtaleExtensionByZeroBaseChangeIso (sq : IsPullback g' j' j g) :
    g'.smallEtalePullback A ⋙ j'.smallEtaleExtensionByZero A ≅
      j.smallEtaleExtensionByZero A ⋙ g.smallEtalePullback A :=
  have := isIso_smallEtaleExtensionByZeroBaseChangeMap_of_isPullback A sq
  asIso (j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' sq.w)

/-- The forward map of the base-change isomorphism is the base-change map. -/
@[simp]
theorem smallEtaleExtensionByZeroBaseChangeIso_hom (sq : IsPullback g' j' j g) :
    (smallEtaleExtensionByZeroBaseChangeIso A sq).hom =
      j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' sq.w :=
  (rfl)

end BaseChange

section Identity

/-- **Base change along an identity.** For the square `𝟙 U ≫ j = j ≫ 𝟙 X`, the base-change map
`j_! (𝟙 U)^* ⟶ (𝟙 X)^* j_!` is the composite of the comparisons `(𝟙 U)^* ≅ 𝟭` and
`𝟭 ≅ (𝟙 X)^*`. -/
theorem smallEtaleExtensionByZeroBaseChangeMap_id_right {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology X)).IsRightAdjoint] (w : 𝟙 U ≫ j = j ≫ 𝟙 X) :
    j.smallEtaleExtensionByZeroBaseChangeMap A (𝟙 X) j (𝟙 U) w =
      (Functor.isoWhiskerRight (smallEtalePullbackId U A) (j.smallEtaleExtensionByZero A) ≪≫
        Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm ≪≫
          Functor.isoWhiskerLeft (j.smallEtaleExtensionByZero A)
            (smallEtalePullbackId X A).symm).hom := by
  let adj := j.smallEtaleExtensionByZeroAdjunction A
  apply (mateEquiv adj adj).injective
  rw [mateEquiv_smallEtaleExtensionByZeroBaseChangeMap, smallEtalePullbackSquareIso_id, eq_comm,
    Adjunction.mateEquiv_eq_iff_unit]
  intro F
  have h := (smallEtalePullbackId U A).hom.naturality (adj.unit.app F)
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map] at h
  simp [reassoc_of% h]

/-- **Base change for the extension by zero along an identity.** For the square
`g ≫ 𝟙 X = 𝟙 X' ≫ g`, the base-change map `(𝟙 X')_! g^* ⟶ g^* (𝟙 X)_!` is the composite of the
comparisons `(𝟙 X')_! ≅ 𝟭` and `𝟭 ≅ (𝟙 X)_!`. -/
theorem smallEtaleExtensionByZeroBaseChangeMap_id_left {X X' : Scheme.{u}} (g : X' ⟶ X)
    [(g.smallEtalePushforward A).IsRightAdjoint] (w : g ≫ 𝟙 X = 𝟙 X' ≫ g) :
    (𝟙 X : X ⟶ X).smallEtaleExtensionByZeroBaseChangeMap A g (𝟙 X') g w =
      (Functor.isoWhiskerLeft (g.smallEtalePullback A) (smallEtaleExtensionByZeroId A X') ≪≫
        Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
          Functor.isoWhiskerRight (smallEtaleExtensionByZeroId A X).symm
            (g.smallEtalePullback A)).hom := by
  let adj := (𝟙 X : X ⟶ X).smallEtaleExtensionByZeroAdjunction A
  let adj' := (𝟙 X' : X' ⟶ X').smallEtaleExtensionByZeroAdjunction A
  apply (mateEquiv adj adj').injective
  rw [mateEquiv_smallEtaleExtensionByZeroBaseChangeMap,
    ← smallEtalePullbackSquareIso_symm _ _ _ _ A w.symm, smallEtalePullbackSquareIso_id, eq_comm,
    Adjunction.mateEquiv_eq_iff_unit]
  intro F
  -- The comparisons of extensions by zero are conjugate to those of inverse images.
  have h₁ := unit_conjugateEquiv .id adj' (smallEtaleExtensionByZeroId A X').hom
    ((g.smallEtalePullback A).obj F)
  have h₂ := unit_conjugateEquiv adj .id (smallEtaleExtensionByZeroId A X).inv F
  have h₃ := (smallEtalePullbackId X' A).inv.naturality
    ((g.smallEtalePullback A).map ((smallEtaleExtensionByZeroId A X).inv.app F))
  rw [conjugateEquiv_smallEtaleExtensionByZeroId_hom] at h₁
  rw [conjugateEquiv_smallEtaleExtensionByZeroId_inv] at h₂
  simp only [Adjunction.id, Functor.id_obj, Functor.comp_obj, Functor.id_map, NatTrans.id_app,
    Category.id_comp] at h₁ h₂ h₃
  rw [← h₂] at h₃
  simpa [← reassoc_of% h₁, ← h₂] using h₃

end Identity

section Pasting

attribute [local instance] isRightAdjoint_smallEtalePushforward_comp

/-- **Base change in two steps.** The base-change map for extension by zero along `h ≫ g` is the
base-change map along `h`, followed by `h^*` of the base-change map along `g`, up to the
comparisons for the inverse images along the composites `h' ≫ g'` and `h ≫ g`. -/
theorem smallEtaleExtensionByZeroBaseChangeMap_paste {U X U' X' U'' X'' : Scheme.{u}}
    (j : U ⟶ X) (j' : U' ⟶ X') (j'' : U'' ⟶ X'') [Etale j] [Etale j'] [Etale j'']
    (g : X' ⟶ X) (g' : U' ⟶ U) (h : X'' ⟶ X') (h' : U'' ⟶ U')
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology X)).IsRightAdjoint]
    [(j'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U')
      (smallEtaleTopology X')).IsRightAdjoint]
    [(j''.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U'')
      (smallEtaleTopology X'')).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    [(h.smallEtalePushforward A).IsRightAdjoint] [(h'.smallEtalePushforward A).IsRightAdjoint]
    (w : g' ≫ j = j' ≫ g) (w' : h' ≫ j' = j'' ≫ h) :
    j.smallEtaleExtensionByZeroBaseChangeMap A (h ≫ g) j'' (h' ≫ g')
        (CommSq.horiz_comp ⟨w'⟩ ⟨w⟩).w =
      ((TwoSquare.hComp (j.smallEtaleExtensionByZeroBaseChangeMap A g j' g' w)
        (j'.smallEtaleExtensionByZeroBaseChangeMap A h j'' h' w')).whiskerTop
          (h'.smallEtalePullbackComp g' A).hom).whiskerBottom
            (h.smallEtalePullbackComp g A).inv := by
  apply (mateEquiv (j.smallEtaleExtensionByZeroAdjunction A)
    (j''.smallEtaleExtensionByZeroAdjunction A)).injective
  rw [Adjunction.mateEquiv_whiskerBottom, Adjunction.mateEquiv_whiskerTop,
    mateEquiv_vcomp _ (j'.smallEtaleExtensionByZeroAdjunction A),
    mateEquiv_smallEtaleExtensionByZeroBaseChangeMap,
    mateEquiv_smallEtaleExtensionByZeroBaseChangeMap,
    mateEquiv_smallEtaleExtensionByZeroBaseChangeMap]
  ext F : 2
  simp [smallEtalePullbackSquareIso_hom_app_comp A j j' j'' g g' w h h' w'
    (CommSq.horiz_comp ⟨w'⟩ ⟨w⟩).w]

/-- **Base change for a composite of étale morphisms.** The base-change map for extension by zero
along `j ≫ k` is `k'_!` of the base-change map for `j`, followed by the base-change map for `k`, up
to the comparisons for the extensions by zero along the composites `j' ≫ k'` and `j ≫ k`. -/
theorem smallEtaleExtensionByZeroBaseChangeMap_comp {U V X U' V' X' : Scheme.{u}}
    (j : U ⟶ V) (k : V ⟶ X) (j' : U' ⟶ V') (k' : V' ⟶ X')
    [Etale j] [Etale k] [Etale j'] [Etale k'] (g : X' ⟶ X) (g' : V' ⟶ V) (g'' : U' ⟶ U)
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology V)).IsRightAdjoint]
    [(k.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology V)
      (smallEtaleTopology X)).IsRightAdjoint]
    [(j'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U')
      (smallEtaleTopology V')).IsRightAdjoint]
    [(k'.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology V')
      (smallEtaleTopology X')).IsRightAdjoint]
    [((j ≫ k).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology X)).IsRightAdjoint]
    [((j' ≫ k').smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U')
      (smallEtaleTopology X')).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    [(g''.smallEtalePushforward A).IsRightAdjoint]
    (w : g' ≫ k = k' ≫ g) (w' : g'' ≫ j = j' ≫ g') :
    (j ≫ k).smallEtaleExtensionByZeroBaseChangeMap A g (j' ≫ k') g''
        (CommSq.vert_comp ⟨w'⟩ ⟨w⟩).w =
      ((TwoSquare.vComp (j.smallEtaleExtensionByZeroBaseChangeMap A g' j' g'' w')
        (k.smallEtaleExtensionByZeroBaseChangeMap A g k' g' w)).whiskerLeft
          (j.smallEtaleExtensionByZeroComp A k).inv).whiskerRight
          (j'.smallEtaleExtensionByZeroComp A k').hom := by
  apply (mateEquiv ((j ≫ k).smallEtaleExtensionByZeroAdjunction A)
    ((j' ≫ k').smallEtaleExtensionByZeroAdjunction A)).injective
  rw [mateEquiv_conjugateEquiv_vcomp _
      ((j'.smallEtaleExtensionByZeroAdjunction A).comp (k'.smallEtaleExtensionByZeroAdjunction A)),
    conjugateEquiv_mateEquiv_vcomp _
      ((j.smallEtaleExtensionByZeroAdjunction A).comp (k.smallEtaleExtensionByZeroAdjunction A)),
    mateEquiv_hcomp, conjugateEquiv_smallEtaleExtensionByZeroComp_hom,
    conjugateEquiv_smallEtaleExtensionByZeroComp_inv,
    mateEquiv_smallEtaleExtensionByZeroBaseChangeMap,
    mateEquiv_smallEtaleExtensionByZeroBaseChangeMap,
    mateEquiv_smallEtaleExtensionByZeroBaseChangeMap]
  exact smallEtalePullbackSquareIso_hom_paste A g g' g'' k k' w.symm j j' w'.symm

end Pasting

end AlgebraicGeometry.Scheme.Hom
