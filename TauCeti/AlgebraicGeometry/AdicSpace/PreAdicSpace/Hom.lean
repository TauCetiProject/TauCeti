/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Basic

/-!
# Morphisms of pre-adic spaces

A morphism of pre-adic spaces is a morphism of the underlying presheafed spaces of complete
separated topological rings which, on the stalk at every point, pulls the stalk valuation of
that point back to the stalk valuation of its image. With these morphisms, pre-adic spaces
form Wedhorn's category `𝒱^pre`.

Wedhorn requires only compatibility of the stalk valuations: locality of the induced stalk
maps follows, because the support of each stalk valuation is the maximal ideal of the stalk.
This is `PreAdicSpace.isLocalHom_stalkMap`, and the corresponding compatibility of the
residue-field valuations is `PreAdicSpace.Hom.valuation_eq_comap`.

## Main definitions

* `TauCeti.PreAdicSpace.Hom`: morphisms of pre-adic spaces, making `PreAdicSpace` a category.
* `TauCeti.PreAdicSpace.Hom.stalkMap`: the ring homomorphism induced on stalks.
* `TauCeti.PreAdicSpace.Hom.residueFieldMap`: the homomorphism induced on residue fields.
* `TauCeti.PreAdicSpace.Hom.appTop`: the ring homomorphism induced on global sections.
* `TauCeti.PreAdicSpace.Hom.ofFac`: a morphism of presheafed spaces factoring a morphism of
  pre-adic spaces through one whose stalk maps over its image are isomorphisms is a morphism of
  pre-adic spaces.
* `TauCeti.PreAdicSpace.Hom.ofFacOfSurjective`: dually, a morphism of presheafed spaces out of
  the target of a morphism of pre-adic spaces surjective on points, whose composite with it is a
  morphism of pre-adic spaces, is a morphism of pre-adic spaces.
* `TauCeti.PreAdicSpace.forgetToPresheafedSpace`, `TauCeti.PreAdicSpace.forgetToTop`: the
  forgetful functors to presheafed spaces and to topological spaces. The first is faithful and
  reflects isomorphisms: the inverse of an isomorphism of presheafed spaces is automatically
  compatible with the stalk valuations, as the case of `Hom.ofFac` in which it factors the
  identity through the isomorphism.

The design follows `AlgebraicGeometry.LocallyRingedSpace`, with the valuation compatibility in
place of the locality condition.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §8.1.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti

universe u

namespace PreAdicSpace

-- The category structure and the forgetful functors are exposed, as for Mathlib's locally
-- ringed spaces: a morphism `X ⟶ Y` of pre-adic spaces must unfold to a `PreAdicSpace.Hom X Y`,
-- and identities and composites are used through their definitional components. The stalk and
-- residue-field maps below are used through their `_def` lemmas, so their bodies stay hidden.
@[expose] public section Category

variable {X Y Z : PreAdicSpace.{u}}

/-- The morphism of presheafed spaces of rings obtained from a morphism of presheafed spaces of
complete separated topological rings by forgetting the topology on sections. The target is any
presheafed space; when it is the presheafed space of a pre-adic space `Y`, the codomain is
`Y.toRingPresheafedSpace`. -/
noncomputable abbrev toRingPresheafedSpaceHom
    {W : PresheafedSpace CompleteSeparatedTopCommRingCat.{u}} (f : X.toPresheafedSpace ⟶ W) :
    X.toRingPresheafedSpace ⟶
      (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).mapPresheaf.obj
        W :=
  (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).mapPresheaf.map f

/-- A morphism of pre-adic spaces is a morphism of presheafed spaces of complete separated
topological rings whose induced map on the stalk at every point `x` pulls the stalk valuation
at `x` back to the stalk valuation at the image of `x`. -/
structure Hom (X Y : PreAdicSpace.{u}) : Type u
    extends X.toPresheafedSpace.Hom Y.toPresheafedSpace where
  /-- The stalk valuation at the image of `x` is the pullback of the stalk valuation at `x`
  along the induced map on stalks. The point ranges over the presheafed space of rings so that
  both sides have the same type without unfolding `Functor.mapPresheaf`; the form with a point
  of `X` is `PreAdicSpace.Hom.stalkValuation_eq_comap`. -/
  stalkValuation_eq : ∀ x : X.toRingPresheafedSpace,
    Y.stalkValuation ((toRingPresheafedSpaceHom toHom).base x) =
      ValuationSpectrum.comap ((toRingPresheafedSpaceHom toHom).stalkMap x).hom
        (X.stalkValuation x)

/-- Morphisms of pre-adic spaces are determined by their underlying morphisms of presheafed
spaces. -/
@[ext]
theorem Hom.ext {f g : X.Hom Y} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; congr

/-- The identity morphism of a pre-adic space. -/
def id (X : PreAdicSpace.{u}) : Hom X X where
  toHom := 𝟙 X.toPresheafedSpace
  stalkValuation_eq x := by
    rw [toRingPresheafedSpaceHom, CategoryTheory.Functor.map_id, PresheafedSpace.stalkMap.id]
    -- The base point `(𝟙 _).base x` is definitionally `x`, and `(𝟙 _).hom` is `RingHom.id`.
    exact (congrFun ValuationSpectrum.comap_id (X.stalkValuation x)).symm

instance (X : PreAdicSpace.{u}) : Inhabited (Hom X X) := ⟨id X⟩

/-- Composition of morphisms of pre-adic spaces. -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  toHom := (f.toHom ≫ g.toHom : X.toPresheafedSpace ⟶ Z.toPresheafedSpace)
  stalkValuation_eq x := by
    rw [toRingPresheafedSpaceHom, CategoryTheory.Functor.map_comp, PresheafedSpace.stalkMap.comp]
    -- The base point `(f' ≫ g').base x` is definitionally `g'.base (f'.base x)`.
    exact (g.stalkValuation_eq _).trans
      ((congrArg (ValuationSpectrum.comap _) (f.stalkValuation_eq x)).trans
        (ValuationSpectrum.comap_hom_comap_hom _ _ _))

/-- The category `𝒱^pre` of pre-adic spaces. -/
instance : Category PreAdicSpace.{u} where
  Hom := Hom
  id := id
  comp f g := comp f g
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

-- Register extensionality for categorical morphisms `X ⟶ Y`; `Hom.ext` alone does not let
-- `ext` recognize that these morphisms are `PreAdicSpace.Hom` structures.
@[ext]
theorem Hom.ext' {f g : X ⟶ Y} (h : f.toHom = g.toHom) : f = g := Hom.ext h

@[simp]
theorem id_toHom (X : PreAdicSpace.{u}) : Hom.toHom (𝟙 X) = 𝟙 X.toPresheafedSpace := rfl

@[simp]
theorem comp_toHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = (f.toHom ≫ g.toHom : X.toPresheafedSpace ⟶ Z.toPresheafedSpace) := rfl

theorem comp_base (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).base = f.base ≫ g.base := rfl

/-- The point map of a composite sends `x` to `g.base (f.base x)`. -/
@[simp]
theorem comp_base_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g).base x = g.base (f.base x) :=
  rfl

/-- The point map of the identity fixes every point. -/
@[simp]
theorem id_base_apply (X : PreAdicSpace.{u}) (x : X) : (𝟙 X : X ⟶ X).base x = x := rfl

theorem comp_c_app (f : X ⟶ Y) (g : Y ⟶ Z) (U : (Opens Z)ᵒᵖ) :
    (f ≫ g).c.app U = g.c.app U ≫ f.c.app (Opposite.op ((Opens.map g.base).obj U.unop)) := rfl

/-- The forgetful functor to presheafed spaces of complete separated topological rings. -/
@[simps]
def forgetToPresheafedSpace :
    PreAdicSpace.{u} ⥤ PresheafedSpace CompleteSeparatedTopCommRingCat.{u} where
  obj X := X.toPresheafedSpace
  map f := f.toHom

instance : forgetToPresheafedSpace.Faithful where
  map_injective h := Hom.ext' h

/-- The forgetful functor to topological spaces. -/
@[simps!]
def forgetToTop : PreAdicSpace.{u} ⥤ TopCat.{u} :=
  forgetToPresheafedSpace ⋙ PresheafedSpace.forget _

end Category

variable {X Y Z : PreAdicSpace.{u}}

section Stalks

/-- The ring homomorphism induced on stalks by a morphism of pre-adic spaces. -/
noncomputable def Hom.stalkMap (f : X ⟶ Y) (x : X) :
    Y.toRingPresheafedSpace.presheaf.stalk (f.base x) ⟶
      X.toRingPresheafedSpace.presheaf.stalk x :=
  (toRingPresheafedSpaceHom f.toHom).stalkMap x

/-- The stalk map is the stalk map of the underlying morphism of presheafed spaces of rings. -/
theorem Hom.stalkMap_def (f : X ⟶ Y) (x : X) :
    f.stalkMap x = (toRingPresheafedSpaceHom f.toHom).stalkMap x := by
  rfl

/-- The stalk map at `x` sends the germ at `f(x)` of a section over `U` to the germ at `x` of its
pullback over `f⁻¹(U)`. -/
theorem Hom.stalkMap_germ_apply (f : X ⟶ Y) (U : Opens Y) (x : X) (hx : f.base x ∈ U)
    (s : Y.toRingPresheafedSpace.presheaf.obj (Opposite.op U)) :
    f.stalkMap x (Y.toRingPresheafedSpace.presheaf.germ U (f.base x) hx s) =
      X.toRingPresheafedSpace.presheaf.germ ((Opens.map f.base).obj U) x hx
        ((toRingPresheafedSpaceHom f.toHom).c.app (Opposite.op U) s) :=
  (ConcreteCategory.congr_hom (f.stalkMap_def x) _).trans
    (PresheafedSpace.stalkMap_germ_apply (toRingPresheafedSpaceHom f.toHom) U x hx s)

/-- The stalk maps commute with the specialization maps: for `x ⤳ x'`, specializing from
`f(x')` to `f(x)` and then applying the stalk map at `x` agrees with applying the stalk map at
`x'` and then specializing from `x'` to `x`. -/
theorem Hom.stalkSpecializes_stalkMap_apply (f : X ⟶ Y) {x x' : X} (h : x ⤳ x')
    (a : Y.toRingPresheafedSpace.presheaf.stalk (f.base x')) :
    f.stalkMap x
        (Y.toRingPresheafedSpace.presheaf.stalkSpecializes (f.base.hom.map_specializes h) a) =
      X.toRingPresheafedSpace.presheaf.stalkSpecializes h (f.stalkMap x' a) :=
  (ConcreteCategory.congr_hom (f.stalkMap_def x) _).trans
    ((PresheafedSpace.stalkMap.stalkSpecializes_stalkMap_apply
      (toRingPresheafedSpaceHom f.toHom) h a).trans
      (congrArg _ (ConcreteCategory.congr_hom (f.stalkMap_def x') a).symm))

/-- The stalk valuation at the image of `x` is the pullback of the stalk valuation at `x`. -/
theorem Hom.stalkValuation_eq_comap (f : X ⟶ Y) (x : X) :
    Y.stalkValuation (f.base x) =
      ValuationSpectrum.comap (f.stalkMap x).hom (X.stalkValuation x) :=
  f.stalkValuation_eq x

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The stalk maps of the identity are identities. -/
@[simp]
theorem stalkMap_id (X : PreAdicSpace.{u}) (x : X) :
    (𝟙 X : X ⟶ X).stalkMap x = 𝟙 (X.toRingPresheafedSpace.presheaf.stalk x) := by
  rw [Hom.stalkMap_def, PresheafedSpace.stalkMap.congr_hom
    (toRingPresheafedSpaceHom (𝟙 X : X ⟶ X).toHom) (𝟙 _) (CategoryTheory.Functor.map_id _ _) x,
    PresheafedSpace.stalkMap.id X.toRingPresheafedSpace x]
  -- The `eqToHom` relates two stalks at base points which are definitionally `x`.
  exact (Category.comp_id _).trans (eqToHom_refl _ _)

/-- The stalk maps of a composite are the composites of the stalk maps. -/
theorem stalkMap_comp (x : X) :
    (f ≫ g : X ⟶ Z).stalkMap x = g.stalkMap (f.base x) ≫ f.stalkMap x := by
  rw [Hom.stalkMap_def, Hom.stalkMap_def, Hom.stalkMap_def,
    PresheafedSpace.stalkMap.congr_hom (toRingPresheafedSpaceHom (f ≫ g).toHom)
      (toRingPresheafedSpaceHom f.toHom ≫ toRingPresheafedSpaceHom g.toHom)
      (CategoryTheory.Functor.map_comp _ _ _) x,
    PresheafedSpace.stalkMap.comp (toRingPresheafedSpaceHom f.toHom)
      (toRingPresheafedSpaceHom g.toHom) x]
  -- The `eqToHom` relates two stalks at base points which are definitionally `g.base (f.base x)`.
  exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)

/-- The stalk maps of a morphism of pre-adic spaces are local homomorphisms. This is forced by
compatibility with the stalk valuations, whose supports are the maximal ideals of the stalks. -/
instance isLocalHom_stalkMap (x : X) : IsLocalHom (f.stalkMap x).hom where
  map_nonunit a ha := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← supp_stalkValuation] at ha ⊢
    rwa [f.stalkValuation_eq_comap x, ValuationSpectrum.supp_comap, Ideal.mem_comap]

/-- The homomorphism induced on residue fields by a morphism of pre-adic spaces. -/
noncomputable def Hom.residueFieldMap (x : X) :
    IsLocalRing.ResidueField (Y.toRingPresheafedSpace.presheaf.stalk (f.base x)) →+*
      IsLocalRing.ResidueField (X.toRingPresheafedSpace.presheaf.stalk x) :=
  IsLocalRing.ResidueField.map (f.stalkMap x).hom

/-- The residue-field map is induced by the local stalk map. -/
theorem Hom.residueFieldMap_def (x : X) :
    f.residueFieldMap x = IsLocalRing.ResidueField.map (f.stalkMap x).hom := by
  rfl

/-- The residue square: the residue-field map composed with the residue map at the image of `x`
is the residue map at `x` composed with the stalk map. -/
theorem Hom.residueFieldMap_comp_residue (x : X) :
    (f.residueFieldMap x).comp (IsLocalRing.residue _) =
      (IsLocalRing.residue _).comp (f.stalkMap x).hom :=
  IsLocalRing.ResidueField.map_comp_residue _

/-- The residue-field map sends the residue class of a stalk element to the residue class of
its image under the stalk map. -/
-- Not `@[simp]`: `Functor.mapPresheaf_obj_presheaf` unfolds the stalk in the type of the
-- residue map, so the left-hand side is not in simp normal form; use `rw`.
theorem Hom.residueFieldMap_residue (x : X)
    (a : Y.toRingPresheafedSpace.presheaf.stalk (f.base x)) :
    f.residueFieldMap x (IsLocalRing.residue _ a) = IsLocalRing.residue _ (f.stalkMap x a) :=
  IsLocalRing.ResidueField.map_residue _ a

/-- The residue-field maps of the identity are identities. -/
@[simp]
theorem residueFieldMap_id (X : PreAdicSpace.{u}) (x : X) :
    (𝟙 X : X ⟶ X).residueFieldMap x = RingHom.id _ := by
  simp only [Hom.residueFieldMap_def, stalkMap_id]
  exact IsLocalRing.ResidueField.map_id

/-- The residue-field maps of a composite are the composites of the residue-field maps. -/
@[simp]
theorem residueFieldMap_comp (x : X) :
    (f ≫ g : X ⟶ Z).residueFieldMap x =
      (f.residueFieldMap x).comp (g.residueFieldMap (f.base x)) := by
  simp only [Hom.residueFieldMap_def, stalkMap_comp]
  exact IsLocalRing.ResidueField.map_comp (g.stalkMap (f.base x)).hom (f.stalkMap x).hom

/-- The residue-field valuation at the image of `x` is the pullback of the residue-field
valuation at `x` along the induced map on residue fields. -/
theorem Hom.valuation_eq_comap (x : X) :
    Y.valuation (f.base x) = ValuationSpectrum.comap (f.residueFieldMap x) (X.valuation x) := by
  refine (Y.valuation_eq_of_comap_residue_eq (f.base x) ?_).symm
  rw [← Function.comp_apply (f := ValuationSpectrum.comap _), ← ValuationSpectrum.comap_comp,
    Hom.residueFieldMap_comp_residue, ValuationSpectrum.comap_comp, Function.comp_apply,
    ← X.stalkValuation_def x, f.stalkValuation_eq_comap x]

/-- The residue-field map of a morphism of pre-adic spaces pulls back the valuation at `x` to a
valuation equivalent to the valuation at `f(x)`. -/
theorem Hom.isEquiv_comap_residueFieldMap (x : X) :
    ((X.valuation x).valuation.comap (f.residueFieldMap x)).IsEquiv
      (Y.valuation (f.base x)).valuation := by
  intro a b
  rw [Valuation.comap_apply, Valuation.comap_apply,
    ValuationSpectrum.valuation_map_le_iff (f.valuation_eq_comap x).symm]

/-- The contraction of the valuation subring `k(x)⁺` of the valuation at `x` along the
residue-field map at `x` is the valuation subring `k(f(x))⁺` of the valuation at the image of
`x`. -/
@[simp]
theorem Hom.valuationSubring_comap_residueFieldMap (x : X) :
    (X.valuation x).valuation.valuationSubring.comap (f.residueFieldMap x) =
      (Y.valuation (f.base x)).valuation.valuationSubring := by
  rw [f.valuation_eq_comap x, ValuationSpectrum.valuationSubring_valuation_comap]

/-- The stalk maps of a morphism of pre-adic spaces whose underlying morphism of presheafed
spaces is an isomorphism are isomorphisms. -/
instance isIso_stalkMap [IsIso (X := X.toPresheafedSpace) (Y := Y.toPresheafedSpace) f.toHom]
    (x : X) : IsIso (f.stalkMap x) :=
  -- instance search does not unfold the abbreviation `toRingPresheafedSpaceHom` to a functor
  -- application, so the underlying instance is supplied by hand
  have : IsIso (toRingPresheafedSpaceHom f.toHom) := Functor.map_isIso _ _
  Hom.stalkMap_def f x ▸ PresheafedSpace.stalkMap.isIso (toRingPresheafedSpaceHom f.toHom) x

end Stalks

section AppTop

variable {V W : PreAdicSpace.{u}}

/-- The map `𝒪_X(X) → 𝒪_W(W)` on global sections of a morphism `h : W ⟶ X` of pre-adic
spaces. -/
noncomputable def Hom.appTop (h : W ⟶ X) :
    (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj →+*
      (W.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj :=
  (TopCommRingCat.isCompleteSeparated.ι.map
    (PresheafedSpace.Γ.map (forgetToPresheafedSpace.map h).op)).val

/-- The global-sections map is the component of `h` on the whole space. -/
theorem Hom.appTop_def (h : W ⟶ X) :
    h.appTop = (TopCommRingCat.isCompleteSeparated.ι.map
      (PresheafedSpace.Γ.map (forgetToPresheafedSpace.map h).op)).val :=
  (rfl)

/-- The global-sections map of a morphism is continuous. -/
theorem Hom.continuous_appTop (h : W ⟶ X) : Continuous h.appTop :=
  (TopCommRingCat.isCompleteSeparated.ι.map
    (PresheafedSpace.Γ.map (forgetToPresheafedSpace.map h).op)).property

/-- The global-sections map of the identity is the identity. -/
@[simp]
theorem Hom.appTop_id (X : PreAdicSpace.{u}) : Hom.appTop (𝟙 X) = RingHom.id _ :=
  congrArg Subtype.val ((forgetToPresheafedSpace.op ⋙ PresheafedSpace.Γ ⋙
    TopCommRingCat.isCompleteSeparated.ι).map_id (Opposite.op X))

/-- Global-sections maps are contravariant in the morphism. -/
@[simp]
theorem Hom.appTop_comp (h : V ⟶ W) (g : W ⟶ X) : (h ≫ g).appTop = h.appTop.comp g.appTop :=
  congrArg Subtype.val ((forgetToPresheafedSpace.op ⋙ PresheafedSpace.Γ ⋙
    TopCommRingCat.isCompleteSeparated.ι).map_comp g.op h.op)

end AppTop

section OfFac

variable {X Y Z : PreAdicSpace.{u}}

/-- A morphism of presheafed spaces `g` with `g ≫ j = i`, for morphisms `i : X ⟶ Z` and
`j : Y ⟶ Z` of pre-adic spaces such that the stalk maps of `j` at the points of the image of `g`
are isomorphisms, is a morphism of pre-adic spaces: pulling back along those invertible stalk maps
recovers the compatibility of `g` with the stalk valuations from that of `i` and `j`. -/
def Hom.ofFac (i : X ⟶ Z) (j : Y ⟶ Z) (g : X.toPresheafedSpace ⟶ Y.toPresheafedSpace)
    [hj : ∀ x : X, IsIso (j.stalkMap (g.base x))] (h : g ≫ j.toHom = i.toHom) : X ⟶ Y where
  toHom := g
  stalkValuation_eq x := by
    obtain ⟨i, hi⟩ := i
    have h' : g ≫ j.toHom = i := h
    subst h'
    have hi' := hi x
    rw [toRingPresheafedSpaceHom, CategoryTheory.Functor.map_comp,
      PresheafedSpace.stalkMap.comp] at hi'
    have hj' := j.stalkValuation_eq ((toRingPresheafedSpaceHom g).base x)
    -- the stalk map of `j` at `g x` is an isomorphism, so pulling back along it is injective; the
    -- point `g x` is a point of the presheafed space of rings, so the instance is instantiated by
    -- hand
    have hiso : IsIso ((toRingPresheafedSpaceHom j.toHom).stalkMap
        ((toRingPresheafedSpaceHom g).base x)) :=
      Hom.stalkMap_def j (g.base x) ▸ hj x
    refine ValuationSpectrum.comap_injective (ConcreteCategory.bijective_of_isIso
      ((toRingPresheafedSpaceHom j.toHom).stalkMap ((toRingPresheafedSpaceHom g).base x))).2 ?_
    -- `hi'` is stated at the point `(g' ≫ j').base x`, which is `j'.base (g'.base x)` by the
    -- `rfl`-lemma `PresheafedSpace.comp_base`. It cannot be rewritten with that lemma: the point
    -- occurs in the types of both sides of `hi'` (the stalk valuations and the stalk map live on
    -- the stalk at that point), so the motive is not type correct. The two forms are identified
    -- definitionally here instead.
    exact hj'.symm.trans (hi'.trans (ValuationSpectrum.comap_hom_comap_hom _ _ _).symm)

@[simp]
theorem Hom.ofFac_toHom (i : X ⟶ Z) (j : Y ⟶ Z) (g : X.toPresheafedSpace ⟶ Y.toPresheafedSpace)
    [∀ x : X, IsIso (j.stalkMap (g.base x))] (h : g ≫ j.toHom = i.toHom) :
    (Hom.ofFac i j g h).toHom = g := by
  rfl

/-- A morphism of presheafed spaces `g` with `j ≫ g = i`, for morphisms `i : X ⟶ Z` and
`j : X ⟶ Y` of pre-adic spaces with `j` surjective on points, is a morphism of pre-adic spaces:
at `j x`, the stalk valuation of `Z` pulls back along the stalk maps of `g` and then of `j` to
the stalk valuation of `X` at `x`, and the stalk valuation of `Y` at `j x` is the pullback along
the stalk map of `j` alone. This is how morphisms out of a quotient such as
`PreAdicSpace.descend` are built. -/
def Hom.ofFacOfSurjective (i : X ⟶ Z) (j : X ⟶ Y)
    (g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) (hj : Function.Surjective j.base)
    (h : j.toHom ≫ g = i.toHom) : Y ⟶ Z where
  toHom := g
  stalkValuation_eq y := by
    obtain ⟨x, rfl⟩ := hj y
    obtain ⟨i, hi⟩ := i
    have h' : j.toHom ≫ g = i := h
    subst h'
    -- the stalk map of `j ≫ g` at `x` is the stalk map of `g` at `j x` followed by that of `j`
    have hcomp : (toRingPresheafedSpaceHom (j.toHom ≫ g)).stalkMap x =
        (toRingPresheafedSpaceHom g).stalkMap (j.base x) ≫
          (toRingPresheafedSpaceHom j.toHom).stalkMap x := by
      rw [PresheafedSpace.stalkMap.congr_hom (toRingPresheafedSpaceHom (j.toHom ≫ g))
        (toRingPresheafedSpaceHom j.toHom ≫ toRingPresheafedSpaceHom g)
        (CategoryTheory.Functor.map_comp _ _ _) x,
        PresheafedSpace.stalkMap.comp (toRingPresheafedSpaceHom j.toHom)
          (toRingPresheafedSpaceHom g) x]
      -- the `eqToHom` relates two stalks at base points which are definitionally `g (j x)`
      exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)
    -- as in `Hom.ofFac`, the base point of `hi x` is definitionally `g.base (j.base x)` but cannot
    -- be rewritten to it, since it occurs in the types of both sides
    exact (hi x).trans ((congrArg (fun f ↦ ValuationSpectrum.comap f.hom (X.stalkValuation x))
      hcomp).trans ((ValuationSpectrum.comap_hom_comap_hom _ _ _).symm.trans
        (congrArg (ValuationSpectrum.comap _) (j.stalkValuation_eq x).symm)))

@[simp]
theorem Hom.ofFacOfSurjective_toHom (i : X ⟶ Z) (j : X ⟶ Y)
    (g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) (hj : Function.Surjective j.base)
    (h : j.toHom ≫ g = i.toHom) : (Hom.ofFacOfSurjective i j g hj h).toHom = g := by
  rfl

end OfFac

section ReflectsIsomorphisms

/-- The underlying morphism of presheafed spaces of an isomorphism of pre-adic spaces is an
isomorphism. Instance search does not see `forgetToPresheafedSpace.map f` as `f.toHom`, so
Mathlib's `Functor.map_isIso` does not supply this. -/
instance isIso_toHom (f : X ⟶ Y) [IsIso f] :
    IsIso (X := X.toPresheafedSpace) (Y := Y.toPresheafedSpace) f.toHom :=
  (forgetToPresheafedSpace.mapIso (asIso f)).isIso_hom

/-- The forgetful functor to presheafed spaces reflects isomorphisms: the inverse of the
underlying isomorphism of presheafed spaces factors the identity through `f`, whose stalk maps
are isomorphisms, so it is a morphism of pre-adic spaces by `Hom.ofFac`. -/
instance : forgetToPresheafedSpace.{u}.ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    obtain ⟨g, hg₁, hg₂⟩ := hf.out
    -- Instance search does not see the objects `forgetToPresheafedSpace.obj X` in the type of
    -- `hf` as the objects `X.toPresheafedSpace` of the morphisms below, so the instance is
    -- restated.
    have : IsIso (X := X.toPresheafedSpace) (Y := Y.toPresheafedSpace) f.toHom := hf
    exact ⟨⟨Hom.ofFac (𝟙 Y) f g hg₂, Hom.ext' hg₁, Hom.ext' hg₂⟩⟩

/-- A morphism of pre-adic spaces whose underlying morphism of presheafed spaces is an
isomorphism is an isomorphism: the converse of `isIso_toHom`, by reflection of isomorphisms
along the forgetful functor. -/
theorem isIso_of_isIso_toHom (f : X ⟶ Y)
    [hf : IsIso (X := X.toPresheafedSpace) (Y := Y.toPresheafedSpace) f.toHom] : IsIso f :=
  -- Instance search does not see `forgetToPresheafedSpace.map f` as `f.toHom`, so the instance
  -- is restated.
  have : IsIso (forgetToPresheafedSpace.map f) := hf
  isIso_of_reflects_iso f forgetToPresheafedSpace

/-- The underlying map of an isomorphism of pre-adic spaces is a homeomorphism. -/
theorem isHomeomorph_base_of_isIso (f : X ⟶ Y) [IsIso f] : IsHomeomorph f.base :=
  (TopCat.homeoOfIso (forgetToTop.mapIso (asIso f))).isHomeomorph

end ReflectsIsomorphisms

end PreAdicSpace

end TauCeti

end
