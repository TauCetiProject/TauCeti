/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.Algebra.Ring.Hom
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.RightEquiv
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Models of linearized Frobenius modules

A model along an equivariant ring map `f : R →+* S` consists of finite projective
linearized modules `N` over `R` and `M` over `S`, together with a horizontal isomorphism
`f* N ≅ M`. All compatible pairs of horizontal maps are retained. These form the native
categorical pullback of scalar extension and the identity functor.

For a fixed `M`, models instead form the pullback on cores along the functor selecting
`M`. Thus their maps are isomorphisms of the source model inducing the identity on `M`.
No injectivity of the map into the scalar extension, or uniqueness of a model, is assumed.
This distinction matters for localization and for nonreduced coefficient rings.

The constructions below transport models along isomorphisms of the fixed target and
extend their comparison maps along a further equivariant ring map. Endomorphisms suffice;
invertibility of the shifts is not needed.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]
  {σ : R →+* R} {τ : S →+* S}

/-- Finite projective models along an equivariant ring map, with all compatible pairs
of horizontal maps. The projections and comparison are `fst`, `snd` and `iso` of
`CategoricalPullback`. -/
abbrev ScalarModel (f : R →+* S) (h : f.comp σ = τ.comp f) :=
  CategoricalPullback (extendScalarsFiniteProjective f h)
    (𝟭 (isFiniteProjective τ).FullSubcategory)

/-- Models of a fixed finite projective linearized module. A morphism is an isomorphism
of source modules whose scalar extension respects the specified identification with `M`. -/
abbrev FixedScalarModel (f : R →+* S) (h : f.comp σ = τ.comp f)
    (M : (isFiniteProjective τ).FullSubcategory) :=
  CategoricalPullback (extendScalarsFiniteProjective f h).core
    ((Functor.const (Discrete PUnit.{1})).obj (Core.mk M))

namespace ScalarModel

variable {f : R →+* S} {h : f.comp σ = τ.comp f}

/-- A finite projective module is a model of its own scalar extension. -/
abbrev ofSource (N : (isFiniteProjective σ).FullSubcategory) : ScalarModel f h :=
  ⟨N, (extendScalarsFiniteProjective f h).obj N, Iso.refl _⟩

/-- The canonical models vary functorially with the source module. -/
-- Exposed so that the endpoints of the comparison and morphism projections can compute.
@[expose, simps]
def ofSourceFunctor : (isFiniteProjective σ).FullSubcategory ⥤ ScalarModel f h where
  obj := ofSource
  map u := ⟨u, (extendScalarsFiniteProjective f h).map u, by simp [ofSource]⟩

variable {T : Type u} [CommRing T] {υ : T →+* T}
  (g : S →+* T) (k : g.comp τ = υ.comp g)

/-- Extend the target of a model along `g`, using the composition comparison for
scalar extension to view it as a model along `g ∘ f`. -/
-- The comparison's type depends on the computed source and target of the image object.
@[expose, simps]
def extendTarget : ScalarModel f h ⥤ ScalarModel (g.comp f) (RingHom.comp_intertwines h k) where
  obj X :=
    { fst := X.fst
      snd := (extendScalarsFiniteProjective g k).obj X.snd
      iso := (isFiniteProjective υ).isoMk
        (Y := (extendScalarsFiniteProjective g k).obj
          ((extendScalarsFiniteProjective f h).obj X.fst))
        ((extendScalarsComp f h g k (RingHom.comp_intertwines h k)).app X.fst.obj) ≪≫
          (extendScalarsFiniteProjective g k).mapIso X.iso }
  map {X Y} u :=
    { fst := u.fst
      snd := (extendScalarsFiniteProjective g k).map u.snd
      w := by
        apply ObjectProperty.hom_ext
        have hc :=
          (extendScalarsComp f h g k (RingHom.comp_intertwines h k)).hom.naturality u.fst.hom
        have hw := congrArg
          (fun v ↦ ((extendScalarsFiniteProjective g k).map v).hom) u.w
        simp only [Functor.map_comp, Functor.id_map,
          ObjectProperty.FullSubcategory.comp_hom] at hw
        simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.id_map,
          ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
          Functor.mapIso_hom]
        -- Scalar extension on the full subcategory is the lift of scalar extension.
        -- Reduce this lift so naturality has the same underlying morphism types.
        dsimp only [extendScalarsFiniteProjective, ObjectProperty.lift,
          Functor.comp_map, ObjectProperty.ι_map] at hw ⊢
        simp only [ObjectProperty.homMk_hom, Iso.app_hom] at hw ⊢
        rw [← Category.assoc, hc, Functor.comp_map, Category.assoc, hw, ← Category.assoc] }

end ScalarModel

namespace FixedScalarModel

variable {f : R →+* S} {h : f.comp σ = τ.comp f}
  {M M' : (isFiniteProjective τ).FullSubcategory}

/-- Build a fixed-target model from a source and its horizontal comparison. -/
abbrev mk (N : (isFiniteProjective σ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f h).obj N ≅ M) : FixedScalarModel f h M :=
  ⟨Core.mk N, ⟨PUnit.unit⟩, Core.isoMk e⟩

/-- The comparison isomorphism of a model, in the finite projective category. -/
def comparison (X : FixedScalarModel f h M) :
    (extendScalarsFiniteProjective f h).obj X.fst.of ≅ M :=
  (Core.inclusion _).mapIso X.iso

@[simp]
theorem comparison_mk (N : (isFiniteProjective σ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f h).obj N ≅ M) :
    (mk N e : FixedScalarModel f h M).comparison = e := by
  ext
  rfl

/-- A fixed-model morphism induces the identity on the target under the comparisons. -/
@[reassoc (attr := simp)]
theorem map_comp_comparison {X Y : FixedScalarModel f h M} (u : X ⟶ Y) :
    (extendScalarsFiniteProjective f h).map u.fst.iso.hom ≫ Y.comparison.hom =
      X.comparison.hom := by
  have hw := congrArg (fun v ↦ (Core.inclusion _).map v) u.w
  simpa only [Functor.const_obj_map, Core.inclusion_map, coreCategory_comp_iso,
    Iso.trans_hom, coreCategory_id_iso, Iso.refl_hom, Category.comp_id,
    Functor.core_map_iso_hom, comparison, Functor.mapIso_hom] using
      hw.trans (Category.comp_id _)

/-- Construct a fixed-model map from an isomorphism that respects the comparisons. -/
def homMk {X Y : FixedScalarModel f h M} (e : X.fst.of ≅ Y.fst.of)
    (he : (extendScalarsFiniteProjective f h).map e.hom ≫ Y.comparison.hom =
      X.comparison.hom) : X ⟶ Y where
  fst := ⟨e⟩
  snd := eqToHom (Subsingleton.elim _ _)
  w := by
    apply Core.hom_ext
    simp only [Functor.const_obj_map, coreCategory_comp_iso, Iso.trans_hom,
      coreCategory_id_iso, Iso.refl_hom, Functor.core_map_iso_hom]
    exact he.trans (Category.comp_id _).symm

@[simp]
theorem homMk_fst_iso {X Y : FixedScalarModel f h M} (e : X.fst.of ≅ Y.fst.of)
    (he : (extendScalarsFiniteProjective f h).map e.hom ≫ Y.comparison.hom =
      X.comparison.hom) : (homMk e he).fst.iso = e := (rfl)

/-- Fixed-model morphisms are exactly the horizontal source isomorphisms inducing the
identity on the specified target. -/
def homEquiv (X Y : FixedScalarModel f h M) :
    (X ⟶ Y) ≃ {e : X.fst.of ≅ Y.fst.of //
      (extendScalarsFiniteProjective f h).map e.hom ≫ Y.comparison.hom =
        X.comparison.hom} where
  toFun u := ⟨u.fst.iso, map_comp_comparison u⟩
  invFun e := homMk e.val e.property
  left_inv _ := CategoricalPullback.hom_ext (CoreHom.ext rfl) (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext rfl

@[simp]
theorem homEquiv_apply_val {X Y : FixedScalarModel f h M} (u : X ⟶ Y) :
    (homEquiv X Y u).val = u.fst.iso := (rfl)

@[simp]
theorem homEquiv_symm_apply {X Y : FixedScalarModel f h M}
    (e : {e : X.fst.of ≅ Y.fst.of //
      (extendScalarsFiniteProjective f h).map e.hom ≫ Y.comparison.hom =
        X.comparison.hom}) : (homEquiv X Y).symm e = homMk e.val e.property := (rfl)

/-- Forget the fixed target, retaining both modules and their comparison. -/
-- The comparison's type depends on the computed source and target of the image object.
@[expose, simps]
def forget : FixedScalarModel f h M ⥤ ScalarModel f h where
  obj X := ⟨X.fst.of, M, X.comparison⟩
  map u := ⟨u.fst.iso.hom, 𝟙 M, by simp⟩
  map_id X := by ext <;> simp
  map_comp u v := by ext <;> simp

/-- Forgetting that the target is fixed loses no morphisms. -/
instance : (forget (f := f) (h := h) (M := M)).Faithful where
  map_injective {X Y} u v huv := by
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      exact congrArg CategoricalPullback.Hom.fst huv
    · exact Subsingleton.elim _ _

/-- Transport a model along a horizontal isomorphism of its fixed target.
The object and morphism formulas are those of `CategoricalPullback.mapRight`. -/
abbrev transport (e : M ≅ M') : FixedScalarModel f h M ⥤ FixedScalarModel f h M' :=
  CategoricalPullback.mapRight (extendScalarsFiniteProjective f h).core (𝟭 _)
    ((Functor.const (Discrete PUnit.{1})).mapIso (Core.isoMk e) ≪≫
      (Functor.leftUnitor _).symm)

/-- Transport along a horizontal isomorphism is an equivalence of model groupoids. -/
instance (e : M ≅ M') : (transport (f := f) (h := h) e).IsEquivalence :=
  inferInstance

end FixedScalarModel

end TauCeti.FrobeniusModuleCat
