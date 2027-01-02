/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Birational.FunctionField.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Smooth.Field

/-!
# Generically smooth rational maps

A rational map `f : X ⤏ Y` is *generically smooth* if it is represented by a partial map whose
underlying morphism is smooth, that is, if it restricts to a smooth morphism on a dense open
subscheme of `X`. For a dominant rational map between integral schemes of finite type over a field
this says that the extension of function fields `K(X) / K(Y)` is separable, in the sense of a
possibly transcendental extension: `K(X)` is formally smooth over `K(Y)`. These are the
*separable* rational maps of birational geometry. In characteristic zero every dominant rational
map is generically smooth, while in characteristic `p` the Frobenius is dominant and nowhere smooth.

Generic smoothness is what makes the pullback of differential forms along a rational map
injective, and it enters the definition of separably uniruled varieties.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.IsGenericallySmooth`: a rational map represented by a
  partial map with smooth underlying morphism.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.exists_partialMap_over_smooth`: a generically smooth
  rational map over a base has a smooth representative over that base.
* Composites of a dominant generically smooth rational map with a generically smooth rational map,
  and the rational maps of partial isomorphisms, are generically smooth, by instances.
* `AlgebraicGeometry.Scheme.RationalMap.isGenericallySmooth_iff_formallySmooth_functionFieldMap`: a
  dominant rational map of integral schemes, into a locally Noetherian scheme and represented by
  morphisms locally of finite type, is generically smooth exactly when the extension of function
  fields is formally smooth.
* `AlgebraicGeometry.Scheme.RationalMap.isGenericallySmooth_of_charZero`: over a field of
  characteristic zero every dominant rational map of integral schemes locally of finite type is
  generically smooth.

## References

* J. Kollár, *Rational Curves on Algebraic Varieties*, Springer, 1996, Section IV.1.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section III.10.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

/-- A rational map `f : X ⤏ Y` is **generically smooth** if some partial map representing it has a
smooth underlying morphism. For a dominant rational map of integral schemes of finite type over a
field, this is separability of the extension of function fields
(`RationalMap.isGenericallySmooth_iff_formallySmooth_functionFieldMap`). -/
@[mk_iff]
class RationalMap.IsGenericallySmooth (f : X ⤏ Y) : Prop where
  /-- Some representative has a smooth underlying morphism. -/
  exists_smooth_partialMap : ∃ g : X.PartialMap Y, Smooth g.hom ∧ g.toRationalMap = f

/-- The rational map of a partial map with smooth underlying morphism is generically smooth. -/
instance PartialMap.isGenericallySmooth_toRationalMap (f : X.PartialMap Y) [Smooth f.hom] :
    f.toRationalMap.IsGenericallySmooth :=
  ⟨f, inferInstance, rfl⟩

/-- The partial map of a smooth morphism, defined on all of `X`, has a smooth underlying
morphism. -/
instance Hom.smooth_toPartialMap_hom (f : X ⟶ Y) [Smooth f] : Smooth f.toPartialMap.hom := by
  rw [Hom.toPartialMap_hom]
  infer_instance

/-- The underlying morphism of the partial map of a partial isomorphism is an open immersion. -/
instance PartialIso.isOpenImmersion_toPartialMap_hom (e : X.PartialIso Y) :
    IsOpenImmersion e.toPartialMap.hom := by
  rw [PartialIso.toPartialMap_hom]
  infer_instance

/-- Restricting a partial map to a smaller dense open preserves smoothness of the underlying
morphism. -/
instance PartialMap.smooth_restrict_hom (f : X.PartialMap Y) [Smooth f.hom] (U : X.Opens)
    (hU : Dense (U : Set X)) (hU' : U ≤ f.domain) : Smooth (f.restrict U hU hU').hom := by
  rw [PartialMap.restrict_hom]
  infer_instance

/-- **A generically smooth rational map over `S` has a smooth representative over `S`.** -/
theorem RationalMap.exists_partialMap_over_smooth {S : Scheme.{u}} (f : X ⤏ Y) (sX : X ⟶ S)
    (sY : Y ⟶ S) [f.IsOver sX sY] [f.IsGenericallySmooth] :
    ∃ g : X.PartialMap Y, g.IsOver sX sY ∧ Smooth g.hom ∧ g.toRationalMap = f := by
  obtain ⟨g, _, rfl⟩ := IsGenericallySmooth.exists_smooth_partialMap (f := f)
  obtain ⟨U, hU, hU', h⟩ := g.exists_restrict_isOver sX sY
  exact ⟨g.restrict U hU hU', h, inferInstance, g.restrict_toRationalMap U hU hU'⟩

section Composition

variable [PreirreducibleSpace X] [Nonempty Y]

/-- The composite of partial maps with smooth underlying morphisms has a smooth underlying
morphism. -/
instance PartialMap.smooth_comp_hom (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z)
    [Smooth f.hom] [Smooth g.hom] : Smooth (f.comp g).hom := by
  rw [PartialMap.comp_hom]
  have : Smooth (f.hom ∣_ g.domain) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f.hom g.domain).flip ‹_›
  infer_instance

/-- The composite of a dominant generically smooth rational map with a generically smooth
rational map is generically smooth. -/
instance RationalMap.isGenericallySmooth_comp (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z)
    [f.IsGenericallySmooth] [g.IsGenericallySmooth] : (f.comp g).IsGenericallySmooth := by
  obtain ⟨f, _, rfl⟩ := IsGenericallySmooth.exists_smooth_partialMap (f := f)
  obtain ⟨g, _, rfl⟩ := IsGenericallySmooth.exists_smooth_partialMap (f := g)
  have : IsDominant f.hom := f.isDominant_toRationalMap_iff.mp ‹_›
  rw [RationalMap.toRationalMap_comp]
  infer_instance

end Composition

/-! ### Generic smoothness and function fields -/

/-- The rational map of a partial map `g` from an irreducible scheme is generically smooth exactly
when `g.hom` is smooth at the generic point of `X`. -/
theorem PartialMap.isGenericallySmooth_toRationalMap_iff_genericPoint_mem_smoothLocus
    [IrreducibleSpace X] (g : X.PartialMap Y) [LocallyOfFinitePresentation g.hom] :
    g.toRationalMap.IsGenericallySmooth ↔ genericPoint g.domain ∈ g.hom.smoothLocus := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g', _, h'⟩ := h
    obtain ⟨W, hW, hWl, hWr, e⟩ := PartialMap.toRationalMap_eq_iff.mp h'
    have : Nonempty W := hW.nonempty.to_subtype
    have : Smooth (X.homOfLE hWr ≫ g.hom) := by
      rw [← PartialMap.restrict_hom g W hW hWr, ← e]
      infer_instance
    rw [← (X.homOfLE hWr).genericPoint_eq_of_isDominant, ← Hom.mem_preimage,
      Hom.preimage_smoothLocus_eq, Hom.smoothLocus_eq_top]
    trivial
  · let V : X.Opens := g.domain.ι ''ᵁ g.hom.smoothLocus
    have hV : Dense (V : Set X) := V.isOpen.dense ⟨_, _, h, rfl⟩
    have hVle : V ≤ g.domain := g.domain.ι_image_le _
    have : Smooth (g.restrict V hV hVle).hom := by
      have hι : X.homOfLE hVle = (g.domain.ι.isoImage g.hom.smoothLocus).inv ≫
          g.hom.smoothLocus.ι := by
        rw [← cancel_mono g.domain.ι, homOfLE_ι, Category.assoc, Hom.isoImage_inv_ι]
      have : Smooth (g.hom.smoothLocus.ι ≫ g.hom) :=
        (g.hom.smooth_ι_comp_iff_le_smoothLocus _).mpr le_rfl
      rw [PartialMap.restrict_hom, hι, Category.assoc]
      infer_instance
    rw [← g.restrict_toRationalMap V hV hVle]
    infer_instance

/-- **A dominant rational map is generically smooth exactly when its extension of function fields
is formally smooth**, that is, separable as a possibly transcendental extension. Here `X` and `Y`
are integral, `Y` is locally Noetherian, and `f` is a map over a base `S` over which `X` is locally
of finite type. -/
theorem RationalMap.isGenericallySmooth_iff_formallySmooth_functionFieldMap [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] {S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [LocallyOfFiniteType sX] (f : X ⤏ Y) [f.IsDominant] [f.IsOver sX sY] :
    f.IsGenericallySmooth ↔ f.functionFieldMap.hom.FormallySmooth := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  have : IsDominant g.hom := g.isDominant_toRationalMap_iff.mp ‹_›
  have : LocallyOfFiniteType (g.hom ≫ sY) := by
    rw [g.over sX sY]
    infer_instance
  have : LocallyOfFiniteType g.hom := locallyOfFiniteType_of_comp g.hom sY
  rw [g.isGenericallySmooth_toRationalMap_iff_genericPoint_mem_smoothLocus, Hom.mem_smoothLocus,
    ← RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      (Y.presheaf.stalkCongr (.of_eq g.hom.genericPoint_eq_of_isDominant.symm)).hom,
    ← CommRingCat.hom_comp, g.hom.stalkCongr_hom_stalkMap_genericPoint]
  -- the function fields of `X` and of the domain of `g` agree
  have h : g.hom.functionFieldMap = g.toRationalMap.functionFieldMap ≫
      g.domain.ι.functionFieldMap := by
    rw [← Hom.functionFieldMap_toRationalMap, ← Hom.functionFieldMap_toRationalMap,
      ← RationalMap.functionFieldMap_comp]
    exact RationalMap.functionFieldMap_congr g.domain_ι_toRationalMap_comp.symm
  rw [h, CommRingCat.hom_comp, RingHom.FormallySmooth.respectsIso.cancel_right_isIso]

/-- **Generic smoothness in characteristic zero**: a dominant rational map over a field of
characteristic zero between integral schemes locally of finite type is generically smooth. -/
theorem RationalMap.isGenericallySmooth_of_charZero {k : Type u} [Field k] [CharZero k]
    [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsDominant]
    [f.IsOver sX sY] : f.IsGenericallySmooth := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  rw [f.isGenericallySmooth_iff_formallySmooth_functionFieldMap sX sY]
  have : CharZero Y.functionField := charZero_of_injective_ringHom
    (((ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.germToFunctionField ⊤).hom : k →+* _).injective
  algebraize [f.functionFieldMap.hom]
  exact RingHom.formallySmooth_algebraMap.mpr inferInstance

end AlgebraicGeometry.Scheme
