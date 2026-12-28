/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.Algebra.Module.Generator
import TauCeti.Algebra.Category.ModuleCat.AdditiveClosure
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Cochains of `Hom(X, Y)` for complexes of modules

For a chain complex `X` of `R`-modules and an `R`-module `Y`, an element of degree `i` of Mathlib's
cochain complex `ChainComplex.linearYonedaObj X S Y` of `S`-modules is a morphism `X.X i ⟶ Y`. The
additive structure on these cochains is that of morphisms of modules, but the two types agree only
after unfolding `ChainComplex.linearYonedaObj`, so rewriting lemmas about morphisms such as
`ModuleCat.hom_sub` do not apply to cochains directly. This file records the underlying linear map
of the zero cochain and of a difference of cochains.

It also compares coefficients: if `Y` is a generator (`TauCeti.Module.IsGenerator`), then exactness
of `Hom(X, Y)` in a degree implies exactness of `Hom(X, Z)` in that degree for every finitely
generated projective module `Z` (`ChainComplex.exactAt_linearYonedaObj_of_isGenerator`).
-/

public section

open CategoryTheory Limits

universe u v

namespace TauCeti.ChainComplex

variable {R : Type u} [Ring R] {S : Type*} [Ring S] [Linear S (ModuleCat.{v} R)]
  {α : Type*} [AddRightCancelSemigroup α] [One α] {X : _root_.ChainComplex (ModuleCat.{v} R) α}
  {Y : ModuleCat.{v} R} {i : α}

/-- The zero cochain of `Hom(X, Y)` is the zero linear map. -/
@[simp]
lemma linearYonedaObj_hom_zero : ModuleCat.Hom.hom (0 : (X.linearYonedaObj S Y).X i) = 0 :=
  rfl

/-- A difference of cochains of `Hom(X, Y)` is the difference of their linear maps. -/
@[simp]
lemma linearYonedaObj_hom_sub (u v : (X.linearYonedaObj S Y).X i) :
    ModuleCat.Hom.hom (u - v) = ModuleCat.Hom.hom u - ModuleCat.Hom.hom v :=
  rfl

/-- **Change of coefficients from a generator.** Let `Y` be a generator of the category of
`R`-modules, and let `Z` be a finitely generated projective module. If `Hom(X, Y)` is exact in
degree `i`, then so is `Hom(X, Z)`. -/
theorem _root_.ChainComplex.exactAt_linearYonedaObj_of_isGenerator [Module.IsGenerator R Y]
    {Z : ModuleCat.{v} R} [Module.Finite R Z] [Module.Projective R Z]
    (hY : (X.linearYonedaObj S Y).ExactAt i) :
    (X.linearYonedaObj S Z).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hY ⊢
  -- `Z` is a retract of a finite power of `Y`, and the modules at which the additive functor
  -- `F = Hⁱ(Hom(X, -))` vanishes are closed under finite products and retracts.
  let F := X.linearYonedaObjFunctor S ⋙ HomologicalComplex.homologyFunctor _ _ i
  have hF (W : ModuleCat.{v} R) : ObjectProperty.inverseImage IsZero F W ↔
      IsZero ((X.linearYonedaObj S W).homology i) := by
    simp only [F, ObjectProperty.prop_inverseImage_iff, Functor.comp_obj,
      ChainComplex.linearYonedaObjFunctor_obj, HomologicalComplex.homologyFunctor_obj]
  obtain ⟨n, f, g, -, -, hfg⟩ :=
    Module.IsGenerator.exists_comp_eq_id_of_projective (R := R) (M := Y) Z
  exact (hF Z).1 <| additiveClosure_le_iff.2 ((hF Y).2 hY) _
    (ModuleCat.additiveClosure_iff_exists_comp_eq_id_pi.2 ⟨n, g, f, hfg⟩)

end TauCeti.ChainComplex
