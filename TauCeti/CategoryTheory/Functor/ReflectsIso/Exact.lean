/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-!
# Jointly faithful functors reflect exactness

A jointly faithful family of functors between categories with zero morphisms reflects exact and
short exact sequences. The functors only have to preserve zero morphisms: they need not be exact.
No category has to be abelian, but the sequence in the source must have homology, which is automatic
in an abelian category.

Mathlib has the case of a single functor between abelian categories
(`CategoryTheory.Functor.reflects_exact_of_faithful` and
`CategoryTheory.ShortExact.reflects_shortExact_of_faithful`). The proof of the first is adapted
here. For a family of exact functors which jointly reflect isomorphisms, it has equivalences
(`CategoryTheory.JointlyReflectIsomorphisms.exact_iff` and
`CategoryTheory.JointlyReflectIsomorphisms.shortExact_iff`).

## Main results

* `CategoryTheory.JointlyFaithful.exact`: a jointly faithful family reflects exact sequences.
* `CategoryTheory.JointlyFaithful.shortExact`: a jointly faithful family reflects short exact
  sequences.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.JointlyFaithful

variable {C I : Type*} {D : I → Type*} [Category* C] [∀ i, Category* (D i)]
  [HasZeroMorphisms C] [∀ i, HasZeroMorphisms (D i)] {F : ∀ i, C ⥤ D i}
  [∀ i, (F i).PreservesZeroMorphisms]

/-- A jointly faithful family of functors reflects exactness of a sequence that has homology. The
functors only have to preserve zero morphisms, and no category has to be abelian. -/
lemma exact (hF : JointlyFaithful F) {S : ShortComplex C} [S.HasHomology]
    (hS : ∀ i, (S.map (F i)).Exact) : S.Exact := by
  rw [S.exact_iff_iCycles_pOpcycles_zero]
  refine hF.map_injective fun i ↦ ?_
  have hι : (F i).map S.iCycles ≫ (S.map (F i)).g = 0 := by
    rw [ShortComplex.map_g, ← Functor.map_comp, S.iCycles_g, Functor.map_zero]
  have hπ : (S.map (F i)).f ≫ (F i).map S.pOpcycles = 0 := by
    rw [ShortComplex.map_f, ← Functor.map_comp, S.f_pOpcycles, Functor.map_zero]
  rw [Functor.map_comp, Functor.map_zero, (hS i).comp_eq_zero hι hπ]

/-- A jointly faithful family of functors reflects short exactness of a sequence that has homology.
The functors only have to preserve zero morphisms, and no category has to be abelian. -/
lemma shortExact (hF : JointlyFaithful F) {S : ShortComplex C} [S.HasHomology]
    (hS : ∀ i, (S.map (F i)).ShortExact) : S.ShortExact where
  exact := hF.exact fun i ↦ (hS i).exact
  mono_f :=
    have (i : I) : Mono ((F i).map S.f) := (hS i).mono_f
    hF.jointlyReflectMonomorphisms.mono S.f
  epi_g :=
    have (i : I) : Epi ((F i).map S.g) := (hS i).epi_g
    hF.jointlyReflectEpimorphisms.epi S.g

end CategoryTheory.JointlyFaithful
