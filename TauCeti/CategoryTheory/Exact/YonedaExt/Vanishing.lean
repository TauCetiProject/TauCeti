/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Injective
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic

/-!
# Vanishing of `Ext¹` at relative projectives and injectives

An extension `X ⟶ Y ⟶ Z` of an exact structure `E` splits when `Z` is relatively projective, since
the deflation lifts the identity of `Z`. Dually, it splits when `X` is relatively injective. Hence
`Ext¹_E(Z, W)` vanishes when `Z` is relatively projective, and `Ext¹_E(W, X)` vanishes when `X` is
relatively injective. For the abelian exact structure on an abelian category, this is the
vanishing of `Ext¹` at projective and injective objects.

## Main results

* `TauCeti.ExactStructure.subsingleton_ext1_of_isProjective` and
  `TauCeti.ExactStructure.subsingleton_ext1_of_isInjective`: vanishing at relative projectives and
  injectives.
* `TauCeti.ExactStructure.subsingleton_abelian_ext1_of_projective` and
  `TauCeti.ExactStructure.subsingleton_abelian_ext1_of_injective`: the abelian case.

The converses, that vanishing of `Ext¹_E(Z, -)` characterises relative projectivity, are
`TauCeti.ExactStructure.isProjective_iff_forall_ext1_eq_zero` and its dual in
`TauCeti/CategoryTheory/Exact/YonedaExt/TrivialIdeal.lean`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {X : C}

/-- `Ext¹_E(X, W)` vanishes when `X` is relatively projective: the deflation of every extension
lifts the identity of `X`, so the extension splits. -/
theorem subsingleton_ext1_of_isProjective (hX : E.isProjective X) (W : C) :
    Subsingleton (E.Ext1 X W) :=
  subsingleton_of_forall_eq 0 <| Ext1.induction fun e ↦ by
    obtain ⟨s, hs⟩ := isProjective_iff.1 hX (E.isDeflation_g e.conflation) (𝟙 X)
    exact (Ext1.mk_eq_zero_iff_isSplitEpi e).2 (IsSplitEpi.mk' ⟨s, hs⟩)

/-- `Ext¹_E(W, X)` vanishes when `X` is relatively injective: the identity of `X` extends along
the inflation of every extension, so the extension splits. -/
theorem subsingleton_ext1_of_isInjective (hX : E.isInjective X) (W : C) :
    Subsingleton (E.Ext1 W X) :=
  subsingleton_of_forall_eq 0 <| Ext1.induction fun e ↦ by
    obtain ⟨r, hr⟩ := isInjective_iff.1 hX (E.isInflation_f e.conflation) (𝟙 X)
    exact (Ext1.mk_eq_zero_iff_isSplitMono e).2 (IsSplitMono.mk' ⟨r, hr⟩)

/-- In an abelian category, `Ext¹(X, W)` vanishes when `X` is projective. -/
theorem subsingleton_abelian_ext1_of_projective {A : Type u} [Category.{v} A] [Abelian A]
    (X W : A) [Projective X] : Subsingleton ((ExactStructure.abelian A).Ext1 X W) :=
  subsingleton_ext1_of_isProjective ((abelian_isProjective_iff X).2 inferInstance) W

/-- In an abelian category, `Ext¹(W, X)` vanishes when `X` is injective. -/
theorem subsingleton_abelian_ext1_of_injective {A : Type u} [Category.{v} A] [Abelian A]
    (W X : A) [Injective X] : Subsingleton ((ExactStructure.abelian A).Ext1 W X) :=
  subsingleton_ext1_of_isInjective ((abelian_isInjective_iff X).2 inferInstance) W

end ExactStructure

end TauCeti
