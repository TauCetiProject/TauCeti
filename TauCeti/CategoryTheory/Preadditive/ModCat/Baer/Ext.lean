/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Baer.Basic

/-!
# Baer's criterion in terms of `Ext`

A cyclic module over a preadditive category `C` is a quotient of a representable, that is the
cokernel of a subobject of a representable. This file tests injectivity and injective dimension
of a module against the cyclic modules.

## Main results

* `TauCeti.ModCat.injective_iff_subsingleton_ext_cyclic_one`: a module is injective exactly when
  `Ext¹` from every cyclic module into it vanishes.
* `TauCeti.ModCat.hasInjectiveDimensionLE_iff_subsingleton_ext_cyclic`: a module has injective
  dimension at most `n` exactly when `Ext^(n+1)` from every cyclic module into it vanishes.

The results concern `ModCat.{v} C` and only assume that its `Ext` groups exist in some universe
`w` (`HasExt.{w}`) and, for the higher bounds, that it has enough injectives. Both hold when `C`
is essentially small in the universe `v`, where `ModCat.{v} C` is Grothendieck abelian.

## References

* Mathlib's `ModuleCat.injective_iff_subsingleton_ext_quotient_one`, with its extension lemma
  `ModuleCat.ext_quotient_one_subsingleton_iff`, for the `Ext¹` form of Baer's criterion over a
  ring, and `ModuleCat.hasInjectiveDimensionLE_of_quotients` for the dimension-shifting argument.
-/

public section

open CategoryTheory Limits Abelian

namespace TauCeti.ModCat

universe w u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasExt.{w} (ModCat.{v} C)]

/-- Baer's criterion in Ext form: a module is injective exactly when `Ext¹` from every
quotient of a representable into it vanishes. This generalizes Mathlib's
`ModuleCat.injective_iff_subsingleton_ext_quotient_one` from rings to preadditive categories. -/
theorem injective_iff_subsingleton_ext_cyclic_one (M : ModCat.{v} C) :
    Injective M ↔ ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
      Subsingleton (Ext.{w} (cokernel I.arrow) M 1) := by
  refine ⟨fun _ _ _ ↦ Ext.subsingleton_of_injective _ M 0, fun h ↦ ?_⟩
  refine (baer_iff_injective M).mp ((baer_iff_forall_subobject M).mpr fun X I f ↦ ?_)
  exact (cokernelSequence_shortExact I.arrow).exists_f_comp_eq_of_ext_eq_zero
    (fun x ↦ (h X I).elim x 0) f

/-- An injective dimension bound is detected by the vanishing of one Ext degree out of
all quotients of representables. -/
theorem hasInjectiveDimensionLE_iff_subsingleton_ext_cyclic [EnoughInjectives (ModCat.{v} C)]
    (M : ModCat.{v} C) (n : ℕ) :
    HasInjectiveDimensionLE M n ↔ ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
      Subsingleton (Ext.{w} (cokernel I.arrow) M (n + 1)) := by
  refine ⟨fun _ _ _ ↦ HasInjectiveDimensionLT.subsingleton M _ _ le_rfl _, ?_⟩
  induction n generalizing M with
  | zero =>
    exact fun h ↦ (injective_iff_hasInjectiveDimensionLE_zero M).mp
      ((injective_iff_subsingleton_ext_cyclic_one M).mpr h)
  | succ n ih =>
    intro h
    let P : InjectivePresentation M := Classical.arbitrary _
    have hP := P.shortExact_shortComplex
    apply (hP.hasInjectiveDimensionLT_X₃_iff n P.injective).mp
    refine ih _ fun X I ↦ ?_
    have := h X I
    exact (hP.extClass_postcomp_bijective (cokernel I.arrow) rfl
      (Ext.subsingleton_of_injective _ _ _) (Ext.subsingleton_of_injective _ _ _)).1.subsingleton

end TauCeti.ModCat
