/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import TauCeti.CategoryTheory.Preadditive.ModCat.Baer

/-!
# Global dimension detected by cyclic modules

A cyclic module over a preadditive category is a quotient of a representable. The global
dimension is at most `n` if every cyclic module has projective dimension at most `n`.
Baer's criterion detects injectivity by vanishing of `Ext¹` out of cyclic modules, and
dimension shifting gives a test for higher injective dimension bounds.

## References

* M. Auslander, *On the dimension of modules and algebras III. Global dimension*,
  Nagoya Math. J. 9 (1955), 67–77, Theorem 1 (a)–(b), for the ring case.
* Mathlib's `ModuleCat.hasInjectiveDimensionLE_of_quotients` for the dimension-shifting argument.
-/

public section

open CategoryTheory Limits Abelian

namespace TauCeti.ModCat

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- Baer's criterion in Ext form: a module is injective exactly when `Ext¹` from every
quotient of a representable into it vanishes. -/
theorem injective_iff_subsingleton_ext_cyclic_one (M : ModCat.{v} C) :
    Injective M ↔ ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
      Subsingleton (Ext.{v} (cokernel I.arrow) M 1) := by
  refine ⟨fun _ _ _ ↦ Ext.subsingleton_of_injective _ M 0, fun h ↦ ?_⟩
  apply (baer_iff_injective M).mp
  rw [baer_iff_forall_subobject]
  intro X I f
  let S := ShortComplex.mk I.arrow (cokernel.π I.arrow) (cokernel.condition I.arrow)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel I.arrow) }
  obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ f)
    (add_zero 1) ((h X I).elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective g
  exact ⟨g, (Ext.mk₀_bijective _ _).injective (by
    simpa only [Ext.mk₀_comp_mk₀] using hg)⟩

/-- An injective dimension bound is detected by the vanishing of one Ext degree out of
all quotients of representables. -/
theorem hasInjectiveDimensionLE_iff_subsingleton_ext_cyclic (M : ModCat.{v} C) (n : ℕ) :
    HasInjectiveDimensionLE M n ↔ ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
      Subsingleton (Ext.{v} (cokernel I.arrow) M (n + 1)) := by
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
    refine ih _ fun X I ↦ subsingleton_of_forall_eq 0 fun e ↦ ?_
    let := h X I
    obtain ⟨e', rfl⟩ := Ext.covariant_sequence_exact₃ _ hP e rfl
      (Subsingleton.eq_zero _)
    rw [e'.eq_zero_of_injective, Ext.zero_comp]

variable (C) in
/-- **Auslander's cyclic-module criterion.** To bound global dimension, it suffices to bound
the projective dimension of every quotient of a representable. -/
theorem globalDimension_le_iff_cyclic (n : ℕ) :
    Abelian.globalDimension (ModCat.{v} C) ≤ n ↔
      ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
        HasProjectiveDimensionLE (cokernel I.arrow) n := by
  constructor
  · intro h X I
    exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).mp h _
  · intro h
    apply (Abelian.globalDimension_le_iff_hasInjectiveDimensionLE _ n).mpr
    intro M
    apply (hasInjectiveDimensionLE_iff_subsingleton_ext_cyclic M n).mpr
    intro X I
    let := h X I
    exact HasProjectiveDimensionLT.subsingleton _ _ _ le_rfl M

end TauCeti.ModCat
