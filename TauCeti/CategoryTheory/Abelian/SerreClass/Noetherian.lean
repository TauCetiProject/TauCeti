/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

import TauCeti.Algebra.Homology.ShortComplex.SubquotientPresentation
import TauCeti.CategoryTheory.Abelian.Subobject.Basic
import TauCeti.CategoryTheory.Abelian.Subobject.Modular

/-!
# Noetherian objects form a Serre class

In an abelian category, the Noetherian objects (Mathlib's `IsNoetherianObject`: the subobjects
satisfy the ascending chain condition) form a Serre class. Mathlib already shows that they contain
zero and are closed under subobjects; this file adds closure under quotients and extensions.

## Main results

* `CategoryTheory.isNoetherianObject_of_epi`: a quotient of a Noetherian object is Noetherian.
* `CategoryTheory.ShortComplex.ShortExact.isNoetherianObject_X₂`: an extension of Noetherian
  objects is Noetherian.
* `CategoryTheory.isNoetherianObject` is a Serre class (`ObjectProperty.IsSerreClass`).

## Implementation notes

For an epimorphism `p : X ⟶ Y`, taking preimages along `p` embeds the subobjects of `Y` into those
of `X` (`CategoryTheory.Subobject.exists_pullback_eq_self_of_epi`). For a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, with `a` the kernel of `X₂ ⟶ X₃`, the subobjects of `X₁` are the
subobjects of `X₂` below `a` (`CategoryTheory.ShortComplex.ShortExact.subobjectIicOrderIso`) and,
by the correspondence theorem, those of `X₃` are the subobjects of `X₂` above `a`
(`CategoryTheory.ShortComplex.ShortExact.subobjectIciOrderIso`). As the lattice `Subobject X₂` is
modular, a subobject `T` is determined by `T ⊓ a` and `T ⊔ a` (`strictMono_inf_prod_sup`).
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- A quotient of a Noetherian object is Noetherian. -/
theorem isNoetherianObject_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] [IsNoetherianObject X] :
    IsNoetherianObject Y :=
  (isNoetherianObject.is_iff Y).2 <|
    ((Subobject.pullback p).monotone.strictMono_of_injective
      (Function.LeftInverse.injective (Subobject.exists_pullback_eq_self_of_epi p))).wellFoundedGT

/-- The middle term of a short exact sequence with Noetherian outer terms is Noetherian. -/
theorem ShortComplex.ShortExact.isNoetherianObject_X₂ {S : ShortComplex C} (hS : S.ShortExact)
    [IsNoetherianObject S.X₁] [IsNoetherianObject S.X₃] : IsNoetherianObject S.X₂ := by
  have : WellFoundedGT (Set.Iic (kernelSubobject S.g)) :=
    hS.subobjectIicOrderIso.strictMono.wellFoundedGT
  have : WellFoundedGT (Set.Ici (kernelSubobject S.g)) :=
    hS.subobjectIciOrderIso.strictMono.wellFoundedGT
  -- In the modular lattice `Subobject S.X₂`, a subobject `T` is determined by
  -- `T ⊓ kernelSubobject S.g` and `T ⊔ kernelSubobject S.g`.
  refine (isNoetherianObject.is_iff S.X₂).2 (StrictMono.wellFoundedGT
    (f := fun T ↦ ((⟨T ⊓ kernelSubobject S.g, Set.mem_Iic.2 inf_le_right⟩ : Set.Iic _),
      (⟨T ⊔ kernelSubobject S.g, Set.mem_Ici.2 le_sup_right⟩ : Set.Ici _))) fun T₁ T₂ h ↦ ?_)
  obtain h' | h' := Prod.lt_iff.1 (strictMono_inf_prod_sup (z := kernelSubobject S.g) h)
  · exact Prod.lt_iff.2 (Or.inl ⟨Subtype.coe_lt_coe.1 h'.1, Subtype.coe_le_coe.1 h'.2⟩)
  · exact Prod.lt_iff.2 (Or.inr ⟨Subtype.coe_le_coe.1 h'.1, Subtype.coe_lt_coe.1 h'.2⟩)

/-- Noetherian objects of an abelian category form a Serre class: they contain zero and are
closed under subobjects, quotients and extensions. -/
instance : (isNoetherianObject (C := C)).IsSerreClass where
  prop_of_epi p _ hX := by
    rw [← isNoetherianObject.is_iff] at hX ⊢
    exact isNoetherianObject_of_epi p
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [← isNoetherianObject.is_iff] at h₁ h₃ ⊢
    exact hS.isNoetherianObject_X₂

end CategoryTheory
