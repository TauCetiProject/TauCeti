/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Abelian.SubquotientPresentation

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
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, with `a` the subobject of `X₂` represented by `X₁ ⟶ X₂`, the
subobjects of `X₁` are the subobjects of `X₂` below `a` and, by the correspondence theorem, those
of `X₃` are the subobjects of `X₂` above `a`. As the lattice `Subobject X₂` is modular, a
subobject `T` is determined by `T ⊓ a` and `T ⊔ a` (`strictMono_inf_prod_sup`).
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
  have := hS.mono_f
  have := hS.epi_g
  have hker : kernelSubobject S.g = Subobject.mk S.f := by
    rw [← imageSubobject_mono]
    exact (S.exact_iff_image_eq_kernel.1 hS.exact).symm
  -- `X₃` is presented inside `X₂` by the subobjects `mk S.f ≤ ⊤`, with projection `S.g`.
  let P := TauCeti.SubquotientPresentation.ofEpi (le_top : Subobject.mk S.f ≤ ⊤)
    ((⊤ : Subobject S.X₂).arrow ≫ S.g)
    (by rw [← Subobject.pullback_bot, Subobject.pullback_comp, Subobject.pullback_bot, hker])
  have : WellFoundedGT (Set.Iic (Subobject.mk S.f)) :=
    ((Subobject.mapIsoToOrderIso (Subobject.underlyingIso S.f).symm).trans
      (Subobject.subobjectOrderIso _)).symm.strictMono.wellFoundedGT
  have : WellFoundedGT (Set.Ici (Subobject.mk S.f)) :=
    (P.orderIso.trans (Set.orderIsoOfEq _ _ Set.Icc_top)).symm.strictMono.wellFoundedGT
  -- In the modular lattice `Subobject S.X₂`, a subobject `T` is determined by `T ⊓ mk S.f` and
  -- `T ⊔ mk S.f`.
  refine (isNoetherianObject.is_iff S.X₂).2 (StrictMono.wellFoundedGT
    (f := fun T ↦ ((⟨T ⊓ Subobject.mk S.f, Set.mem_Iic.2 inf_le_right⟩ : Set.Iic _),
      (⟨T ⊔ Subobject.mk S.f, Set.mem_Ici.2 le_sup_right⟩ : Set.Ici _))) fun T₁ T₂ h ↦ ?_)
  obtain h' | h' := Prod.lt_iff.1 (strictMono_inf_prod_sup (z := Subobject.mk S.f) h)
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
