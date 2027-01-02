/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.SubquotientPresentation
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Order.ModularLattice.ChainCondition

/-!
# Noetherian objects form a Serre class

In an abelian category, the Noetherian objects (Mathlib's `IsNoetherianObject`: the subobjects
satisfy the ascending chain condition) form a Serre class. Mathlib already shows that they contain
zero and are closed under subobjects; this file adds closure under quotients and extensions.

It also proves a dévissage principle: a property of objects containing zero and closed under
extensions holds for a Noetherian object as soon as every nonzero quotient of that object has a
nonzero subobject with the property.

## Main results

* `CategoryTheory.isNoetherianObject_of_epi`: a quotient of a Noetherian object is Noetherian.
* `CategoryTheory.ShortComplex.ShortExact.isNoetherianObject_X₂`: an extension of Noetherian
  objects is Noetherian.
* `CategoryTheory.isNoetherianObject` is a Serre class (`ObjectProperty.IsSerreClass`).
* `CategoryTheory.isNoetherianObject_induction`: **Noetherian induction**, for a statement about
  Noetherian objects that holds for `X` when it holds for the proper quotients of `X`.
* `CategoryTheory.ObjectProperty.prop_of_forall_epi_exists_mono` and
  `CategoryTheory.ObjectProperty.prop_of_forall_epi_exists_ne_zero`: dévissage for Noetherian
  objects.

## Implementation notes

For an epimorphism `p : X ⟶ Y`, taking preimages along `p` embeds the subobjects of `Y` into those
of `X` (`CategoryTheory.Subobject.exists_pullback_eq_self_of_epi`). For a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, with `a` the kernel of `X₂ ⟶ X₃`, the subobjects of `X₁` are the
subobjects of `X₂` below `a` (`CategoryTheory.ShortComplex.ShortExact.subobjectIicOrderIso`) and,
by the correspondence theorem, those of `X₃` are the subobjects of `X₂` above `a`
(`CategoryTheory.ShortComplex.ShortExact.subobjectIciOrderIso`). As the lattice `Subobject X₂` is
modular, the two interval chain conditions combine by
`IsModularLattice.wellFoundedGT_of_Iic_Ici`.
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
  exact (isNoetherianObject.is_iff S.X₂).2
    (IsModularLattice.wellFoundedGT_of_Iic_Ici (kernelSubobject S.g))

/-- Noetherian objects of an abelian category form a Serre class: they contain zero and are
closed under subobjects, quotients and extensions. -/
instance : (isNoetherianObject (C := C)).IsSerreClass where
  prop_of_epi p _ hX := by
    rw [← isNoetherianObject.is_iff] at hX ⊢
    exact isNoetherianObject_of_epi p
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [← isNoetherianObject.is_iff] at h₁ h₃ ⊢
    exact hS.isNoetherianObject_X₂

/-- **Noetherian induction.** A statement holds for every Noetherian object if it holds for a
Noetherian object `X` whenever it holds for every proper quotient of `X`. -/
theorem isNoetherianObject_induction {motive : C → Prop}
    (quotient : ∀ (X : C) [IsNoetherianObject X],
      (∀ ⦃Y : C⦄ (q : X ⟶ Y) [Epi q], ¬ IsIso q → motive Y) → motive X)
    (E : C) [IsNoetherianObject E] : motive E := by
  -- Induct on the kernel of the quotient map from `E`, which grows along a proper quotient.
  suffices ∀ (K : Subobject E) ⦃X : C⦄ (p : E ⟶ X) [Epi p], kernelSubobject p = K → motive X from
    this _ (𝟙 E) rfl
  intro K
  induction K using WellFoundedGT.induction with | _ K ih
  rintro X p _ rfl
  have := isNoetherianObject_of_epi p
  refine quotient X fun Y q _ hq ↦ ih (kernelSubobject (p ≫ q)) (lt_of_le_of_ne
    (kernelSubobject_comp_le p q) fun h ↦ hq ?_) (p ≫ q) rfl
  -- The preimage of `ker q` under `p` is `ker (p ≫ q)`, so with equal kernels `ker q = ⊥`.
  have hq' : kernelSubobject q = ⊥ :=
    (TauCeti.SubquotientPresentation.ofEpiTop p).preimage_eq_B_iff.1 (by
      rw [TauCeti.SubquotientPresentation.preimage_ofEpiTop, Subobject.pullback_kernelSubobject,
        TauCeti.SubquotientPresentation.ofEpiTop_B, h])
  have := Abelian.mono_of_kernel_ι_eq_zero q (Subobject.mk_eq_bot_iff_zero.1 hq')
  exact isIso_of_mono_of_epi q

namespace ObjectProperty

variable (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderExtensions]

/-- **Dévissage for Noetherian objects.** Let `P` be a property of objects of an abelian category
which contains zero and is closed under extensions. A Noetherian object `X` satisfies `P` as soon as
every nonzero quotient of `X` has a nonzero subobject satisfying `P`. -/
theorem prop_of_forall_epi_exists_mono (X : C) [IsNoetherianObject X]
    (h : ∀ ⦃Q : C⦄ (p : X ⟶ Q) [Epi p], ¬ IsZero Q →
      ∃ (T : C) (t : T ⟶ Q), Mono t ∧ P T ∧ ¬ IsZero T) : P X := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  induction X using isNoetherianObject_induction with | quotient X ih
  by_cases hX : IsZero X
  · exact P.prop_of_isZero hX
  -- `X` is an extension of a proper quotient by a nonzero subobject `T` satisfying `P`.
  obtain ⟨T, t, _, hT, hT₀⟩ := h (𝟙 X) hX
  have hQ : P (cokernel t) := ih (cokernel.π t)
    (fun _ ↦ hT₀ (.of_mono_eq_zero t (eq_zero_of_mono_cokernel t))) fun _ p _ ↦ h (cokernel.π t ≫ p)
  -- This is `ShortComplex.cokernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (cokernel.condition t)).ShortExact :=
    TauCeti.cokernelSequence_shortExact t
  exact P.prop_X₂_of_shortExact hS hT hQ

/-- Let `P` be a property of objects of an abelian category which contains zero and is closed under
extensions and quotients. A Noetherian object `X` satisfies `P` as soon as every nonzero quotient of
`X` receives a nonzero morphism from an object satisfying `P`. -/
theorem prop_of_forall_epi_exists_ne_zero [P.IsClosedUnderQuotients] (X : C)
    [IsNoetherianObject X]
    (h : ∀ ⦃Q : C⦄ (p : X ⟶ Q) [Epi p], ¬ IsZero Q → ∃ (T : C) (t : T ⟶ Q), P T ∧ t ≠ 0) :
    P X :=
  P.prop_of_forall_epi_exists_mono X fun Q p _ hQ ↦ by
    obtain ⟨T, t, hT, ht⟩ := h p hQ
    exact ⟨_, image.ι t, inferInstance, P.prop_of_epi (factorThruImage t) hT,
      fun h0 ↦ ht (by rw [← image.fac t, h0.eq_zero_of_src (image.ι t), comp_zero])⟩

end ObjectProperty

end CategoryTheory
