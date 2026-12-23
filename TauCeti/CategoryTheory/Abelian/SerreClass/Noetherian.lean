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
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.ObjectProperty.Extensions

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
every nonzero quotient of `X` has a nonzero subobject satisfying `P`: a maximal subobject of `X`
satisfying `P` is all of `X`. -/
theorem prop_of_forall_epi_exists_mono (X : C) [IsNoetherianObject X]
    (h : ∀ ⦃Q : C⦄ (p : X ⟶ Q) [Epi p], ¬ IsZero Q →
      ∃ (T : C) (t : T ⟶ Q), Mono t ∧ P T ∧ ¬ IsZero T) : P X := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  obtain ⟨S, hS, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Subobject X))
    {S | P (S : C)} ⟨⊥, P.prop_of_iso Subobject.botCoeIsoZero.symm P.prop_zero⟩
  by_cases hQ : IsZero (cokernel S.arrow)
  · have : Epi S.arrow := Preadditive.epi_of_isZero_cokernel _ hQ
    have := isIso_of_mono_of_epi S.arrow
    exact P.prop_of_iso (asIso S.arrow) hS
  obtain ⟨T, t, _, hT, hT0⟩ := h (cokernel.π S.arrow) hQ
  -- the preimage of `T` in `X` is an extension of `T` by `S`
  have hw : (0 : (S : C) ⟶ T) ≫ t = S.arrow ≫ cokernel.π S.arrow := by simp
  let a : (S : C) ⟶ pullback t (cokernel.π S.arrow) := pullback.lift 0 S.arrow hw
  have ha : a ≫ pullback.snd _ _ = S.arrow := pullback.lift_snd _ _ _
  have ha' : a ≫ pullback.fst _ _ = 0 := pullback.lift_fst _ _ _
  have : Mono a := mono_of_mono_fac ha
  have hE : (ShortComplex.mk a (pullback.fst t (cokernel.π S.arrow)) ha').ShortExact := by
    refine .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ ha' fun x hx ↦
      ⟨Abelian.monoLift S.arrow (x ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← pullback.condition, reassoc_of% hx, zero_comp]), ?_⟩))
      inferInstance (inferInstanceAs (Epi (pullback.fst t _)))
    ext
    · simp [ha', hx]
    · simp [ha]
  have hle : S ≤ Subobject.mk (pullback.snd t (cokernel.π S.arrow)) :=
    Subobject.le_mk_of_comm a ha
  refine absurd (hle.lt_of_ne fun heq ↦ hT0 ?_)
    (hmax _ (P.prop_of_iso (Subobject.underlyingIso _).symm (P.prop_X₂_of_shortExact hE hS hT)))
  -- otherwise `S` is all of the preimage, so its quotient `T` is zero
  have ha₂ : a = (Subobject.isoOfEqMk S _ heq).hom := by
    rw [← cancel_mono (pullback.snd t (cokernel.π S.arrow)), ha]
    simp
  have : Epi a := by
    rw [ha₂]
    infer_instance
  exact IsZero.of_epi_eq_zero (pullback.fst t (cokernel.π S.arrow)) (by
    rw [← cancel_epi a, ha', comp_zero])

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
