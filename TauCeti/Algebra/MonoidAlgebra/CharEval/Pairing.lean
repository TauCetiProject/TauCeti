/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain.Lift

/-!
# Evaluating a group algebra through a pairing

Let `A` be an additive monoid, `G` a type with a multiplication and a unit, `k` a commutative
semiring and `S` a domain that contains `k`. A pairing `B : A × G → Sˣ`, a homomorphism in both
variables, and a character `r : A → Sˣ` give for each `g : G` a character `a ↦ r(a) B(a, g)` of `A`
(`MonoidHom.pairingChar`), and so an evaluation `k[A] → S`. By Dedekind's independence of characters
these evaluations detect whether an element of `k[A]` is zero, if `B` separates the elements of its
support (`AddMonoidAlgebra.eq_zero_of_forall_lift_pairingChar_eq_zero`).

If `A` is a group, and `B` and `r` are trivial on a normal subgroup `T`, the evaluations factor
through `k[A ⧸ T]`. They then detect whether the image of an element there is zero, if `B` separates
the classes modulo `T` of the elements of its support
(`AddMonoidAlgebra.mapDomain_mk_eq_zero_iff_forall_lift_pairingChar`).
-/

public section

open Multiplicative

namespace MonoidHom

variable {M G R : Type*} [MulOneClass M] [MulOneClass G] [CommMonoid R]

/-- The character `a ↦ r(a) B(a, g)` of `M` given by a pairing `B`, a character `r` and a point
`g`. -/
def pairingChar (B : M →* G →* Rˣ) (r : M →* Rˣ) (g : G) : M →* R :=
  (Units.coeHom R).comp (r * (MonoidHom.eval g).comp B)

@[simp]
theorem pairingChar_apply (B : M →* G →* Rˣ) (r : M →* Rˣ) (g : G) (a : M) :
    B.pairingChar r g a = r a * B a g := (rfl)

end MonoidHom

namespace AddMonoidAlgebra

section Monoid

variable {A G k S : Type*} [AddMonoid A] [MulOneClass G] [CommSemiring k] [CommRing S] [IsDomain S]
  [Algebra k S] [FaithfulSMul k S] {B : Multiplicative A →* G →* Sˣ} {r : Multiplicative A →* Sˣ}

/-- **The evaluations through a pairing detect zero**: if `k` embeds in the domain `S`, `B`
separates the elements of the support of `f`, and `f` vanishes under every character
`a ↦ r(a) B(a, g)`, then `f = 0`. -/
theorem eq_zero_of_forall_lift_pairingChar_eq_zero {f : AddMonoidAlgebra k A}
    (hB : Set.InjOn (fun a ↦ B (ofAdd a)) f.coeff.support)
    (h : ∀ g, lift k S A (B.pairingChar r g) f = 0) : f = 0 := by
  have hinj : Function.Injective fun a : f.coeff.support ↦
      (Units.coeHom S).comp (B (ofAdd (a : A))) := fun a b hab ↦
    Subtype.ext <| hB a.property b.property <| MonoidHom.ext fun g ↦
      Units.ext (DFunLike.congr_fun hab g)
  have hli := (linearIndependent_monoidHom G S).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hli
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a ↦ ?_)
  by_contra ha
  have h0 := hli (fun a ↦ algebraMap k S (f.coeff a) * r (ofAdd (a : A))) (funext fun g ↦ ?_)
    ⟨a, Finsupp.mem_support_iff.mpr ha⟩
  · exact ha ((FaithfulSMul.algebraMap_eq_zero_iff k S).mp
      ((mul_eq_zero_iff_right (r (ofAdd a)).ne_zero).mp h0))
  · have hg := h g
    rw [lift_apply', Finsupp.sum, ← Finset.sum_coe_sort] at hg
    simpa [mul_assoc] using hg

end Monoid

section Quotient

variable {A k : Type*} [AddGroup A] [CommSemiring k] {T : AddSubgroup A} [T.Normal]

/-- A character `χ` that is trivial on a normal subgroup `T` vanishes on the elements of `k[A]`
whose image in `k[A ⧸ T]` is zero. -/
theorem lift_eq_zero_of_mapDomain_mk_eq_zero {S : Type*} [Semiring S] [Algebra k S]
    {χ : Multiplicative A →* S} (hχ : ∀ t ∈ T, χ (ofAdd t) = 1) {f : AddMonoidAlgebra k A}
    (h : mapDomain (QuotientAddGroup.mk' T) f = 0) : lift k S A χ f = 0 := by
  let χ' : Multiplicative (A ⧸ T) →* S := AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift T (MonoidHom.toAdditiveRight χ) fun t ht ↦ by simp [hχ t ht])
  have hχ' : χ'.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' T)) = χ :=
    MonoidHom.ext fun a ↦ by simp [χ']
  rw [← hχ', ← lift_mapDomain, h, map_zero]

variable {G S : Type*} [MulOneClass G]

/-- If `B` and `r` are trivial on `T`, then every character `a ↦ r(a) B(a, g)` vanishes on the
elements whose image in `k[A ⧸ T]` is zero. -/
theorem lift_pairingChar_eq_zero_of_mapDomain_mk_eq_zero [CommSemiring S] [Algebra k S]
    {B : Multiplicative A →* G →* Sˣ} {r : Multiplicative A →* Sˣ}
    (hB : ∀ t ∈ T, B (ofAdd t) = 1) (hr : ∀ t ∈ T, r (ofAdd t) = 1) {f : AddMonoidAlgebra k A}
    (h : mapDomain (QuotientAddGroup.mk' T) f = 0) (g : G) :
    lift k S A (B.pairingChar r g) f = 0 :=
  lift_eq_zero_of_mapDomain_mk_eq_zero (fun t ht ↦ by simp [hB t ht, hr t ht]) h

/-- **The evaluations through a pairing detect zero modulo a normal subgroup.** Let `k` embed in
the domain `S`, let `B` and `r` be trivial on `T`, and let `B` separate the classes modulo `T` of
the elements of the support of `f`. Then the image of `f` in `k[A ⧸ T]` is zero exactly when `f`
vanishes under every character `a ↦ r(a) B(a, g)`. -/
theorem mapDomain_mk_eq_zero_iff_forall_lift_pairingChar [CommRing S] [IsDomain S] [Algebra k S]
    [FaithfulSMul k S] {B : Multiplicative A →* G →* Sˣ} {r : Multiplicative A →* Sˣ}
    (hB : ∀ t ∈ T, B (ofAdd t) = 1) (hr : ∀ t ∈ T, r (ofAdd t) = 1) {f : AddMonoidAlgebra k A}
    (hf : ∀ a ∈ f.coeff.support, ∀ a' ∈ f.coeff.support,
      B (ofAdd (a - a')) = 1 → a - a' ∈ T) :
    mapDomain (QuotientAddGroup.mk' T) f = 0 ↔ ∀ g, lift k S A (B.pairingChar r g) f = 0 := by
  classical
  let B' : Multiplicative (A ⧸ T) →* G →* Sˣ := AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift (M := Additive (G →* Sˣ)) T (MonoidHom.toAdditiveRight B) fun t ht ↦ by
      simp [hB t ht])
  let r' : Multiplicative (A ⧸ T) →* Sˣ := AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift T (MonoidHom.toAdditiveRight r) fun t ht ↦ by simp [hr t ht])
  have hB' (a : A) : B' (ofAdd (a : A ⧸ T)) = B (ofAdd a) := by simp [B']
  have hcomp (g : G) : (B'.pairingChar r' g).comp
      (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' T)) = B.pairingChar r g :=
    MonoidHom.ext fun a ↦ by simp [B', r']
  refine ⟨lift_pairingChar_eq_zero_of_mapDomain_mk_eq_zero hB hr, fun h ↦
    eq_zero_of_forall_lift_pairingChar_eq_zero (B := B') (r := r') ?_ fun g ↦ by
      rw [lift_mapDomain, hcomp, h]⟩
  have hsupp (x) (hx : x ∈ (mapDomain (QuotientAddGroup.mk' T) f).coeff.support) :
      ∃ a ∈ f.coeff.support, (a : A ⧸ T) = x := by
    rw [coeff_mapDomain] at hx
    simpa using Finsupp.mapDomain_support hx
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := hsupp x hx
  obtain ⟨a', ha', rfl⟩ := hsupp y hy
  simp only [hB'] at hxy
  refine (QuotientAddGroup.eq_iff_sub_mem).mpr (hf a ha a' ha' ?_)
  rw [ofAdd_sub, map_div, hxy, div_self']

end Quotient

end AddMonoidAlgebra
