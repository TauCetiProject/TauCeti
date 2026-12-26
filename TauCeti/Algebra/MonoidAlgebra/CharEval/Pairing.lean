/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.Algebra.MonoidAlgebra.MapDomain.Lift
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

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
  let P : Multiplicative A →* G →* S := (MonoidHom.compHom (Units.coeHom S)).comp B
  have hlift (χ : Multiplicative A →* S) (f : AddMonoidAlgebra k A) :
      MonoidAlgebra.lift k S _ χ (toMultiplicative k A f) = lift k S A χ f := by
    simp [MonoidAlgebra.lift_apply', lift_apply', Finsupp.sum_mapDomain_index, add_mul]
  refine (toMultiplicative k A).injective (MonoidAlgebra.eq_of_forall_lift_mul_flip_eq (P := P)
    (r := (Units.coeHom S).comp r) (fun a ↦ (r a).ne_zero) ?_ fun g ↦ ?_)
  · have hsupp {a : Multiplicative A} (ha : a ∈ (toMultiplicative k A f).coeff.support) :
        a.toAdd ∈ f.coeff.support := by
      obtain ⟨a, rfl⟩ := ofAdd.surjective a
      simpa [Finsupp.mapDomain_apply_of_injective ofAdd.injective] using ha
    intro a ha a' ha' haa'
    simp only [map_zero, MonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.coe_empty,
      Set.union_empty, Finset.mem_coe] at ha ha'
    exact toAdd.injective (hB (hsupp ha) (hsupp ha')
      (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun haa' g)))
  · rw [map_zero, map_zero, hlift]
    exact h g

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
