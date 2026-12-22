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

Let `A` be an additive monoid, `G` a monoid and `R` a commutative domain. A pairing
`B : A × G → Rˣ`, a homomorphism in both variables, and a character `r : A → Rˣ` give for each
`g : G` a character `a ↦ r(a) B(a, g)` of `A` (`MonoidHom.pairingChar`), and so an evaluation
`R[A] → R`. By Dedekind's independence of characters these evaluations detect whether an element of
`R[A]` is zero, if `B` separates the elements of its support
(`AddMonoidAlgebra.eq_zero_of_forall_lift_pairingChar_eq_zero`).

If `A` is an abelian group, and `B` and `r` are trivial on a subgroup `T`, the evaluations factor
through `R[A ⧸ T]`. They then detect whether the image of an element there is zero, if `B` separates
the classes modulo `T` of the elements of its support
(`AddMonoidAlgebra.mapDomain_mk_eq_zero_iff_forall_lift_pairingChar`).
-/

public section

open Multiplicative

namespace MonoidHom

variable {A G R : Type*} [AddMonoid A] [Monoid G] [CommRing R]

/-- The character `a ↦ r(a) B(a, g)` of `A` given by a pairing `B`, a character `r` and a point
`g`. -/
def pairingChar (B : Multiplicative A →* G →* Rˣ) (r : Multiplicative A →* Rˣ) (g : G) :
    Multiplicative A →* R :=
  (Units.coeHom R).comp (r * (MonoidHom.eval g).comp B)

@[simp]
theorem pairingChar_apply (B : Multiplicative A →* G →* Rˣ) (r : Multiplicative A →* Rˣ) (g : G)
    (a : Multiplicative A) : B.pairingChar r g a = r a * B a g := (rfl)

end MonoidHom

namespace AddMonoidAlgebra

section Monoid

variable {A G R : Type*} [AddMonoid A] [Monoid G] [CommRing R] [IsDomain R]
  {B : Multiplicative A →* G →* Rˣ} {r : Multiplicative A →* Rˣ}

/-- **The evaluations through a pairing detect zero**: if `B` separates the elements of the support
of `f`, and `f` vanishes under every character `a ↦ r(a) B(a, g)`, then `f = 0`. -/
theorem eq_zero_of_forall_lift_pairingChar_eq_zero {f : AddMonoidAlgebra R A}
    (hB : Set.InjOn (fun a ↦ B (ofAdd a)) f.coeff.support)
    (h : ∀ g, lift R R A (B.pairingChar r g) f = 0) : f = 0 := by
  have hinj : Function.Injective fun a : f.coeff.support ↦
      (Units.coeHom R).comp (B (ofAdd (a : A))) := fun a b hab ↦
    Subtype.ext <| hB a.property b.property <| MonoidHom.ext fun g ↦
      Units.ext (DFunLike.congr_fun hab g)
  have hli := (linearIndependent_monoidHom G R).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hli
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a ↦ ?_)
  by_contra ha
  have h0 := hli (fun a ↦ f.coeff a * r (ofAdd (a : A))) (funext fun g ↦ ?_)
    ⟨a, Finsupp.mem_support_iff.mpr ha⟩
  · exact ha ((mul_eq_zero_iff_right (r (ofAdd a)).ne_zero).mp h0)
  · have hg := h g
    rw [lift_apply, Finsupp.sum, ← Finset.sum_coe_sort] at hg
    simpa [mul_assoc] using hg

end Monoid

section Quotient

variable {A G R : Type*} [AddCommGroup A] [Monoid G] [CommRing R]
  {B : Multiplicative A →* G →* Rˣ} {r : Multiplicative A →* Rˣ}

/-- A character trivial on `T` evaluates `R[A]` through `R[A ⧸ T]`. -/
private theorem exists_lift_mapDomain_mk (T : AddSubgroup A) (hB : ∀ t ∈ T, B (ofAdd t) = 1)
    (hr : ∀ t ∈ T, r (ofAdd t) = 1) :
    ∃ (B' : Multiplicative (A ⧸ T) →* G →* Rˣ) (r' : Multiplicative (A ⧸ T) →* Rˣ),
      (∀ a : A, B' (ofAdd (a : A ⧸ T)) = B (ofAdd a)) ∧
      ∀ g f, lift R R (A ⧸ T) (B'.pairingChar r' g) (mapDomain (QuotientAddGroup.mk' T) f) =
        lift R R A (B.pairingChar r g) f := by
  let β : A →+ Additive (G →* Rˣ) := MonoidHom.toAdditiveRight B
  let σ : A →+ Additive Rˣ := MonoidHom.toAdditiveRight r
  have hβ : T ≤ β.ker := fun t ht ↦ by
    rw [AddMonoidHom.mem_ker, MonoidHom.coe_toAdditiveRight, Function.comp_apply,
      Function.comp_apply, hB t ht, ofMul_one]
  have hσ : T ≤ σ.ker := fun t ht ↦ by
    rw [AddMonoidHom.mem_ker, MonoidHom.coe_toAdditiveRight, Function.comp_apply,
      Function.comp_apply, hr t ht, ofMul_one]
  let β' : A ⧸ T →+ Additive (G →* Rˣ) :=
    QuotientAddGroup.lift (M := Additive (G →* Rˣ)) T β hβ
  let σ' : A ⧸ T →+ Additive Rˣ := QuotientAddGroup.lift (M := Additive Rˣ) T σ hσ
  let B' : Multiplicative (A ⧸ T) →* G →* Rˣ := AddMonoidHom.toMultiplicativeLeft β'
  let r' : Multiplicative (A ⧸ T) →* Rˣ := AddMonoidHom.toMultiplicativeLeft σ'
  have hB' (a : A) : B' (ofAdd (a : A ⧸ T)) = B (ofAdd a) := by
    rw [AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, QuotientAddGroup.lift_mk,
      MonoidHom.coe_toAdditiveRight, Function.comp_apply, Function.comp_apply, toMul_ofMul]
  have hr' (a : A) : r' (ofAdd (a : A ⧸ T)) = r (ofAdd a) := by
    rw [AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, QuotientAddGroup.lift_mk,
      MonoidHom.coe_toAdditiveRight, Function.comp_apply, Function.comp_apply, toMul_ofMul]
  refine ⟨B', r', hB', fun g f ↦ ?_⟩
  have h : (B'.pairingChar r' g).comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' T)) =
      B.pairingChar r g := MonoidHom.ext fun a ↦ by
    rw [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, QuotientAddGroup.mk'_apply,
      MonoidHom.pairingChar_apply, MonoidHom.pairingChar_apply, hB', hr', ofAdd_toAdd]
  rw [lift_mapDomain, h]

/-- If `B` and `r` are trivial on `T`, then every character `a ↦ r(a) B(a, g)` vanishes on the
elements whose image in `R[A ⧸ T]` is zero. -/
theorem lift_pairingChar_eq_zero_of_mapDomain_mk_eq_zero {T : AddSubgroup A}
    (hB : ∀ t ∈ T, B (ofAdd t) = 1) (hr : ∀ t ∈ T, r (ofAdd t) = 1) {f : AddMonoidAlgebra R A}
    (h : mapDomain (QuotientAddGroup.mk' T) f = 0) (g : G) :
    lift R R A (B.pairingChar r g) f = 0 := by
  obtain ⟨B', r', -, h'⟩ := exists_lift_mapDomain_mk (B := B) (r := r) T hB hr
  rw [← h', h, map_zero]

/-- **The evaluations through a pairing detect zero modulo a subgroup.** Let `B` and `r` be trivial
on `T`, and let `B` separate the classes modulo `T` of the elements of the support of `f`. Then the
image of `f` in `R[A ⧸ T]` is zero exactly when `f` vanishes under every character
`a ↦ r(a) B(a, g)`. -/
theorem mapDomain_mk_eq_zero_iff_forall_lift_pairingChar [IsDomain R] {T : AddSubgroup A}
    (hB : ∀ t ∈ T, B (ofAdd t) = 1) (hr : ∀ t ∈ T, r (ofAdd t) = 1) {f : AddMonoidAlgebra R A}
    (hf : ∀ a ∈ f.coeff.support, ∀ a' ∈ f.coeff.support,
      B (ofAdd (a - a')) = 1 → a - a' ∈ T) :
    mapDomain (QuotientAddGroup.mk' T) f = 0 ↔ ∀ g, lift R R A (B.pairingChar r g) f = 0 := by
  classical
  obtain ⟨B', r', hB', h'⟩ := exists_lift_mapDomain_mk (B := B) (r := r) T hB hr
  refine ⟨lift_pairingChar_eq_zero_of_mapDomain_mk_eq_zero hB hr, fun h ↦
    eq_zero_of_forall_lift_pairingChar_eq_zero (B := B') (r := r') ?_ fun g ↦ by rw [h', h]⟩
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
