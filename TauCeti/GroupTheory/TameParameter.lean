/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Group.Conj
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic

/-!
# Homomorphisms from the tame group to a group

Let `q` be a natural number. The tame group has a Frobenius element `F` and an inertia element `τ`
with the one relation `F * τ * F⁻¹ = τ ^ q`. A homomorphism to a group `H` is a pair of elements
of `H` with this relation. For a given image `x` of `τ`, the possible images of `F` form a torsor
under the centralizer of `x`, if there is one.

This file proves that the homomorphisms are in bijection with the pairs of a conjugacy class `C` of
`H` with `C ^ q = C` and an element of `H`. In particular, for a finite group `H` their number is
the order of `H` times the number of such classes. This is the version for points of the bound
`dim H` for the dimension of the scheme of homomorphisms: each stable class of inertia images
contributes one copy of `H`.

The proof uses a version of Burnside's lemma for an equivariant map `p : X → X` of a `G`-set: the
pairs `(x, g)` with `g • x = p x` are in bijection with the pairs of an orbit that `p` maps to
itself and an element of `G`. Here `G = H` acts on `X = H` by conjugation, and `p` is the `q`-th
power. For the identity map the statement is Burnside's lemma, which Mathlib has.

## Main declarations

* `MulActionHom.orbitMap`: the map on orbits of an equivariant map.
* `MulActionHom.stabilizerEquivTransporter`: the elements that carry `x` to `y` form a torsor under
  the stabilizer of `x`.
* `MulActionHom.transporterPairsEquiv`: Burnside's lemma for an equivariant map.
* `TauCeti.TameParameter.homEquiv`: homomorphisms are pairs with the tame relation.
* `TauCeti.TameParameter.homEquivConjClasses`: the bijection with classes and elements.
* `TauCeti.TameParameter.card_monoidHom`: the number of homomorphisms to a finite group.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

namespace MulActionHom

open MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- The map on orbits of an equivariant map. -/
def orbitMap (p : X →[G] X) : orbitRel.Quotient G X → orbitRel.Quotient G X :=
  Quotient.map p fun _ y ⟨g, hg⟩ ↦ ⟨g, by rw [← hg]; exact (map_smul p g y).symm⟩

@[simp]
theorem orbitMap_mk (p : X →[G] X) (x : X) :
    p.orbitMap (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G X) (p x) :=
  (rfl)

theorem orbitMap_mk_eq_iff (p : X →[G] X) (x : X) :
    p.orbitMap (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G X) x ↔
      ∃ g : G, g • x = p x := by
  rw [orbitMap_mk, Quotient.eq]
  exact Iff.rfl

/-- The points that an equivariant map moves inside their orbit. -/
private def movedInOrbit (p : X →[G] X) : SubMulAction G X where
  carrier := {x | ∃ g : G, g • x = p x}
  smul_mem' h x := by
    rintro ⟨g, hg⟩
    exact ⟨h * g * h⁻¹, by rw [map_smul, ← hg]; simp [mul_smul]⟩

/-- **The elements that carry `x` to a point `y` form a torsor under the stabilizer of `x`.** -/
def stabilizerEquivTransporter {x y : X} {g₀ : G} (h : g₀ • x = y) :
    stabilizer G x ≃ {g : G // g • x = y} where
  toFun u := ⟨g₀ * u, by rw [mul_smul, u.property, h]⟩
  invFun g := ⟨g₀⁻¹ * g, by
    rw [mem_stabilizer_iff, mul_smul, g.property, ← h, inv_smul_smul]⟩
  left_inv u := by simp
  right_inv g := by simp

private noncomputable def orbitsEquiv (p : X →[G] X) :
    orbitRel.Quotient G (movedInOrbit p) ≃ {ω : orbitRel.Quotient G X // p.orbitMap ω = ω} :=
  .ofBijective
    (Quotient.lift (fun x ↦ ⟨Quotient.mk (orbitRel G X) x, (p.orbitMap_mk_eq_iff _).mpr x.property⟩)
      fun x y ⟨g, hg⟩ ↦ Subtype.ext (Quotient.sound ⟨g, congrArg Subtype.val hg⟩)) <| by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
      exact Quotient.sound ⟨g, Subtype.ext hg⟩
    · rintro ⟨⟨x⟩, hx⟩
      exact ⟨Quotient.mk _ ⟨x, (p.orbitMap_mk_eq_iff x).mp hx⟩, rfl⟩

/-- **Burnside's lemma for an equivariant map.** Let `p` be an equivariant map from a `G`-set `X` to
itself. The pairs `(x, g)` with `g • x = p x` are in bijection with the pairs of an orbit that `p`
maps to itself and an element of `G`. For the identity map this is Burnside's lemma. -/
noncomputable def transporterPairsEquiv (p : X →[G] X) :
    {z : X × G // z.2 • z.1 = p z.1} ≃ {ω : orbitRel.Quotient G X // p.orbitMap ω = ω} × G :=
  calc
    {z : X × G // z.2 • z.1 = p z.1}
      ≃ Σ x : movedInOrbit p, {g : G // g • (x : X) = p x} :=
        { toFun z := ⟨⟨z.val.1, z.val.2, z.property⟩, z.val.2, z.property⟩
          invFun z := ⟨(z.1, z.2), z.2.property⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    _ ≃ Σ x : movedInOrbit p, stabilizer G x :=
        Equiv.sigmaCongrRight fun x ↦ (stabilizerEquivTransporter x.property.choose_spec).symm.trans
          (Equiv.subtypeEquivRight fun g ↦ by simp [mem_stabilizer_iff, Subtype.ext_iff])
    _ ≃ Σ g : G, fixedBy (movedInOrbit p) g :=
        { toFun z := ⟨z.2, z.1, z.2.property⟩
          invFun z := ⟨z.2, z.1, z.2.property⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    _ ≃ orbitRel.Quotient G (movedInOrbit p) × G := sigmaFixedByEquivOrbitsProdGroup G _
    _ ≃ {ω : orbitRel.Quotient G X // p.orbitMap ω = ω} × G :=
        (orbitsEquiv p).prodCongr (Equiv.refl G)

/-- The number of pairs `(x, g)` with `g • x = p x`. -/
theorem card_transporterPairs (p : X →[G] X) :
    Nat.card {z : X × G // z.2 • z.1 = p z.1} =
      Nat.card {ω : orbitRel.Quotient G X // p.orbitMap ω = ω} * Nat.card G := by
  rw [Nat.card_congr p.transporterPairsEquiv, Nat.card_prod]

end MulActionHom

namespace TauCeti.TameParameter

open GraphOfGroups

variable (H : Type*) [Group H] (q : ℕ)

/-- The power map of a group is equivariant for conjugation. -/
def powHom : H →[ConjAct H] H where
  toFun x := x ^ q
  map_smul' g x := (smul_pow' g x q).symm

/-- Homomorphisms from the tame group with the relation `F * τ * F⁻¹ = τ ^ q` are pairs `(τ, F)`
with this relation. -/
def homEquiv : (PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* H) ≃
    {z : H × ConjAct H // z.2 • z.1 = powHom H q z.1} where
  toFun f := ⟨(f (.of false), ConjAct.toConjAct (f (.of true))), by
    have h := congrArg f (baumslagSolitarRelator_relation (q : ℤ) 1)
    rw [zpow_one, zpow_natCast, map_mul, map_mul, map_inv, map_pow] at h
    exact h⟩
  invFun z := PresentedGroup.toGroup (f := fun x ↦ cond x (ConjAct.ofConjAct z.val.2) z.val.1) (by
    rintro _ rfl
    rw [lift_baumslagSolitarRelator, zpow_one, zpow_natCast, mul_inv_eq_one]
    exact z.property)
  left_inv f := PresentedGroup.ext fun x ↦ by cases x <;> simp
  right_inv z := by ext <;> simp

/-- The orbits of the conjugation action that the power map fixes are the conjugacy classes `C` with
`C ^ q = C`. -/
def fixedOrbitsEquiv :
    {ω : MulAction.orbitRel.Quotient (ConjAct H) H // (powHom H q).orbitMap ω = ω} ≃
      {C : ConjClasses H // C ^ q = C} :=
  (Quotient.congr (Equiv.refl H) fun a b ↦ by
    rw [ConjAct.orbitRel_conjAct]
    exact Iff.rfl).subtypeEquiv fun ω ↦ by
    induction ω using Quotient.inductionOn with
    | h x =>
      change (powHom H q).orbitMap (Quotient.mk _ x) = Quotient.mk _ x ↔
        ConjClasses.mk x ^ q = ConjClasses.mk x
      rw [MulActionHom.orbitMap_mk_eq_iff, ConjClasses.mk_pow, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_comm, isConj_iff]
      exact Iff.rfl

/-- **The tame parameters with values in a group.** They are in bijection with the pairs of a
conjugacy class that is equal to its `q`-th power and an element of the group. -/
noncomputable def homEquivConjClasses :
    (PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* H) ≃
      {C : ConjClasses H // C ^ q = C} × H :=
  (homEquiv H q).trans ((powHom H q).transporterPairsEquiv.trans
    ((fixedOrbitsEquiv H q).prodCongr ConjAct.ofConjAct.toEquiv))

/-- **The number of tame parameters with values in a finite group.** -/
theorem card_monoidHom : Nat.card (PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* H) =
    Nat.card {C : ConjClasses H // C ^ q = C} * Nat.card H := by
  rw [Nat.card_congr (homEquivConjClasses H q), Nat.card_prod]

end TauCeti.TameParameter
