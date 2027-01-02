/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Torsors under a discrete monoid on a site

Let a monoid `H` act on the right on an object `X` of a site `(C, J)`, by a homomorphism
`ρ : H →* End (op X)`. We write `x ↦ x h` for the endomorphism `(ρ h).asHom.unop` of `X`. This file
states when an invariant morphism `p : X ⟶ Y` is a torsor under `H`. The condition is stated for
points `T ⟶ X`, so it needs neither pullbacks nor coproducts in `C`.

The morphism `p` is a *pseudo-torsor* if two points with the same image in `Y` differ locally by an
element of `H`, and different elements of `H` act differently on every point of a nonempty `T`. Here
`T` counts as empty if it is covered by the empty family. A *torsor* is a pseudo-torsor which is a
covering.

Torsors under a sheaf of groups, as sheaves with an action, are `CategoryTheory.Sheaf.Torsor`.

## Main definitions and results

* `MonoidHom.translateSieve`: the sieve on which two points of `X` differ by an element of `H`.
* `CategoryTheory.GrothendieckTopology.IsDiscretePseudoTorsor` and
  `CategoryTheory.GrothendieckTopology.IsDiscreteTorsor`: the conditions, written
  `J.IsDiscretePseudoTorsor ρ p` and `J.IsDiscreteTorsor ρ p`.
* `CategoryTheory.GrothendieckTopology.IsDiscretePseudoTorsor.of_bot_mem_of_fixed_by_ne_one`: a
  criterion for groups in terms of stabilisers.

## References

* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §4.4.
-/

public section

universe u v w

open CategoryTheory Opposite

variable {C : Type u} [Category.{v} C] {H : Type w} [Monoid H] {X Y : C}

/-- For two points `a b : T ⟶ X`, the sieve of the `g : T' ⟶ T` after which `b = a h` for some
element `h` of `H`. -/
def MonoidHom.translateSieve (ρ : H →* End (op X)) {T : C} (a b : T ⟶ X) : Sieve T where
  arrows _ g := ∃ h, (g ≫ a) ≫ (ρ h).asHom.unop = g ≫ b
  downward_closed := by
    rintro _ _ g ⟨h, hg⟩ k
    exact ⟨h, by simp only [Category.assoc] at hg ⊢; rw [hg]⟩

@[simp]
lemma MonoidHom.translateSieve_apply (ρ : H →* End (op X)) {T T' : C} (a b : T ⟶ X)
    (g : T' ⟶ T) :
    ρ.translateSieve a b g ↔ ∃ h, (g ≫ a) ≫ (ρ h).asHom.unop = g ≫ b :=
  .rfl

/-- The sieve on which two points of `X` differ by an element of `H` is compatible with restriction
along `g : T' ⟶ T`. -/
@[simp]
lemma MonoidHom.pullback_translateSieve (ρ : H →* End (op X)) {T T' : C} (a b : T ⟶ X)
    (g : T' ⟶ T) :
    (ρ.translateSieve a b).pullback g = ρ.translateSieve (g ≫ a) (g ≫ b) := by
  ext
  simp

/-- A point of `X` differs from itself everywhere by an element of `H`, the unit. -/
@[simp]
lemma MonoidHom.translateSieve_self (ρ : H →* End (op X)) {T : C} (a : T ⟶ X) :
    ρ.translateSieve a a = ⊤ :=
  top_le_iff.1 fun _ _ _ ↦ (ρ.translateSieve_apply _ _ _).2 ⟨1, by simp⟩

/-- If `b` and `a` differ by an element of `H` after `g`, and so do `c` and `b`, then so do `c` and
`a`. -/
lemma MonoidHom.translateSieve_inf_le (ρ : H →* End (op X)) {T : C} (a b c : T ⟶ X) :
    ρ.translateSieve a b ⊓ ρ.translateSieve b c ≤ ρ.translateSieve a c := by
  rintro _ g ⟨⟨h, hg⟩, h', hg'⟩
  exact ⟨h * h', by simpa using (congrArg (· ≫ (ρ h').asHom.unop) hg).trans hg'⟩

namespace CategoryTheory.GrothendieckTopology

/-- The morphism `p : X ⟶ Y` is a *pseudo-torsor* under the constant monoid `H`, which acts on the
right on `X` by `ρ`: it is invariant, two points of `X` with the same image in `Y` differ locally by
an element of `H`, and this element is unique unless the points are defined on an object covered by
the empty family. -/
structure IsDiscretePseudoTorsor (J : GrothendieckTopology C) (ρ : H →* End (op X)) (p : X ⟶ Y) :
    Prop where
  /-- The morphism `p` is invariant. -/
  comp_eq (h : H) : (ρ h).asHom.unop ≫ p = p
  /-- Two points of `X` with the same image in `Y` differ locally by an element of `H`. -/
  translateSieve_mem {T : C} {a b : T ⟶ X} (hab : a ≫ p = b ≫ p) : ρ.translateSieve a b ∈ J T
  /-- If two elements of `H` have the same value at a point `T ⟶ X`, then they are equal or `T` is
  covered by the empty family. -/
  bot_mem_of_ne_of_translate_eq {T : C} (a : T ⟶ X) {h h' : H} (hne : h ≠ h')
    (e : a ≫ (ρ h).asHom.unop = a ≫ (ρ h').asHom.unop) : ⊥ ∈ J T

/-- The morphism `p : X ⟶ Y` is a *torsor* under the constant monoid `H`, which acts on the right on
`X` by `ρ`: it is a pseudo-torsor and a covering.

The definition makes sense for a monoid, and stacks satisfy descent along a torsor in this
generality. Only the criterion
`CategoryTheory.GrothendieckTopology.IsDiscretePseudoTorsor.of_bot_mem_of_fixed_by_ne_one` uses
inverses. -/
structure IsDiscreteTorsor (J : GrothendieckTopology C) (ρ : H →* End (op X)) (p : X ⟶ Y) : Prop
    extends IsDiscretePseudoTorsor J ρ p where
  /-- The morphism `p` is a covering. -/
  ofArrows_mem : Sieve.ofArrows (fun _ : PUnit.{1} ↦ X) (fun _ ↦ p) ∈ J Y

/-- For a group it suffices for the uniqueness in `IsDiscretePseudoTorsor` that an element `h ≠ 1`
fixes no point `T ⟶ X`, unless `T` is covered by the empty family. -/
lemma IsDiscretePseudoTorsor.of_bot_mem_of_fixed_by_ne_one {G : Type w} [Group G]
    {ρ : G →* End (op X)} {p : X ⟶ Y} {J : GrothendieckTopology C}
    (comp_eq : ∀ h, (ρ h).asHom.unop ≫ p = p)
    (translateSieve_mem : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → ρ.translateSieve a b ∈ J T)
    (bot_mem : ∀ {T : C} (a : T ⟶ X) {h : G}, h ≠ 1 → a ≫ (ρ h).asHom.unop = a → ⊥ ∈ J T) :
    IsDiscretePseudoTorsor J ρ p where
  comp_eq := comp_eq
  translateSieve_mem := translateSieve_mem
  bot_mem_of_ne_of_translate_eq a h h' hne e := by
    refine bot_mem a (h := h * h'⁻¹) (fun hh ↦ hne (mul_inv_eq_one.1 hh)) ?_
    have key : (ρ (h * h'⁻¹)).asHom.unop = (ρ h).asHom.unop ≫ (ρ h'⁻¹).asHom.unop := by simp
    rw [key, reassoc_of% e, ← unop_comp, ← End.mul_asHom, ← map_mul, mul_inv_cancel]
    simp

end CategoryTheory.GrothendieckTopology
