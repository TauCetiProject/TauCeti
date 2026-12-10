/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Inverting a double coset

Inversion is an anti-automorphism of a group, so it carries the double coset `Γ₁ g Γ₂` to
`Γ₂ g⁻¹ Γ₁`: the flanking subgroups are exchanged and the element is inverted. This file records
that, as a set identity, in membership form, and as a bijection between the double coset spaces.

Exchanging the flanking subgroups is what makes inversion useful for comparing the two sides of a
double coset: it turns a right-coset decomposition into a left-coset one, which is how a count
indexed by right cosets is matched with one indexed by left cosets.

## Main definitions

* `DoubleCoset.quotientInvEquiv`: the bijection `Γ₁ \ G / Γ₂ ≃ Γ₂ \ G / Γ₁`,
  `Γ₁ g Γ₂ ↦ Γ₂ g⁻¹ Γ₁`, induced by inversion.

## Main results

* `DoubleCoset.doubleCoset_inv`: as sets, `(Γ₁ g Γ₂)⁻¹ = Γ₂ g⁻¹ Γ₁`.
* `DoubleCoset.inv_mem_doubleCoset_inv_iff`: its membership form.
* `DoubleCoset.indicator_doubleCoset_star_inv`: the conjugate-inversion of the indicator
  function of `Γ₁ g Γ₂`, valued in a star semiring, is the indicator function of `Γ₂ g⁻¹ Γ₁`.
-/

public section

open Subgroup

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- **Inverting a double coset exchanges its flanking subgroups.** As sets,
`(Γ₁ g Γ₂)⁻¹ = Γ₂ g⁻¹ Γ₁`. -/
@[simp]
lemma doubleCoset_inv (Γ₁ Γ₂ : Subgroup G) (g : G) :
    (doubleCoset g (Γ₁ : Set G) Γ₂)⁻¹ = doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁ := by
  rw [doubleCoset, doubleCoset, mul_inv_rev, mul_inv_rev, Set.inv_singleton, inv_coe_set,
    inv_coe_set, ← mul_assoc]

/-- **Inverting a double coset exchanges its flanking subgroups**: `x ∈ Γ₁ g Γ₂` if and only if
`x⁻¹ ∈ Γ₂ g⁻¹ Γ₁`. The membership form of `doubleCoset_inv`.

Not `@[simp]`, unlike `doubleCoset_inv`: `mem_doubleCoset_iff_mk_mem_orbit` already rewrites
membership in a double coset to membership in a `MulAction.orbit`, so this left-hand side is not
in simp normal form and `simpNF` rejects it. Apply it by name. -/
lemma inv_mem_doubleCoset_inv_iff {Γ₁ Γ₂ : Subgroup G} {g x : G} :
    x⁻¹ ∈ doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁ ↔ x ∈ doubleCoset g (Γ₁ : Set G) Γ₂ := by
  rw [← doubleCoset_inv, Set.mem_inv, inv_inv]

/-- The conjugate-inversion of the indicator function of a double coset `Γ₁ g Γ₂`, valued in a
star semiring `A`, is the indicator function of the double coset `Γ₂ g⁻¹ Γ₁`: inversion exchanges
the flanking subgroups. -/
theorem indicator_doubleCoset_star_inv {A : Type*} [Semiring A] [StarRing A]
    (Γ₁ Γ₂ : Subgroup G) (g : G) :
    (fun x ↦ star ((doubleCoset g (Γ₁ : Set G) Γ₂).indicator (1 : G → A) x⁻¹)) =
      (doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁).indicator (1 : G → A) := by
  classical
  funext x
  have hmem : x⁻¹ ∈ doubleCoset g (Γ₁ : Set G) Γ₂ ↔
      x ∈ doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁ := by
    have h := inv_mem_doubleCoset_inv_iff (Γ₁ := Γ₂) (Γ₂ := Γ₁) (g := g⁻¹) (x := x)
    simpa using h
  by_cases hx : x ∈ doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁
  · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
    simp
  · rw [Set.indicator_of_notMem (fun h ↦ hx (hmem.1 h)), Set.indicator_of_notMem hx]
    simp

/-- **Inversion exchanges the two double coset spaces.** The double cosets `Γ₁ \ G / Γ₂`
correspond to the double cosets `Γ₂ \ G / Γ₁` by `Γ₁ g Γ₂ ↦ Γ₂ g⁻¹ Γ₁`. -/
def quotientInvEquiv (Γ₁ Γ₂ : Subgroup G) :
    Quotient (Γ₁ : Set G) Γ₂ ≃ Quotient (Γ₂ : Set G) Γ₁ :=
  _root_.Quotient.congr (Equiv.inv G) fun a b => by
    simp only [Equiv.inv_apply, rel_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y⁻¹, inv_mem hy, x⁻¹, inv_mem hx, by simp [mul_assoc]⟩
    · rintro ⟨x, hx, y, hy, h⟩
      refine ⟨y⁻¹, inv_mem hy, x⁻¹, inv_mem hx, ?_⟩
      rw [← inv_inv b, h]
      simp [mul_assoc]

/-- Inversion sends the double coset `Γ₁ g Γ₂` to `Γ₂ g⁻¹ Γ₁`. -/
@[simp]
theorem quotientInvEquiv_mk (Γ₁ Γ₂ : Subgroup G) (g : G) :
    quotientInvEquiv Γ₁ Γ₂ (mk Γ₁ Γ₂ g) = mk Γ₂ Γ₁ g⁻¹ :=
  -- `Quotient.congr` applies the underlying equivalence to a representative.
  (rfl)

end DoubleCoset
