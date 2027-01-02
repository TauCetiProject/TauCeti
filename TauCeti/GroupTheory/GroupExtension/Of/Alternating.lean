/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The alternating pairing of a `2`-cocycle

A `2`-cocycle `c` of a commutative monoid `A`, for the trivial action on an abelian group `D`, has
an alternating pairing `(x, y) ↦ c (x, y) - c (y, x)`. When `A` is a group, this is the commutator
pairing of the extension of `A` by `D` that `c` builds. It vanishes exactly when `c` is symmetric,
the case treated in `TauCeti.GroupTheory.GroupExtension.Of.Symmetric`.

## Main definitions

* `TauCeti.alternatingPairingOfCocycle`: the alternating pairing of a `2`-cocycle of a commutative
  monoid, with trivial action.
-/

public section

namespace TauCeti

variable {A D : Type*} [CommMonoid A] [AddCommGroup D]

/-- The alternating pairing `(x, y) ↦ c (x, y) - c (y, x)` of a `2`-cocycle `c` of a commutative
monoid with trivial action, written multiplicatively. -/
def alternatingPairingOfCocycle (c : A → A → D)
    (hcoc : ∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z) : A →* A →* Multiplicative D :=
  have hright (x y z : A) : c x (y * z) - c (y * z) x = c x y - c y x + (c x z - c z x) := by
    have h₁ := hcoc x y z
    have h₂ := hcoc y z x
    have h₃ := hcoc y x z
    rw [mul_comm z x] at h₂
    rw [mul_comm y x] at h₃
    linear_combination (norm := abel) h₃ - h₁ - h₂
  .mk' (fun x ↦ .mk' (fun y ↦ .ofAdd (c x y - c y x)) fun y z ↦ by
      rw [hright, ofAdd_add])
    fun x y ↦ MonoidHom.ext fun z ↦ Multiplicative.toAdd.injective <| by
      have h := hright z x y
      simp only [MonoidHom.mk'_apply, mul_apply, toAdd_mul, toAdd_ofAdd]
      linear_combination (norm := abel) -h

/-- The value of the alternating pairing of a `2`-cocycle. -/
@[simp]
theorem alternatingPairingOfCocycle_apply (c : A → A → D)
    (hcoc : ∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z) (x y : A) :
    alternatingPairingOfCocycle c hcoc x y = .ofAdd (c x y - c y x) :=
  (rfl)

/-- The alternating pairing of a `2`-cocycle is trivial on the diagonal. -/
theorem alternatingPairingOfCocycle_self (c : A → A → D)
    (hcoc : ∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z) (x : A) :
    alternatingPairingOfCocycle c hcoc x x = 1 := by
  rw [alternatingPairingOfCocycle_apply, sub_self, ofAdd_zero]

end TauCeti
