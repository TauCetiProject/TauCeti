/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.Group.Basic

/-!
# Images of saturations under invariant maps, and iterated translations

For a monoid `G` acting on `X`, the saturation of a set `A ⊆ X` is `(univ : Set G) • A`, the union
of the orbits of its points. A map that is invariant under the action is constant on orbits, so it
cannot tell a set from its saturation.

A set stable under right multiplication by `g` is stable under right multiplication by every power
`g ^ n`; additively, a set stable under adding `g` is stable under adding every multiple `n • g`.

## Main results

* `Set.image_univ_smul_of_forall_apply_smul_eq`: the image of the saturation `G • A` under an
  invariant map is the image of `A`.
* `Set.MapsTo.mul_pow`, `Set.MapsTo.add_nsmul`: stability under right multiplication by `g`
  (adding `g`) passes to `g ^ n` (to `n • g`).
-/

public section

open scoped Pointwise

namespace Set

/-- The image of the saturation `G • A` under an invariant map is the image of `A`. -/
theorem image_univ_smul_of_forall_apply_smul_eq {G X Z : Type*} [Monoid G] [MulAction G X]
    {φ : X → Z} (hφ : ∀ (g : G) x, φ (g • x) = φ x) (A : Set X) :
    φ '' ((univ : Set G) • A) = φ '' A := by
  refine subset_antisymm ?_ (image_mono fun a ha ↦ ⟨1, mem_univ _, a, ha, one_smul G a⟩)
  rintro _ ⟨_, ⟨g, -, a, ha, rfl⟩, rfl⟩
  exact ⟨a, ha, (hφ g a).symm⟩

/-- A set stable under right multiplication by `g` is stable under right multiplication by every
power `g ^ n`. -/
@[to_additive /-- A set stable under adding `g` is stable under adding every multiple `n • g`. -/]
theorem MapsTo.mul_pow {M : Type*} [Monoid M] {s : Set M} {g : M} (hs : MapsTo (· * g) s s)
    (n : ℕ) : MapsTo (· * g ^ n) s s := by
  simpa only [mul_right_iterate] using hs.iterate n

end Set
