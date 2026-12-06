/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

import Mathlib.Algebra.Group.Units.Hom

/-!
# Extensionality for group homomorphisms on a graded half

Let `W` be a group equipped with a degree homomorphism `deg : W →* Multiplicative ℤ`. Because every
element `w : W` satisfies either `(deg w).toAdd ≤ 0` or `(deg w⁻¹).toAdd ≤ 0`, two monoid
homomorphisms `f g : W →* N` that agree on all elements of nonpositive degree are equal on all of
`W` (`MonoidHom.eq_of_eq_on_nonpos_deg`).

## Main results

* `MonoidHom.eq_of_eq_on_nonpos_deg`: two monoid homomorphisms from a group `W` agreeing on all
  elements of nonpositive degree are equal.
-/

public section

/-- If two monoid homomorphisms from a group `W` agree on every element of nonpositive degree with
respect to `deg : W →* Multiplicative ℤ`, then they are equal on all of `W`. -/
theorem MonoidHom.eq_of_eq_on_nonpos_deg {W N : Type*} [Group W] [Monoid N]
    (deg : W →* Multiplicative ℤ) (f g : W →* N)
    (hnonpos : ∀ s : W, (deg s).toAdd ≤ 0 → f s = g s) :
    f = g := by
  ext w
  by_cases hw : (deg w).toAdd ≤ 0
  · exact hnonpos w hw
  · simpa using eq_on_inv f g (hnonpos w⁻¹ (by simp; omega))
