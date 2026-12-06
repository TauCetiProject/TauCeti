/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.LinearMap.End

import Mathlib.Algebra.Group.Units.Hom

/-!
# Extensionality for group homomorphisms on a graded half

Let `W` be a group equipped with a degree homomorphism `deg : W →* Multiplicative ℤ`. Because every
element `w : W` satisfies either `(deg w).toAdd ≤ 0` or `(deg w⁻¹).toAdd ≤ 0`, two monoid
homomorphisms `f g : W →* N` that agree on all elements of nonpositive degree are equal on all of
`W` (`MonoidHom.eq_of_eq_on_nonpos_deg`), and a monoid homomorphism `F : W →* Module.End ℕ D` whose
values are `E`-linear on all elements of nonpositive degree is `E`-linear on all of `W`
(`MonoidHom.map_smul_of_nonpos_deg`).

## Main results

* `MonoidHom.eq_of_eq_on_nonpos_deg`: two monoid homomorphisms from a group `W` agreeing on all
  elements of nonpositive degree are equal.
* `MonoidHom.map_smul_of_nonpos_deg`: a monoid homomorphism `F : W →* Module.End ℕ D` from a group
  `W` whose values are `E`-linear in nonpositive degree is `E`-linear everywhere.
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

/-- If a monoid homomorphism `F : W →* Module.End ℕ D` from a group `W` with degree
`deg : W →* Multiplicative ℤ` is `E`-linear on every element of nonpositive degree, then it is
`E`-linear on all of `W`. -/
theorem MonoidHom.map_smul_of_nonpos_deg {W E D : Type*} [Group W] [Semiring E]
    [AddCommMonoid D] [Module E D] (F : W →* Module.End ℕ D) (deg : W →* Multiplicative ℤ)
    (hnonpos : ∀ w : W, (deg w).toAdd ≤ 0 → ∀ (e : E) (x : D), F w (e • x) = e • F w x)
    (w : W) (e : E) (x : D) : F w (e • x) = e • F w x := by
  rcases le_total (deg w).toAdd 0 with hw | hw
  · exact hnonpos w hw e x
  · have hlin := hnonpos w⁻¹ (by simp [hw]) e (F w x)
    have hinv : F w⁻¹ (F w x) = x := by simp [← mul_apply_eq_comp, ← map_mul]
    rw [hinv] at hlin
    rw [← hlin]
    simp [← mul_apply_eq_comp, ← map_mul]
