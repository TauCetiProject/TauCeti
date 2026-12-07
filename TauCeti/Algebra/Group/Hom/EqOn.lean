/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Set.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int

/-!
# Equality of monoid homomorphisms from subsets closed under taking either `w` or `w⁻¹`

If a subset `S` of a group `W` contains either `w` or `w⁻¹` for every `w : W`, then two monoid
homomorphisms `f, g : W →* M` that agree on `S` are equal on all of `W`. In particular, for any
degree homomorphism `deg : W →* Multiplicative ℤ`, two monoid homomorphisms out of `W` that agree
on all elements of nonpositive degree (`Multiplicative.toAdd (deg s) ≤ 0`) are equal on all of `W`.

## Main results

* `MonoidHom.eq_of_eqOn_of_forall_mem_or_inv_mem`: two monoid homomorphisms from a group `W` that
  agree on a subset `S ⊆ W` containing `w` or `w⁻¹` for every `w : W` are equal.
* `MonoidHom.eq_of_eqOn_toAdd_nonpos`: two monoid homomorphisms from a group `W` equipped with
  `deg : W →* Multiplicative ℤ` that agree whenever `Multiplicative.toAdd (deg s) ≤ 0` are equal.
-/

public section

namespace MonoidHom

/-- Two monoid homomorphisms from a group `W` that agree on a subset `S ⊆ W` containing `w` or
`w⁻¹` for every `w : W` are equal. -/
@[to_additive /-- Two additive monoid homomorphisms from an additive group `W` that agree on a
subset `S ⊆ W` containing `w` or `-w` for every `w : W` are equal. -/]
theorem eq_of_eqOn_of_forall_mem_or_inv_mem {W M : Type*} [Group W] [Monoid M]
    {S : Set W} (hS : ∀ w : W, w ∈ S ∨ w⁻¹ ∈ S) {f g : W →* M}
    (h : ∀ s ∈ S, f s = g s) : f = g := by
  ext w
  rcases hS w with hw | hw
  · exact h w hw
  · simpa using eq_on_inv f g (h w⁻¹ hw)

/-- Two monoid homomorphisms from a group `W` equipped with `deg : W →* Multiplicative ℤ` that
agree on all `s : W` with `Multiplicative.toAdd (deg s) ≤ 0` are equal on all of `W`. -/
theorem eq_of_eqOn_toAdd_nonpos {W M : Type*} [Group W] [Monoid M]
    (deg : W →* Multiplicative ℤ) {f g : W →* M}
    (h : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → f s = g s) : f = g :=
  eq_of_eqOn_of_forall_mem_or_inv_mem (S := {s | Multiplicative.toAdd (deg s) ≤ 0}) (fun w ↦ by
    simp only [Set.mem_ofPred_eq, map_inv, toAdd_inv, Left.neg_nonpos_iff]
    exact le_total _ 0) h

end MonoidHom
