/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Set.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Order.Group.Defs

/-!
# Equality of monoid homomorphisms from subsets closed under taking either `w` or `w⁻¹`

If a subset `S` of a group `W` contains either `w` or `w⁻¹` for every `w : W`, then two monoid
homomorphisms `f, g : W →* M` that agree on `S` are equal on all of `W`. In particular, for any
homomorphism `deg : W →* Γ` into a left-invariant totally preordered group `Γ`, two monoid
homomorphisms out of `W` that agree on all elements with `deg s ≤ 1` are equal on all of `W`.

## Main results

* `MonoidHom.eq_of_eqOn_of_forall_mem_or_inv_mem`: two monoid homomorphisms from a group `W` that
  agree on a subset `S ⊆ W` containing `w` or `w⁻¹` for every `w : W` are equal.
* `MonoidHom.eq_of_eqOn_le_one`: two monoid homomorphisms from a group `W` with `deg : W →* Γ`
  into a left-invariant totally preordered group `Γ` that agree whenever `deg s ≤ 1` are equal.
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

/-- Two monoid homomorphisms from a group `W` with a homomorphism `deg : W →* Γ` into a totally
preordered group `Γ` with monotone left translations are equal if they agree on all `s : W`
with `deg s ≤ 1`. -/
@[to_additive /-- Two additive monoid homomorphisms from an additive group `W` with a homomorphism
`deg : W →+ Γ` into a totally preordered additive group `Γ` with monotone left translations
are equal if they agree on all `s : W` with `deg s ≤ 0`. -/]
theorem eq_of_eqOn_le_one {W M Γ : Type*} [Group W] [Monoid M] [Group Γ] [Preorder Γ]
    [Std.Total (α := Γ) (· ≤ ·)] [MulLeftMono Γ] (deg : W →* Γ) {f g : W →* M}
    (h : ∀ s : W, deg s ≤ 1 → f s = g s) : f = g :=
  eq_of_eqOn_of_forall_mem_or_inv_mem (S := {s | deg s ≤ 1}) (fun w ↦ by
    simp only [Set.mem_ofPred_eq, map_inv]
    rcases total_of (· ≤ ·) (deg w) 1 with hw | hw
    · exact .inl hw
    · exact .inr (by simpa using mul_le_mul_right hw (deg w)⁻¹)) h

end MonoidHom
