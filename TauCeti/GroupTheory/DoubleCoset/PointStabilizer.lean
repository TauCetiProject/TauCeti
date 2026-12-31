/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Identity
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# The double cosets of a point stabilizer in a doubly transitive action

Let `G` act on `X` and let `H` be the stabilizer of `x₀ : X`. The identity double coset consists
of the elements fixing `x₀`, by `TauCeti.doubleCosetMk_eq_mk_one_iff_mem` and
`MulAction.mem_stabilizer_iff`. If the action is doubly transitive, all other images of `x₀`
lie in one `H`-orbit, so the elements moving `x₀` form a single double coset when `X` has at
least two points. Neither `G` nor `X` needs to be finite.

## Main statements

* `TauCeti.doubleCoset_rel_stabilizer_of_ne_of_ne`: any two elements moving `x₀` lie in the
  same double coset.
* `TauCeti.card_doubleCosetQuotient_stabilizer`: if `X` is nontrivial, `H \ G / H` has size two.
-/

public section

open MulAction

namespace TauCeti

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]
  [h₂ : IsMultiplyPretransitive G X 2] (x₀ : X)

/-- In a doubly transitive action, two elements moving `x₀` lie in the same double coset of
its stabilizer: an element fixing `x₀` carries one image of `x₀` to the other. -/
theorem doubleCoset_rel_stabilizer_of_ne_of_ne {σ τ : G} (hσ : σ • x₀ ≠ x₀)
    (hτ : τ • x₀ ≠ x₀) :
    DoubleCoset.setoid (stabilizer G x₀ : Set G) (stabilizer G x₀) σ τ := by
  obtain ⟨g, hg, hx⟩ := is_two_pretransitive_iff.mp h₂ hτ hσ
  rw [← DoubleCoset.eq'', doubleCosetMk_eq_mk_iff_mem,
    ← orbitRel_smul_iff_mem_doubleCoset_stabilizer, orbitRel_apply, mem_orbit_iff]
  exact ⟨⟨g, mem_stabilizer_iff.mpr hx⟩, hg⟩

variable (G) in
/-- A point stabilizer in a doubly transitive action on at least two points has exactly two
double cosets, distinguished by whether their elements fix the point. -/
theorem card_doubleCosetQuotient_stabilizer [Nontrivial X] :
    Nat.card (DoubleCoset.Quotient (stabilizer G x₀ : Set G) (stabilizer G x₀)) = 2 := by
  obtain ⟨y, hy⟩ := exists_ne x₀
  obtain ⟨τ, rfl, -⟩ := is_two_pretransitive_iff.mp h₂ hy.symm hy
  rw [Nat.card_eq_two_iff' (DoubleCoset.mk _ _ 1)]
  refine ⟨DoubleCoset.mk _ _ τ, by simpa using hy, fun q hq ↦ ?_⟩
  rw [← DoubleCoset.out_eq' q] at hq ⊢
  rw [Ne, doubleCosetMk_eq_mk_one_iff_mem, mem_stabilizer_iff] at hq
  exact DoubleCoset.eq''.mpr (doubleCoset_rel_stabilizer_of_ne_of_ne x₀ hq hy)

end TauCeti
