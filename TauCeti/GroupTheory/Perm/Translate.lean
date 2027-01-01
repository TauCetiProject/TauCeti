/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Function
public import Mathlib.Order.SetNotation

import Mathlib.Data.Set.Disjoint

/-!
# Translates under a permutation and maps whose fibres are its orbits

Let `e` be a permutation of `X` and let `q : X → Y` be a map, not necessarily surjective, whose
fibres are the orbits of the integer powers of `e`. This file describes `q` on a set `U` by the
translates of `U` under these powers. No structure on `X` or `Y` is used; for the quotient by a
group action, see Mathlib's `MulAction.quotient_preimage_image_eq_union_mul`.

## Main results

* `Equiv.Perm.injOn_of_disjoint_preimage_zpow`: `q` is injective on a set that is disjoint from its
  translates by the nonzero powers. For this the fibres need only lie in the orbits.
* `Equiv.Perm.preimage_eq_iUnion_preimage_zpow`: the preimage of the image of `U` is the union of
  the translates of `U`.
-/

public section

open Set

namespace Equiv.Perm

variable {X Y : Type*} {U : Set X}

/-- A map whose fibres lie in the orbits of a permutation `e` is injective on a set that is disjoint
from its translates by the nonzero powers of `e`. -/
theorem injOn_of_disjoint_preimage_zpow (e : Equiv.Perm X) {q : X → Y}
    (hq : ∀ x y, q x = q y → ∃ n : ℤ, (e ^ n) y = x)
    (hU : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(e ^ k) ⁻¹' U) U) : InjOn q U := by
  intro x hx y hy hxy
  obtain ⟨n, rfl⟩ := hq x y hxy
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (disjoint_left.1 (hU n hn) hx hy).elim

/-- If the fibres of a map `q` are the orbits of a permutation `e` and `V` is the image of `U` under
`q`, then the preimage of `V` is the union of the translates of `U` by the integer powers of `e`. -/
theorem preimage_eq_iUnion_preimage_zpow (e : Equiv.Perm X) {q : X → Y}
    (hq : ∀ x y, q x = q y ↔ ∃ n : ℤ, (e ^ n) y = x) {V : Set Y} (hUV : U ⊆ q ⁻¹' V)
    (hV : V ⊆ q '' U) : q ⁻¹' V = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' U := by
  ext x
  simp only [mem_iUnion, mem_preimage]
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hV hx
    obtain ⟨k, hk⟩ := (hq y x).1 hxy
    exact ⟨k, hk ▸ hy⟩
  · exact (hq _ x).2 ⟨k, rfl⟩ ▸ hUV hk

end Equiv.Perm
