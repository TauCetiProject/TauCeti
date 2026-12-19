/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Constancy of a function on right cosets

Let `N` be a subgroup of a group `G`, and let `G` act on a group `A`. Let `u : G → A` be
trivial on `N`. Assume that the value `u g * (g • u h) / u (g * h)` depends only on the cosets
of `g` and `h` modulo `N`. Then `u` is constant on each left coset of `N`. The left coset
of `g` is the set `{g * n | n ∈ N}`, which Mathlib writes as `g • N`.

## Main results

* `TauCeti.apply_mul_eq_apply_of_mem`: the value of `u` at `g * n` equals its value at `g`
  for every `n ∈ N`.

## References

None. The statement and its proof use only the definitions of the group action and of the
quotient by a subgroup.
-/

public section

namespace TauCeti

/-- Let `u : G → A` be trivial on the subgroup `N`. Assume that `u g * (g • u h) / u (g * h)`
equals `c g h` for all `g h : G`, where `c` takes cosets of `N` as arguments. Then `u` takes
the same value at `g` and at `g * n` for every `n ∈ N`. -/
theorem apply_mul_eq_apply_of_mem {G A : Type*} [Group G] [Group A] [MulAction G A]
    {N : Subgroup G} (u : G → A) (c : G ⧸ N → G ⧸ N → A)
    (hu : ∀ n ∈ N, u n = 1)
    (hc : ∀ g h : G, u g * (g • u h) / u (g * h) = c (g : G ⧸ N) (h : G ⧸ N))
    (g n : G) (hn : n ∈ N) : u (g * n) = u g := by
  -- The cosets of `n` and `1` agree, so both defects take the same value `c g 1`.
  have hcos : (n : G ⧸ N) = ((1 : G) : G ⧸ N) := QuotientGroup.eq.mpr (by simpa using hn)
  have e : u g * (g • u n) / u (g * n) = u g * (g • u 1) / u (g * 1) := by
    rw [hc g n, hc g 1, hcos]
  rw [hu n hn, hu 1 N.one_mem, mul_one] at e
  simpa [div_eq_mul_inv] using e

end TauCeti
