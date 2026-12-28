/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The saturation of a subset of a monoid

For a subset `J` of a monoid `M`, the saturation `J^sat` (`Set.powSaturation`) is the set of `m`
such that `m ^ c ∈ J ^ c` for some `c ≠ 0`, where `J ^ c` is the pointwise `c`-fold product. Its
additive version `Set.nsmulSaturation` is the set of `m` such that `c • m` is a sum of `c` elements
of `J` for some `c ≠ 0`. A set is saturated when it equals its saturation; since every set lies in
its saturation (`Set.subset_powSaturation`), this means `J^sat ⊆ J`.

For a submonoid `S`, `S ^ c = S` when `c ≠ 0`, so this agrees with the saturation
`Submonoid.powSaturation` of `S`. The notion matters for sets that are not submonoids, such as the
ideals and fractional ideals of a toric monoid `P` inside its group completion: the order function
of a coherent fractional ideal `J` determines `J^sat`.

## Main declarations

* `Set.powSaturation`, `Set.nsmulSaturation`: the saturation of a subset of a (additive) monoid,
  with membership criteria `Set.mem_powSaturation` and `Set.mem_nsmulSaturation`.
* `Set.subset_powSaturation`, `Set.subset_nsmulSaturation`: every set lies in its saturation.
-/

public section

open scoped Pointwise

namespace Set

variable {M : Type*} [Monoid M] {J : Set M} {m : M}

/-- The saturation `J^sat` of a subset `J` of a monoid: the elements `m` with `m ^ c ∈ J ^ c` for
some `c ≠ 0`, where `J ^ c` is the pointwise `c`-fold product of `J`. -/
@[to_additive /-- The saturation `J^sat` of a subset `J` of an additive monoid: the elements `m`
such that `c • m` is a sum of `c` elements of `J`, `c • m ∈ c • J`, for some `c ≠ 0`. -/]
def powSaturation (J : Set M) : Set M :=
  {m | ∃ c ≠ 0, m ^ c ∈ J ^ c}

/-- Membership in the saturation: `m ^ c ∈ J ^ c` for some `c ≠ 0`. -/
@[to_additive (attr := simp) /-- Membership in the saturation: `c • m ∈ c • J` for some
`c ≠ 0`. -/]
theorem mem_powSaturation : m ∈ J.powSaturation ↔ ∃ c ≠ 0, m ^ c ∈ J ^ c :=
  Iff.rfl

/-- Every set lies in its saturation. -/
@[to_additive /-- Every set lies in its saturation. -/]
theorem subset_powSaturation (J : Set M) : J ⊆ J.powSaturation :=
  fun m hm ↦ ⟨1, Nat.one_ne_zero, by simpa using hm⟩

end Set
