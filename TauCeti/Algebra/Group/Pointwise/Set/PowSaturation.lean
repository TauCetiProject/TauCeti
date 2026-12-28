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

The saturation is monotone, and in a commutative monoid it is idempotent, so `J^sat` is the least
saturated set containing `J`. For a submonoid `S`, `S ^ c = S` when `c ≠ 0`, so this agrees with the
saturation `Submonoid.powSaturation` of `S` (`Submonoid.coe_powSaturation`); for the ideal
`J = M + s` of an additive commutative monoid it is `Set.saturatedMultiple s 1`
(`Set.nsmulSaturation_univ_add`). The notion matters for sets that are not submonoids, such as the
ideals and fractional ideals of a toric monoid `P` inside its group completion: the order function
of a nonempty coherent fractional ideal `J` determines `J^sat`.

## Main declarations

* `Set.powSaturation`, `Set.nsmulSaturation`: the saturation of a subset of a (additive) monoid,
  with membership criteria `Set.mem_powSaturation` and `Set.mem_nsmulSaturation`.
* `Set.subset_powSaturation`, `Set.subset_nsmulSaturation`: every set lies in its saturation.
* `Set.powSaturation_mono`, `Set.nsmulSaturation_mono`: the saturation is monotone.
* `Set.powSaturation_powSaturation`, `Set.nsmulSaturation_nsmulSaturation`: in a commutative
  monoid the saturation is saturated.
* `Set.powSaturation_subset_iff`, `Set.nsmulSaturation_subset_iff`: the saturation is the least
  saturated set containing `J`.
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

/-- The saturation is monotone. -/
@[to_additive (attr := gcongr) /-- The saturation is monotone. -/]
theorem powSaturation_mono {K : Set M} (h : J ⊆ K) : J.powSaturation ⊆ K.powSaturation :=
  fun _ ⟨c, hc, hm⟩ ↦ ⟨c, hc, Set.pow_subset_pow_left h hm⟩

/-- The saturation of `J` is the least saturated set containing `J`: for a saturated set `K`,
`J^sat ⊆ K` exactly when `J ⊆ K`. -/
@[to_additive /-- The saturation of `J` is the least saturated set containing `J`: for a saturated
set `K`, `J^sat ⊆ K` exactly when `J ⊆ K`. -/]
theorem powSaturation_subset_iff {K : Set M} (hK : K.powSaturation ⊆ K) :
    J.powSaturation ⊆ K ↔ J ⊆ K :=
  ⟨(J.subset_powSaturation).trans, fun h ↦ (powSaturation_mono h).trans hK⟩

end Set

namespace Set

variable {M : Type*} [CommMonoid M] {J : Set M}

/-- A product of `c` elements of `J^sat` has a power `y ^ D`, `D ≠ 0`, in `J ^ (D * c)`. -/
@[to_additive /-- A sum of `c` elements of `J^sat` has a multiple `D • y`, `D ≠ 0`, in
`(D * c) • J`. -/]
private theorem exists_pow_mem_pow_mul_of_mem_powSaturation_pow {c : ℕ} {y : M}
    (hy : y ∈ J.powSaturation ^ c) : ∃ D ≠ 0, y ^ D ∈ J ^ (D * c) := by
  induction c generalizing y with
  | zero =>
    rw [pow_zero, Set.mem_one] at hy
    exact ⟨1, Nat.one_ne_zero, by simp [hy]⟩
  | succ c ih =>
    rw [pow_succ] at hy
    obtain ⟨a, ha, b, ⟨d, hd, hb⟩, rfl⟩ := hy
    obtain ⟨D, hD, ha⟩ := ih ha
    refine ⟨D * d, Nat.mul_ne_zero hD hd, ?_⟩
    have h := Set.mul_mem_mul (Set.pow_mem_pow (n := d) ha) (Set.pow_mem_pow (n := D) hb)
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm d D] at h
    rwa [mul_pow, Nat.mul_succ, Nat.mul_right_comm D d c]

/-- In a commutative monoid, the saturation is saturated: `(J^sat)^sat = J^sat`. -/
@[to_additive (attr := simp) /-- In an additive commutative monoid, the saturation is saturated:
`(J^sat)^sat = J^sat`. -/]
theorem powSaturation_powSaturation (J : Set M) :
    J.powSaturation.powSaturation = J.powSaturation := by
  refine Set.Subset.antisymm (fun m ⟨c, hc, hm⟩ ↦ ?_) (subset_powSaturation _)
  obtain ⟨D, hD, h⟩ := exists_pow_mem_pow_mul_of_mem_powSaturation_pow hm
  exact ⟨D * c, Nat.mul_ne_zero hD hc, by rwa [Nat.mul_comm D c, pow_mul m c D, Nat.mul_comm c D]⟩

end Set
