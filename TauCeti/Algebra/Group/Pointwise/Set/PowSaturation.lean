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
saturated set containing `J`, and `S * J ⊆ J` implies `S * J^sat ⊆ J^sat`, so the saturation of an
ideal is an ideal. For a submonoid `S`, `S ^ c = S` when `c ≠ 0`, so this agrees with the
saturation `Submonoid.powSaturation` of `S` (`Submonoid.coe_powSaturation`); for the multiple
`nJ = M + n • s` of the ideal `J = M + s` of an additive commutative monoid it is
`Set.saturatedMultiple s n` (`Set.nsmulSaturation_univ_add_nsmul`). The notion matters for sets
that are not submonoids, such as the ideals and fractional ideals of a toric monoid `P` inside its
group completion: the order function of a nonempty coherent fractional ideal `J` determines
`J^sat`.

## Main declarations

* `Set.powSaturation`, `Set.nsmulSaturation`: the saturation of a subset of a (additive) monoid,
  with membership criteria `Set.mem_powSaturation` and `Set.mem_nsmulSaturation`.
* `Set.subset_powSaturation`, `Set.subset_nsmulSaturation`: every set lies in its saturation.
* `Set.powSaturation_mono`, `Set.nsmulSaturation_mono`: the saturation is monotone.
* `Set.powSaturation_mul_powSaturation_subset`, `Set.nsmulSaturation_add_nsmulSaturation_subset`:
  in a commutative monoid, `J^sat * K^sat ⊆ (J * K)^sat`.
* `Set.powSaturation_pow_subset`, `Set.nsmulSaturation_nsmul_subset`: in a commutative monoid,
  `(J^sat) ^ c ⊆ (J ^ c)^sat`.
* `Set.mul_powSaturation_subset_of_mul_subset`, `Set.add_nsmulSaturation_subset_of_add_subset`: in
  a commutative monoid, `S * J ⊆ K` implies `S * J^sat ⊆ K^sat`; for `K = J`, the saturation of an
  ideal is an ideal.
* `Set.powSaturation_powSaturation`, `Set.nsmulSaturation_nsmulSaturation`: in a commutative
  monoid the saturation is saturated.
* `Set.powSaturation_subset_iff`, `Set.nsmulSaturation_subset_iff`: the saturation lies in every
  saturated set containing `J`; in a commutative monoid, where it is saturated, it is the least
  such set.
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

/-- The saturation of `J` lies in every saturated set containing `J`: for a saturated set `K`,
`J^sat ⊆ K` exactly when `J ⊆ K`. In a commutative monoid `J^sat` is itself saturated
(`Set.powSaturation_powSaturation`), so it is the least saturated set containing `J`. -/
@[to_additive /-- The saturation of `J` lies in every saturated set containing `J`: for a saturated
set `K`, `J^sat ⊆ K` exactly when `J ⊆ K`. In an additive commutative monoid `J^sat` is itself
saturated (`Set.nsmulSaturation_nsmulSaturation`), so it is the least saturated set containing
`J`. -/]
theorem powSaturation_subset_iff {K : Set M} (hK : K.powSaturation ⊆ K) :
    J.powSaturation ⊆ K ↔ J ⊆ K :=
  ⟨(J.subset_powSaturation).trans, fun h ↦ (powSaturation_mono h).trans hK⟩

end Set

namespace Set

variable {M : Type*} [CommMonoid M] {J : Set M}

/-- In a commutative monoid, a product of saturations lies in the saturation of the product:
`J^sat * K^sat ⊆ (J * K)^sat`. -/
@[to_additive /-- In an additive commutative monoid, a sum of saturations lies in the saturation of
the sum: `J^sat + K^sat ⊆ (J + K)^sat`. -/]
theorem powSaturation_mul_powSaturation_subset (J K : Set M) :
    J.powSaturation * K.powSaturation ⊆ (J * K).powSaturation := by
  rintro _ ⟨a, ⟨c, hc, ha⟩, b, ⟨d, hd, hb⟩, rfl⟩
  refine ⟨c * d, Nat.mul_ne_zero hc hd, ?_⟩
  rw [mul_pow, mul_pow, pow_mul a, pow_mul' b, pow_mul J, pow_mul' K]
  exact Set.mul_mem_mul (Set.pow_mem_pow ha) (Set.pow_mem_pow hb)

/-- If `S * J ⊆ K`, then `S * J^sat ⊆ K^sat`. For a submonoid `S` and `K = J` this says that the
saturation of a (fractional) ideal of `S` is a (fractional) ideal of `S`. -/
@[to_additive /-- If `S + J ⊆ K`, then `S + J^sat ⊆ K^sat`. For an additive submonoid `S` and
`K = J` this says that the saturation of a (fractional) ideal of `S` is a (fractional) ideal of
`S`. -/]
theorem mul_powSaturation_subset_of_mul_subset {S K : Set M} (h : S * J ⊆ K) :
    S * J.powSaturation ⊆ K.powSaturation :=
  (Set.mul_subset_mul_right (subset_powSaturation S)).trans <|
    (powSaturation_mul_powSaturation_subset S J).trans (powSaturation_mono h)

/-- In a commutative monoid, `(J^sat) ^ c ⊆ (J ^ c)^sat`. -/
@[to_additive /-- In an additive commutative monoid, `c • J^sat ⊆ (c • J)^sat`. -/]
theorem powSaturation_pow_subset (J : Set M) (c : ℕ) :
    J.powSaturation ^ c ⊆ (J ^ c).powSaturation := by
  induction c with
  | zero => simpa only [pow_zero] using subset_powSaturation 1
  | succ c ih =>
    rw [pow_succ, pow_succ]
    exact (Set.mul_subset_mul_right ih).trans (powSaturation_mul_powSaturation_subset _ _)

/-- In a commutative monoid, the saturation is saturated: `(J^sat)^sat = J^sat`. -/
@[to_additive (attr := simp) /-- In an additive commutative monoid, the saturation is saturated:
`(J^sat)^sat = J^sat`. -/]
theorem powSaturation_powSaturation (J : Set M) :
    J.powSaturation.powSaturation = J.powSaturation := by
  refine Set.Subset.antisymm (fun m ⟨c, hc, hm⟩ ↦ ?_) (subset_powSaturation _)
  obtain ⟨d, hd, h⟩ := powSaturation_pow_subset J c hm
  exact ⟨c * d, Nat.mul_ne_zero hc hd, by rwa [pow_mul, pow_mul]⟩

end Set
