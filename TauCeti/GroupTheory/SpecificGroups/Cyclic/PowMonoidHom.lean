/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# The `d`-th powers in a cyclic group

Let `G` be a finite cyclic commutative group of order `N` and let `d` be any natural number, not
assumed to divide `N`. Write `g = gcd(N, d)`. The `d`-th powers of `G` are exactly the elements
killed by the `(N / g)`-th power map, and they form the unique subgroup of order `N / g`. In
particular `a` is a `d`-th power exactly when `a ^ (N / g) = 1`. For `d = 0` the exponent is
`N / N = 1` and the criterion reads `a = 1`; for `d` dividing `N` it is the familiar
`a ^ (N / d) = 1`, which for the units modulo an odd prime and `d = 2` is Euler's criterion.

This is the group theory behind the `n`-th power residue criteria: applied to the cyclic unit group
of a finite field it decides which elements are `n`-th powers, and the kernel of the `d`-th power
map (of order `g`, Mathlib's `IsCyclic.card_powMonoidHom_ker`) counts their roots: `y ^ d = a`
has `g` roots if `a ^ (N / g) = 1`, and no root otherwise. The count and the description of the
kernel of a surjection need only a group structure, because a cyclic group is commutative
(Mathlib's `IsCyclic.commGroup`).

For a prime exponent `p` there is also a result that holds in every cyclic group, finite or not: if
`e` is not a `p`-th power, then every coset of the subgroup of `p`-th powers is represented by one
of `1, e, …, e ^ (p - 1)`.

The inclusion of the image in the kernel holds in any group of order `N`, indeed for any `x` with
`x ^ N = 1` in a monoid; it is `TauCeti.pow_pow_div_gcd_eq_one` in
`TauCeti.GroupTheory.OrderOfElement.Basic`. That the `d`-th powers are the `gcd(N, d)`-th powers
holds in any commutative group of order `N`, indeed of exponent dividing `N`; it is
`TauCeti.range_powMonoidHom_gcd` in `TauCeti.Algebra.Group.PowMonoidHom`.

## Main results

* `IsCyclic.range_powMonoidHom_eq_ker`: in a finite cyclic group the image of the `d`-th power
  map is the kernel of the `(N / gcd(N, d))`-th power map.
* `IsCyclic.mem_range_powMonoidHom_iff`: `a` is a `d`-th power iff `a ^ (N / gcd(N, d)) = 1`.
* `MonoidHom.apply_eq_one_iff_pow_eq_one`: the kernel of a surjection from a finite cyclic group
  onto a group of order `N / d` is the kernel of the `d`-th power map.
* `IsCyclic.natCard_pow_eq`: `y ^ d = a` has `gcd(N, d)` roots if `a ^ (N / gcd(N, d)) = 1`, and
  no root otherwise.
* `IsCyclic.exists_pow_mul_pow_eq_of_forall_pow_ne`: in a cyclic group, for a prime `p` and an
  element `e` that is not a `p`-th power, every element is a `p`-th power times some `e ^ i` with
  `i < p`.

Each result has an additive version, stated for `nsmulAddMonoidHom` or `d • y` in an additive
cyclic group (`IsAddCyclic.range_nsmulAddMonoidHom_eq_ker`,
`IsAddCyclic.mem_range_nsmulAddMonoidHom_iff`, `AddMonoidHom.apply_eq_zero_iff_nsmul_eq_zero`,
`IsAddCyclic.natCard_nsmul_eq`, `IsAddCyclic.exists_nsmul_add_nsmul_eq_of_forall_nsmul_ne`).

That the `d`-th powers form the unique subgroup of order `N / gcd(N, d)` is already Mathlib's
`IsCyclic.subgroup_eq_iff_card_eq` combined with `IsCyclic.card_powMonoidHom_range`; an example
below applies it.

## References

* Victor Shoup, *A Computational Introduction to Number Theory and Algebra* (2nd ed.),
  Theorem 6.32 (iii) and (vi), and Example 7.61.
-/

public section

variable {G : Type*}

namespace IsCyclic

variable [CommGroup G] [IsCyclic G] [Finite G]

/-- **The `d`-th power criterion in a finite cyclic group**, as an equality of subgroups: the image
of the `d`-th power map of a finite cyclic group of order `N` is the kernel of the
`(N / gcd(N, d))`-th power map. -/
@[to_additive
/-- **The `d`-th multiple criterion in a finite additive cyclic group**, as an equality of
subgroups: the image of multiplication by `d` on a finite additive cyclic group of order `N` is
the kernel of multiplication by `N / gcd(N, d)`. -/]
theorem range_powMonoidHom_eq_ker (d : ℕ) :
    (powMonoidHom d : G →* G).range =
      (powMonoidHom (Nat.card G / (Nat.card G).gcd d) : G →* G).ker := by
  -- The image lies in the kernel, and both have `N / gcd(N, d)` elements.
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact TauCeti.pow_pow_div_gcd_eq_one pow_card_eq_one' d
  · rw [card_powMonoidHom_ker, card_powMonoidHom_range,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))]

/-- **The `d`-th power criterion in a finite cyclic group.** In a finite cyclic group of order
`N`, an element `x` is a `d`-th power exactly when `x ^ (N / gcd(N, d)) = 1`. The natural number
`d` is arbitrary: when `d ∣ N` the exponent is `N / d`, and when `d = 0` the criterion reads
`x = 1`. -/
@[to_additive
/-- **The `d`-th multiple criterion in a finite additive cyclic group.** In a finite additive
cyclic group of order `N`, an element `x` is a `d`-th multiple exactly when
`(N / gcd(N, d)) • x = 0`. -/]
theorem mem_range_powMonoidHom_iff (d : ℕ) (x : G) :
    x ∈ (powMonoidHom d : G →* G).range ↔ x ^ (Nat.card G / (Nat.card G).gcd d) = 1 := by
  rw [range_powMonoidHom_eq_ker, MonoidHom.mem_ker, powMonoidHom_apply]

end IsCyclic

/-- **The kernel of a surjection from a finite cyclic group is a power-torsion subgroup**: if
`f : G → H` is surjective and `d |H| = |G|`, then `f x = 1` exactly when `x ^ d = 1`. -/
@[to_additive
/-- **The kernel of a surjection from a finite additive cyclic group is a torsion subgroup**: if
`f : G → H` is surjective and `d |H| = |G|`, then `f x = 0` exactly when `d • x = 0`. -/]
theorem MonoidHom.apply_eq_one_iff_pow_eq_one [Group G] [IsCyclic G] [Finite G] {H : Type*}
    [Group H] (f : G →* H) (hf : Function.Surjective f) {d : ℕ}
    (hd : d * Nat.card H = Nat.card G) {x : G} : f x = 1 ↔ x ^ d = 1 := by
  let _ : CommGroup G := IsCyclic.commGroup
  have := Finite.of_surjective f hf
  have hker : Nat.card f.ker = d := Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((Subgroup.card_ker_mul_card_of_surjective hf).trans hd.symm)
  -- a finite cyclic group has at most one subgroup of each order
  have h : f.ker = (powMonoidHom d : G →* G).ker := IsCyclic.subgroup_eq_iff_card_eq.2 <| by
    rw [IsCyclic.card_powMonoidHom_ker, hker, ← hd, Nat.gcd_mul_right_left]
  exact SetLike.ext_iff.1 h x

namespace IsCyclic

variable [Group G] [IsCyclic G] [Finite G] [DecidableEq G]

/-- **The number of `d`-th roots in a finite cyclic group.** In a finite cyclic group of order `N`,
the equation `y ^ d = a` has `gcd(N, d)` roots if `a ^ (N / gcd(N, d)) = 1`, and no root
otherwise. The natural number `d` is arbitrary: for `d = 0` the equation has `N` roots if `a = 1`
and none otherwise. -/
@[to_additive
/-- **The number of solutions of `d • y = a` in a finite additive cyclic group.** In a finite
additive cyclic group of order `N`, the equation `d • y = a` has `gcd(N, d)` solutions if
`(N / gcd(N, d)) • a = 0`, and no solution otherwise. -/]
theorem natCard_pow_eq (d : ℕ) (a : G) :
    Nat.card {y : G // y ^ d = a} =
      if a ^ (Nat.card G / (Nat.card G).gcd d) = 1 then (Nat.card G).gcd d else 0 := by
  classical
  -- A cyclic group is commutative, which `powMonoidHom` needs.
  let _ : CommGroup G := IsCyclic.commGroup
  -- The roots of `y ^ d = a` form the fiber of the `d`-th power map over `a`.
  have h := (powMonoidHom d : G →* G).natCard_fiber_eq_ite a
  simp only [powMonoidHom_apply] at h
  rw [h, card_powMonoidHom_ker]
  refine if_congr ?_ rfl rfl
  rw [← MonoidHom.coe_range, SetLike.mem_coe, mem_range_powMonoidHom_iff]

omit [Finite G] [DecidableEq G] in
/-- **Cosets of the `p`-th powers of a cyclic group.** In a cyclic group, finite or not, let `e` be
an element that is not a `p`-th power, for a prime `p`. The `p`-th powers have index `p` and `e`
generates the quotient: every element is a `p`-th power times one of `1, e, …, e ^ (p - 1)`. -/
@[to_additive
/-- **Cosets of the multiples of `p` in an additive cyclic group.** In an additive cyclic group,
finite or not, let `e` be an element that is not a multiple of a prime `p`. Every element is a
multiple of `p` plus one of `0, e, …, (p - 1) • e`. -/]
theorem exists_pow_mul_pow_eq_of_forall_pow_ne {p : ℕ} (hp : p.Prime) {e : G}
    (he : ∀ y : G, y ^ p ≠ e) (g : G) : ∃ i < p, ∃ y : G, y ^ p * e ^ i = g := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz e)
  obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz g)
  -- `e = z ^ m` with `m` prime to `p`, so `u m + v p = 1`, and `i` is the residue of `t u`
  obtain ⟨u, v, huv⟩ : IsCoprime m (p : ℤ) := by
    refine ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr ?_).symm
    rintro ⟨s, rfl⟩
    exact he (z ^ s) (by rw [← zpow_natCast, ← zpow_mul, mul_comm])
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hi := Int.toNat_of_nonneg (Int.emod_nonneg (t * u) hp0.ne')
  refine ⟨(t * u % p).toNat, ?_, z ^ (t * v + m * (t * u / p)), ?_⟩
  · have := Int.emod_lt_of_pos (t * u) hp0
    lia
  · simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, hi]
    congr 1
    linear_combination t * huv + m * Int.emod_add_mul_ediv (t * u) p

end IsCyclic

/-! ### Examples -/

section Examples

/-- The exponent is `N / gcd(N, d)`: in a cyclic group of order `12`, the cubes are the elements
with `x ^ 4 = 1`. -/
example {G : Type*} [CommGroup G] [IsCyclic G] [Finite G] (hG : Nat.card G = 12) (x : G) :
    x ∈ (powMonoidHom 3 : G →* G).range ↔ x ^ 4 = 1 := by
  rw [IsCyclic.mem_range_powMonoidHom_iff, hG]
  rfl

/-- In a cyclic group of order `12`, every element is a fifth power, since `gcd(12, 5) = 1`. -/
example {G : Type*} [CommGroup G] [IsCyclic G] [Finite G] (hG : Nat.card G = 12) :
    (powMonoidHom 5 : G →* G).range = ⊤ := by
  -- The `d`-th powers form the unique subgroup of order `N / gcd(N, d)`.
  rw [eq_comm, IsCyclic.subgroup_eq_iff_card_eq, IsCyclic.card_powMonoidHom_range,
    Subgroup.card_top, hG]
  rfl

/-- For `d = 0` the criterion reads `x = 1`: the only `0`-th power is `1`. -/
example {G : Type*} [CommGroup G] [IsCyclic G] [Finite G] (x : G) :
    x ∈ (powMonoidHom 0 : G →* G).range ↔ x = 1 := by
  rw [IsCyclic.mem_range_powMonoidHom_iff, Nat.gcd_zero_right, Nat.div_self Nat.card_pos,
    pow_one]

/-- In a cyclic group of even order `N` the squares are the elements with `x ^ (N / 2) = 1`; for
the units modulo an odd prime this is Euler's criterion `ZMod.euler_criterion_units`. -/
example {G : Type*} [CommGroup G] [IsCyclic G] [Finite G] (hG : Even (Nat.card G)) (x : G) :
    x ∈ (powMonoidHom 2 : G →* G).range ↔ x ^ (Nat.card G / 2) = 1 := by
  rw [IsCyclic.mem_range_powMonoidHom_iff, Nat.gcd_eq_right (even_iff_two_dvd.1 hG)]

end Examples
