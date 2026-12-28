/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Data.Nat.Interval
import TauCeti.Order.Filter.AtTopBot

/-!
# Partial products over primes along cofinal cutoffs

The primes `p ≤ n` are exactly the first `π n` primes `nth Nat.Prime 0, …, nth Nat.Prime (π n - 1)`,
so a finite product `∏ p ∈ primesLE n, f p` is the product of `f` over the first `π n` primes.
Since the prime counting function `π` tends to infinity and never increases by more than one at a
time, the ordered products over the primes `p ≤ n` converge exactly when the products over the
first `k` primes do.

There are at most `n` primes `p ≤ n`, and iterating the same unit-step bound shows that an
interval `(x, x + y]` of length `y ≥ 0` contains at most `y + 1` primes.
The uniform bound `3 * π n ≤ n + 9` holds for every natural number `n`
(`Nat.three_mul_primeCounting_le_add_nine`).

The number of primes in a closed interval `[l, u]` of natural numbers is `π(u) - π'(l)`, where
`π'(l)` counts the primes less than `l` (`Nat.card_filter_Icc_prime`).

The same comparison applies to any sequence of cutoffs `B k` tending to infinity such that,
eventually, each interval `(B k, B (k + 1)]` contains at most one prime: the products over the
primes `p ≤ B k` converge exactly when the products over the primes `p ≤ n` do. The cutoffs
`B k = nth Nat.Prime k`, the increasing enumeration of the primes, are the basic example. Along
an arbitrary sequence of cutoffs tending to infinity only the forward implication holds, and it
is `Filter.Tendsto.comp`; real cutoffs `x ↦ ∏ p ∈ primesLE ⌊x⌋₊, f p` are handled by
`TauCeti.tendsto_comp_natFloor_iff` and split at an intermediate cutoff `y ≤ x` by
`Nat.prod_primesLE_floor_eq_mul_filter_gt`.

These comparisons concern conditionally convergent products such as Euler products at the edge
of their half-plane of absolute convergence, where only ordered cutoffs make sense and different
orderings of the primes could give different limits. No topology on the values is needed.

Deleting the factors at a finite set `S` of primes changes the cutoffs `∏ p ∈ primesLE B, f p`,
once `B` is past `S`, by the fixed factor `∏ p ∈ S, f p`. When no deleted factor vanishes,
convergence of the cutoffs therefore transports in both directions with this explicit correction.

Filtering the primes `q ≤ n` by `q < k` gives the primes below `min (n + 1) k`, so `π p - 1` of
them are below a prime `p ≤ n`. Hence a sum over the ordered pairs of distinct primes `a₁, a₂ ≤ n`
of a function of `max(a₁, a₂)` is a sum over the primes `a ≤ n`, each counted `2 (π a - 1)` times.

## Main results

* `Nat.primesLE_filter_lt_eq_primesBelow_min`: filtering `Nat.primesLE n` by `· < k` gives
  `Nat.primesBelow (min (n + 1) k)`; `Nat.primesLE_filter_lt` is the case `k = n`.
* `Nat.Prime.card_primesLE_filter_lt`: for a prime `p ≤ n`, `π p - 1` primes `q ≤ n` are below `p`.
* `Nat.sum_sum_primesLE_filter_ne_max_eq`: the sum of `g (max a₁ a₂)` over the ordered pairs of
  distinct primes up to `n` is `2 • ∑_a (π a - 1) • g a`, the sum over the primes `a ≤ n`.
* `Nat.Prime.filter_dvd_primesLE`: the only prime `r ≤ n` divisible by a prime `p` is `p`.
* `Nat.primesBelow_eq_image_nth`, `Nat.primesLE_eq_image_nth`: the primes below a bound are the
  first primes in increasing order.
* `Nat.prod_primesLE_eq_prod_range_nth`: a product over the primes `p ≤ n` is the product over
  the first `π n` primes.
* `Nat.nth_prime_mod_two_eq_one`: the primes at positive indices are odd.
* `Nat.card_filter_Icc_prime`: the number of primes in `[l, u]` is `π(u) - π'(l)`.
* `Nat.card_primesLE_subtype`: the primes `p ≤ n`, as elements of `Nat.Primes`, number `π n`.
* `Nat.cast_primeCounting_eq_sum_Ioc_ite`: `π n` is the sum of the prime indicator over
  `0 < k ≤ n`.
* `Nat.primeCounting_le_self`, `Nat.primeCounting_floor_add_sub_le_add_one`: there are at most
  `n` primes `p ≤ n`, and at most `y + 1` primes in an interval `(x, x + y]`.
* `Nat.primeCounting_floor_add_sub_le_max`: an interval `(x, x + y]` with `x < 0` contains no
  more primes than `(0, y]`.
* `Nat.prod_primesLE_floor_eq_mul_filter_gt`, `Nat.sum_primesLE_floor_eq_add_filter_gt`: splitting
  products and sums over `Nat.primesLE ⌊x⌋₊` at an intermediate cutoff `y ≤ x`.
* `Nat.tendsto_prod_primesLE_iff`: the ordered products over the primes `p ≤ n` converge exactly
  when the products over the first `k` primes do.
* `Nat.tendsto_prod_primesLE_comp_iff`: the same along cutoffs passing every prime one at a time.
* `Nat.tendsto_prod_primesLE_nth_iff`: the same along the cutoffs `nth Nat.Prime k`.
* `Nat.eventually_subset_primesLE`: a finite set of primes eventually lies in `Nat.primesLE B`.
* `Nat.tendsto_prod_primesLE_filter_notMem_iff`: deleting the factors at a finite set of primes
  transports convergence of the ordered products, with the explicit finite correction.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

/-- The prime count `π(n)` as a sum of the prime indicator over the positive integers `k ≤ n`. -/
theorem cast_primeCounting_eq_sum_Ioc_ite {R : Type*} [AddCommMonoidWithOne R] (n : ℕ) :
    (primeCounting n : R) = ∑ k ∈ Ioc 0 n, if k.Prime then (1 : R) else 0 := by
  rw [← primesLE_card_eq_primeCounting, primesLE_eq_filter_Ioc_zero, card_eq_sum_ones,
    Nat.cast_sum, sum_filter, Nat.cast_one]

/-- Filtering `Nat.primesLE n` by `· < k` gives the primes below `min (n + 1) k`. -/
theorem primesLE_filter_lt_eq_primesBelow_min (n k : ℕ) :
    (primesLE n).filter (· < k) = primesBelow (min (n + 1) k) := by
  ext q
  simp only [mem_filter, mem_primesLE, mem_primesBelow, lt_min_iff]
  exact ⟨fun ⟨⟨hqn, hq⟩, hqk⟩ ↦ ⟨⟨lt_succ_of_le hqn, hqk⟩, hq⟩,
    fun ⟨⟨hqn, hqk⟩, hq⟩ ↦ ⟨⟨le_of_lt_succ hqn, hq⟩, hqk⟩⟩

/-- Filtering `Nat.primesLE n` by strict inequality `· < n` gives `Nat.primesBelow n`. -/
@[simp]
theorem primesLE_filter_lt (n : ℕ) :
    (primesLE n).filter (· < n) = primesBelow n := by
  rw [primesLE_filter_lt_eq_primesBelow_min, min_eq_right n.le_succ]

/-- For a prime `p ≤ n`, exactly `π p - 1` of the primes `q ≤ n` are less than `p`. -/
theorem Prime.card_primesLE_filter_lt {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    #{q ∈ primesLE n | q < p} = primeCounting p - 1 := by
  -- The primes `q ≤ p` are the primes below `p` together with `p`.
  rw [primesLE_filter_lt_eq_primesBelow_min, min_eq_right (by omega),
    ← primesLE_card_eq_primeCounting, primesLE, primesBelow_succ, ite_eq_left hp,
    card_insert_of_notMem (notMem_primesBelow p), Nat.add_sub_cancel]

/-- The sum of `g (max a₁ a₂)` over the ordered pairs of distinct primes `a₁, a₂ ≤ n` is twice the
sum over the primes `a ≤ n` of `g a`, taken `π a - 1` times. -/
theorem sum_sum_primesLE_filter_ne_max_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁, g (max a₁ a₂) =
      2 • ∑ a ∈ primesLE n, (primeCounting a - 1) • g a := by
  rw [TauCeti.sum_sum_filter_ne_max_eq]
  refine congr_arg _ (sum_congr rfl fun a ha ↦ ?_)
  rw [(prime_of_mem_primesLE ha).card_primesLE_filter_lt (le_of_mem_primesLE ha)]

/-- The only prime `r ≤ n` divisible by a prime `p` is `p` itself, present when `p ≤ n`. -/
theorem Prime.filter_dvd_primesLE {p : ℕ} (hp : p.Prime) (n : ℕ) :
    {r ∈ primesLE n | p ∣ r} = if p ≤ n then {p} else ∅ := by
  ext r
  simp only [mem_filter, mem_primesLE]
  split_ifs with h
  · simp only [mem_singleton]
    exact ⟨fun ⟨⟨_, hr⟩, hpr⟩ ↦ ((prime_dvd_prime_iff_eq hp hr).1 hpr).symm,
      by rintro rfl; exact ⟨⟨h, hp⟩, dvd_rfl⟩⟩
  · simp only [notMem_empty, iff_false, not_and]
    exact fun ⟨hrn, hr⟩ hpr ↦ h <| ((prime_dvd_prime_iff_eq hp hr).1 hpr) ▸ hrn

/-- The primes below `n` are the first `π' n` primes. -/
theorem primesBelow_eq_image_nth (n : ℕ) :
    primesBelow n = (range (primeCounting' n)).image (nth Nat.Prime) := by
  ext p
  simp only [mem_primesBelow, mem_image, mem_range, primeCounting']
  refine ⟨fun ⟨hpn, hp⟩ ↦ ⟨count Nat.Prime p, count_strict_mono hp hpn, nth_count hp⟩, ?_⟩
  rintro ⟨k, hk, rfl⟩
  exact ⟨nth_lt_of_lt_count hk, prime_nth_prime k⟩

/-- The primes `p ≤ n` are the first `π n` primes. -/
theorem primesLE_eq_image_nth (n : ℕ) :
    primesLE n = (range (primeCounting n)).image (nth Nat.Prime) := by
  rw [primesLE, primeCounting_eq_primeCounting'_succ, primesBelow_eq_image_nth]

/-- A product over the primes `p ≤ n` is the product over the first `π n` primes. -/
@[to_additive /-- A sum over the primes `p ≤ n` is the sum over the first `π n` primes. -/]
theorem prod_primesLE_eq_prod_range_nth {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ p ∈ primesLE n, f p = ∏ k ∈ range (primeCounting n), f (nth Nat.Prime k) := by
  rw [primesLE_eq_image_nth,
    prod_image fun _ _ _ _ h ↦ nth_injective infinite_setOfPred_prime h]

/-- For `y ≤ x` in a floor semiring, the product over the primes `p ≤ ⌊x⌋₊` splits into the
product over `p ≤ ⌊y⌋₊` and the product over `y < p ≤ ⌊x⌋₊`, with any prime at `y` retained in
the lower part. -/
@[to_additive /-- For `y ≤ x` in a floor semiring, the sum over the primes `p ≤ ⌊x⌋₊` splits into
the sum over `p ≤ ⌊y⌋₊` and the sum over `y < p ≤ ⌊x⌋₊`, with any prime at `y` retained in the
lower part. -/]
theorem prod_primesLE_floor_eq_mul_filter_gt {R M : Type*} [Semiring R] [LinearOrder R]
    [FloorSemiring R] [CommMonoid M] (f : ℕ → M) {y x : R} (hyx : y ≤ x) :
    ∏ p ∈ primesLE ⌊x⌋₊, f p =
      (∏ p ∈ primesLE ⌊y⌋₊, f p) *
        ∏ p ∈ (primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : R)), f p := by
  have hle : primesLE ⌊y⌋₊ = (primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬y < (p : R)) := by
    ext p
    simp only [mem_primesLE, mem_filter, not_lt]
    refine ⟨fun ⟨hpy, hp⟩ ↦ ?_, fun ⟨⟨_, hp⟩, hpy⟩ ↦ ⟨le_floor hpy, hp⟩⟩
    have hpy' : (p : R) ≤ y := (le_floor_iff' hp.ne_zero).mp hpy
    exact ⟨⟨(le_floor_iff' hp.ne_zero).mpr (hpy'.trans hyx), hp⟩, hpy'⟩
  rw [hle, mul_comm, prod_filter_mul_prod_filter_not]

/-- A prime-supported sum over `(⌊a⌋₊, ⌊b⌋₊]` is a sum over the primes in `(a, b]`. -/
theorem _root_.TauCeti.sum_Ioc_mul_ite_prime_eq_sum_filter_primesLE {R : Type*}
    [NonUnitalNonAssocSemiring R] {a b : ℝ} (f g : ℕ → R) :
    ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * (if n.Prime then g n else 0) =
      ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ a < (p : ℝ)), f p * g p := by
  rw [Nat.primesLE_eq_filter_Icc_zero]
  simp only [mul_ite, mul_zero, ← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
  by_cases hp : n.Prime
  · simp [hp, Nat.floor_lt' hp.ne_zero, and_comm]
  · simp [hp]

/-- The prime counting function increases by at most one at each step. -/
theorem primeCounting_add_one_le (n : ℕ) : primeCounting (n + 1) ≤ primeCounting n + 1 := by
  rw [primeCounting_eq_primeCounting'_succ, primeCounting_eq_primeCounting'_succ, primeCounting',
    count_succ]
  split_ifs <;> omega

/-- The prime counting function increases by at most `k` over `k` steps. -/
theorem primeCounting_add_le_add (m k : ℕ) : primeCounting (m + k) ≤ primeCounting m + k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (primeCounting_add_one_le (m + k)).trans (by omega)

/-- There are at most `n` primes `p ≤ n`. -/
theorem primeCounting_le_self (n : ℕ) : primeCounting n ≤ n := by
  rw [← primesLE_card_eq_primeCounting, primesLE_eq_filter_Ioc_zero]
  exact (card_filter_le _ _).trans (by simp)

/-- For every natural number `n`, three times the number of primes `p ≤ n` is at most `n + 9`. -/
theorem three_mul_primeCounting_le_add_nine (n : ℕ) : 3 * primeCounting n ≤ n + 9 := by
  have hπ : primeCounting 6 = 3 := by decide
  have hφ : totient 6 = 2 := by decide
  by_cases hsmall : n ≤ 6
  · have h := monotone_primeCounting hsmall
    omega
  -- Every prime above six lies in one of the two reduced residue classes modulo six.
  have h := primeCounting_add_le (a := 6) (k := 6) (by decide) le_rfl (n - 6)
  rw [Nat.add_sub_of_le (by omega : 6 ≤ n), hφ] at h
  omega

/-- The number of primes in `[l, u]` is `π(u) - π'(l)`, with natural-number subtraction, where
`π'(l)` is the number of primes less than `l`. For `l > u` the interval is empty and both sides
are zero. -/
theorem card_filter_Icc_prime (l u : ℕ) :
    #{p ∈ Icc l u | p.Prime} = primeCounting u - primeCounting' l := by
  rw [primeCounting_eq_primeCounting'_succ, primeCounting', card_filter_Icc_eq_count_sub]

/-- The primes `p ≤ n`, as elements of the subtype `Nat.Primes`, number `π n`. -/
theorem card_primesLE_subtype (n : ℕ) : #((primesLE n).subtype Nat.Prime) = primeCounting n := by
  rw [card_subtype, filter_true_of_mem fun _ ↦ prime_of_mem_primesLE,
    primesLE_card_eq_primeCounting]

/-- In an ordered commutative ring with a floor, an interval `(x, x + y]` of length `y ≥ 0`
contains at most `y + 1` primes. -/
theorem primeCounting_floor_add_sub_le_add_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] (x : R) {y : R} (hy : 0 ≤ y) :
    (primeCounting ⌊x + y⌋₊ : R) - primeCounting ⌊x⌋₊ ≤ y + 1 := by
  have hfloor : (⌊x + y⌋₊ : R) ≤ ⌊x⌋₊ + y + 1 := by
    rcases le_total 0 x with hx | hx
    · linarith [floor_le (add_nonneg hx hy), lt_floor_add_one x]
    · rw [floor_of_nonpos hx, cast_zero, zero_add]
      rcases le_total 0 (x + y) with hxy | hxy
      · linarith [floor_le hxy]
      · rw [floor_of_nonpos hxy, cast_zero]
        linarith
  have hmono : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := floor_le_floor (le_add_of_nonneg_right hy)
  have hπ := primeCounting_add_le_add ⌊x⌋₊ (⌊x + y⌋₊ - ⌊x⌋₊)
  rw [Nat.add_sub_cancel' hmono] at hπ
  have hπR : (primeCounting ⌊x + y⌋₊ : R) ≤ primeCounting ⌊x⌋₊ + (⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) := by
    exact_mod_cast hπ
  rw [cast_sub hmono] at hπR
  linarith

/-- In an ordered commutative ring with a floor, an interval `(x, x + y]` starting at a negative
`x` contains no more primes than the interval `(0, y]` of the same length. -/
theorem primeCounting_floor_add_sub_le_max {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] (x y : R) :
    (primeCounting ⌊x + y⌋₊ : R) - primeCounting ⌊x⌋₊ ≤
      (primeCounting ⌊max x 0 + y⌋₊ : R) - primeCounting ⌊max x 0⌋₊ := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
  · rw [max_eq_right hx, floor_of_nonpos hx, zero_add, floor_zero]
    gcongr
    exact monotone_primeCounting (floor_mono (by linarith))

/-- The prime counting function at the `k`-th prime, counting from `nth Nat.Prime 0 = 2`,
is `k + 1`. -/
@[simp]
theorem primeCounting_nth_prime (k : ℕ) : primeCounting (nth Nat.Prime k) = k + 1 := by
  rw [primeCounting_eq_primeCounting'_succ, primeCounting',
    count_nth_succ_of_infinite infinite_setOfPred_prime]

/-- All primes at positive indices are odd, since only index zero gives `2`. -/
theorem nth_prime_mod_two_eq_one {n : ℕ} (hn : 0 < n) : nth Prime n % 2 = 1 := by
  have hbound := add_two_le_nth_prime n
  exact (prime_nth_prime n).eq_two_or_odd.resolve_left (by omega)

variable {M : Type*} [CommMonoid M] {f : ℕ → M} {l : Filter M}

/-- The ordered products over the primes `p ≤ n` converge exactly when the products over the
first `k` primes do. -/
@[to_additive /-- The ordered sums over the primes `p ≤ n` converge exactly when the sums over the
first `k` primes do. -/]
theorem tendsto_prod_primesLE_iff :
    Tendsto (fun n ↦ ∏ p ∈ primesLE n, f p) atTop l ↔
      Tendsto (fun k ↦ ∏ i ∈ range k, f (nth Nat.Prime i)) atTop l := by
  simp_rw [prod_primesLE_eq_prod_range_nth]
  exact TauCeti.tendsto_comp_iff_of_le_add_one (u := fun k ↦ ∏ i ∈ range k, f (nth Nat.Prime i))
    tendsto_primeCounting (.of_forall primeCounting_add_one_le)

/-- Let the cutoffs `B k` tend to infinity, and eventually let each interval `(B k, B (k + 1)]`
contain at most one prime. Then the products over the primes `p ≤ B k` converge exactly when the
ordered products over the primes `p ≤ n` do. -/
@[to_additive /-- Let the cutoffs `B k` tend to infinity, and eventually let each interval
`(B k, B (k + 1)]` contain at most one prime. Then the sums over the primes `p ≤ B k` converge
exactly when the ordered sums over the primes `p ≤ n` do. -/]
theorem tendsto_prod_primesLE_comp_iff {B : ℕ → ℕ} (hB : Tendsto B atTop atTop)
    (hgap : ∀ᶠ k in atTop, primeCounting (B (k + 1)) ≤ primeCounting (B k) + 1) :
    Tendsto (fun k ↦ ∏ p ∈ primesLE (B k), f p) atTop l ↔
      Tendsto (fun n ↦ ∏ p ∈ primesLE n, f p) atTop l := by
  rw [tendsto_prod_primesLE_iff]
  simp_rw [prod_primesLE_eq_prod_range_nth]
  exact TauCeti.tendsto_comp_iff_of_le_add_one (g := fun k ↦ primeCounting (B k))
    (u := fun k ↦ ∏ i ∈ range k, f (nth Nat.Prime i)) (tendsto_primeCounting.comp hB) hgap

/-- The products over the primes up to the `k`-th prime converge exactly when the ordered
products over the primes `p ≤ n` do. -/
@[to_additive /-- The sums over the primes up to the `k`-th prime converge exactly when the
ordered sums over the primes `p ≤ n` do. -/]
theorem tendsto_prod_primesLE_nth_iff :
    Tendsto (fun k ↦ ∏ p ∈ primesLE (nth Nat.Prime k), f p) atTop l ↔
      Tendsto (fun n ↦ ∏ p ∈ primesLE n, f p) atTop l :=
  tendsto_prod_primesLE_comp_iff (nth_strictMono infinite_setOfPred_prime).tendsto_atTop
    (.of_forall fun k ↦ by simp)

section FiniteDeletion

variable {S : Finset ℕ}

/-- Every element of a finite set of primes eventually lies below the cutoff. -/
theorem eventually_subset_primesLE (hS : ∀ p ∈ S, p.Prime) : ∀ᶠ B in atTop, S ⊆ primesLE B := by
  filter_upwards [eventually_ge_atTop (S.sup id)] with B hB p hp
  exact mem_primesLE.mpr ⟨(le_sup (f := id) hp).trans hB, hS p hp⟩

/-- **Deleting finitely many factors from ordered prime products.** Let `S` be a finite set of
primes at which no factor `f p` vanishes. The products of `f` over all primes `p ≤ B` converge to
`L * ∏ p ∈ S, f p` if and only if the products over the primes `p ≤ B` outside `S` converge to
`L`. -/
theorem tendsto_prod_primesLE_filter_notMem_iff {G₀ : Type*} [CommGroupWithZero G₀]
    [TopologicalSpace G₀] [SeparatelyContinuousMul G₀] {f : ℕ → G₀} (hS : ∀ p ∈ S, p.Prime)
    (hf : ∀ p ∈ S, f p ≠ 0) {L : G₀} :
    Tendsto (fun B : ℕ ↦ ∏ p ∈ primesLE B, f p) atTop (𝓝 (L * ∏ p ∈ S, f p)) ↔
      Tendsto (fun B : ℕ ↦ ∏ p ∈ primesLE B with p ∉ S, f p) atTop (𝓝 L) := by
  have heq : (fun B : ℕ ↦ ∏ p ∈ primesLE B, f p) =ᶠ[atTop]
      fun B ↦ (∏ p ∈ primesLE B with p ∉ S, f p) * ∏ p ∈ S, f p := by
    filter_upwards [eventually_subset_primesLE hS] with B hB
    rw [← sdiff_eq_filter, prod_sdiff hB]
  rw [tendsto_congr' heq]
  exact ((Homeomorph.mulRight₀ _ (prod_ne_zero_iff.mpr hf)).isInducing.tendsto_nhds_iff).symm

end FiniteDeletion

end Nat

namespace TauCeti

open Nat

/-- A uniform bound on consecutive gaps of an infinite subset of the natural
numbers gives a point in each of `(x-M,x]` and `(x,x+M]`. Only gaps starting in
`[b,x]` are needed, provided that this interval contains a point of the set. -/
theorem exists_mem_Ioc_of_nth_gap_le {P : ℕ → Prop} (hP : (Set.ofPred P).Infinite)
    {b x M : ℝ} (hstart : ∃ r : ℕ, P r ∧ b ≤ r ∧ (r : ℝ) ≤ x)
    (hgap : ∀ n : ℕ, b ≤ (nth P n : ℝ) → (nth P n : ℝ) ≤ x →
      (nth P (n + 1) : ℝ) - nth P n ≤ M) :
    (∃ p : ℕ, P p ∧ x - M < p ∧ (p : ℝ) ≤ x) ∧
    (∃ q : ℕ, P q ∧ x < q ∧ (q : ℝ) ≤ x + M) := by
  classical
  obtain ⟨r, hr, hbr, hrx⟩ := hstart
  obtain ⟨n, hn, hp', hq'⟩ := (nth_strictMono hP).tendsto_atTop.exists_le_lt_succ
    (a := count P r) (x := ⌊x⌋₊) (by rw [nth_count hr]; exact le_floor hrx)
  have hpx := (le_floor_iff ((cast_nonneg r).trans hrx)).mp hp'
  have hxq : x < (nth P (n + 1) : ℝ) :=
    (lt_floor_add_one x).trans_le (by exact_mod_cast hq')
  have hp : b ≤ (nth P n : ℝ) :=
    hbr.trans (cast_le.mpr ((nth_count hr).ge.trans (nth_monotone hP hn)))
  have h := hgap n hp hpx
  exact ⟨⟨_, nth_mem_of_infinite hP n, by linarith, hpx⟩,
    ⟨_, nth_mem_of_infinite hP (n + 1), hxq, by linarith⟩⟩

/-- If an interval of length `K g(x)` contains more than `f(x)` primes for
all sufficiently large `x`, a single larger constant works for all `x ≥ 2`,
provided that `f` is increasing and `g` is bounded below by a positive constant
there. Use the interval at the threshold to cover smaller starting points. -/
theorem extend_primeCounting_lower {f g : ℝ → ℝ} {K c : ℝ}
    (hf : MonotoneOn f (Set.Ici 2)) (hc : 0 < c) (hg : ∀ x : ℝ, 2 ≤ x → c ≤ g x)
    (hK : 0 < K)
    (h : ∀ᶠ x : ℝ in atTop, f x <
      (primeCounting ⌊x + K * g x⌋₊ : ℝ) - primeCounting ⌊x⌋₊) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → f x <
      (primeCounting ⌊x + C * g x⌋₊ : ℝ) - primeCounting ⌊x⌋₊ := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  let B := X + K * g X
  let C := max K (B / c)
  have hC : 0 < C := hK.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hg₀ := hc.trans_le (hg x hx)
  rcases le_total X x with h₁ | h₁
  · refine (hX x h₁).trans_le (sub_le_sub_right ?_ _)
    exact cast_le.mpr (monotone_primeCounting (floor_mono (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hg₀.le) _)))
  · have hB : B ≤ x + C * g x :=
      ((div_le_iff₀ hc).mp (le_max_right _ _)).trans
        ((mul_le_mul_of_nonneg_left (hg x hx) hC.le).trans
          (le_add_of_nonneg_left (by linarith)))
    refine (hf hx (hx.trans h₁) h₁).trans_lt ((hX X le_rfl).trans_le ?_)
    exact sub_le_sub (cast_le.mpr (monotone_primeCounting (floor_mono hB)))
      (cast_le.mpr (monotone_primeCounting (floor_mono h₁)))

end TauCeti
