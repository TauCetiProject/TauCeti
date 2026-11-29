/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.Defs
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
Since distinct primes are coprime, this evaluates the pair sum of `x gcd(a₁, a₂) / max(a₁, a₂) + 1`
in the second moment of Burgess's method (`TauCeti/NumberTheory/Burgess/MultiplicativeEnergy.lean`).

## Main results

* `Nat.primesLE_filter_lt_eq_primesBelow_min`: filtering `Nat.primesLE n` by `· < k` gives
  `Nat.primesBelow (min (n + 1) k)`; `Nat.primesLE_filter_lt` is the case `k = n`.
* `Nat.Prime.card_primesLE_filter_lt`: for a prime `p ≤ n`, `π p - 1` primes `q ≤ n` are below `p`.
* `Nat.sum_sum_primesLE_filter_ne_max_eq`: the sum of `g (max a₁ a₂)` over the ordered pairs of
  distinct primes up to `n` is `2 • ∑_a (π a - 1) • g a`, the sum over the primes `a ≤ n`.
* `Nat.sum_sum_primesLE_filter_ne_gcd_div_max_eq`: the sum of `x gcd(a₁, a₂) / max(a₁, a₂) + 1`
  over the same pairs is `2 x ∑_a (π a - 1) / a + 2 ∑_a (π a - 1)`, with `π a - 1` in `ℕ`;
  `Nat.card_primesLE_mul_add_sum_sum_filter_ne_gcd_div_max_eq` adds `#(primesLE n) x = π n x`,
  which gives McGown's expression.
* `Nat.Prime.filter_dvd_primesLE`: the only prime `r ≤ n` divisible by a prime `p` is `p`.
* `Nat.primesBelow_eq_image_nth`, `Nat.primesLE_eq_image_nth`: the primes below a bound are the
  first primes in increasing order.
* `Nat.prod_primesLE_eq_prod_range_nth`: a product over the primes `p ≤ n` is the product over
  the first `π n` primes.
* `Nat.card_filter_Icc_prime`: the number of primes in `[l, u]` is `π(u) - π'(l)`.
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

/-- The sum over the ordered pairs of distinct primes `a₁, a₂ ≤ n` of
`x gcd(a₁, a₂) / max(a₁, a₂) + 1`: distinct primes are coprime, and `π a - 1` of the primes up to
`n` are below a prime `a ≤ n`, so it is `2 x ∑_a (π a - 1) / a + 2 ∑_a (π a - 1)`, the sums over
the primes `a ≤ n`. -/
theorem sum_sum_primesLE_filter_ne_gcd_div_max_eq {K : Type*} [DivisionSemiring K] (n : ℕ)
    (x : K) :
    ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁, (x * Nat.gcd a₁ a₂ / max a₁ a₂ + 1) =
      2 * x * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) / a +
        2 * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) := by
  -- Each term is `(π a - 1) (x / a + 1) = x (π a - 1) / a + (π a - 1)`; the natural number
  -- `π a - 1` commutes with `x`.
  have hterm (a : ℕ) : (primeCounting a - 1) • (x / a + 1) =
      x * (((primeCounting a - 1 : ℕ) : K) / a) + ((primeCounting a - 1 : ℕ) : K) := by
    rw [nsmul_eq_mul, mul_add, mul_one, ← mul_div_assoc, ← mul_div_assoc, Nat.cast_comm]
  calc ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁, (x * Nat.gcd a₁ a₂ / max a₁ a₂ + 1)
      = ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁,
          (fun m : ℕ ↦ x / m + 1) (max a₁ a₂) := by
        refine sum_congr rfl fun a₁ ha₁ ↦ sum_congr rfl fun a₂ ha₂ ↦ ?_
        obtain ⟨ha₂, hne⟩ := mem_filter.mp ha₂
        rw [(coprime_primes (prime_of_mem_primesLE ha₁) (prime_of_mem_primesLE ha₂)).mpr
          hne.symm, cast_one, mul_one]
    _ = 2 • ∑ a ∈ primesLE n, (primeCounting a - 1) • (x / a + 1) :=
        sum_sum_primesLE_filter_ne_max_eq n fun m : ℕ ↦ x / m + 1
    _ = 2 * x * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) / a +
          2 * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) := by
        simp only [hterm, sum_add_distrib, ← mul_sum, nsmul_eq_mul, cast_ofNat, mul_add, mul_assoc]

/-- McGown's expression for the primes up to `n`: `#(primesLE n) x` plus the sum over the ordered
pairs of distinct primes `a₁, a₂ ≤ n` of `x gcd(a₁, a₂) / max(a₁, a₂) + 1` is
`π n x + 2 x ∑_a (π a - 1) / a + 2 ∑_a (π a - 1)`, the sums over the primes `a ≤ n`. -/
theorem card_primesLE_mul_add_sum_sum_filter_ne_gcd_div_max_eq {K : Type*} [DivisionSemiring K]
    (n : ℕ) (x : K) :
    #(primesLE n) * x +
        ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁, (x * Nat.gcd a₁ a₂ / max a₁ a₂ + 1) =
      primeCounting n * x + 2 * x * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) / a +
        2 * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) := by
  rw [primesLE_card_eq_primeCounting, sum_sum_primesLE_filter_ne_gcd_div_max_eq, add_assoc]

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

/-- The number of primes in `[l, u]` is `π(u) - π'(l)`, with natural-number subtraction, where
`π'(l)` is the number of primes less than `l`. For `l > u` the interval is empty and both sides
are zero. -/
theorem card_filter_Icc_prime (l u : ℕ) :
    #{p ∈ Icc l u | p.Prime} = primeCounting u - primeCounting' l := by
  rw [primeCounting_eq_primeCounting'_succ, primeCounting', card_filter_Icc_eq_count_sub]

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
