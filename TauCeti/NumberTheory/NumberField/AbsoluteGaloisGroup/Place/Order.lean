/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# The rational order at a place of a fixed closure

Let `K` be a number field, `Ω` a field over `K`, `v` a finite place of `K` and `A` a valuation
subring of `Ω` lying over `v` (`ValuationSubring.LiesOver`). The rational order
`A.ordRat v : Ω → ℚ` measures the valuation of `A` in units of the `v`-adic valuation: if some
power `x ^ n`, `n > 0`, has the valuation of an element `y` of `K`, then
`A.ordRat v x = ord_v(y) / n`, where `ord_v(y) = -log (v y)` is the `v`-adic order of `y`. This is
well defined, as the valuation of `A` restricted to `K` is equivalent to the `v`-adic valuation.
On `K` the rational order is the `v`-adic order, and it is invariant under translating `A` and `x`
by automorphisms of `Ω` fixing `K`.

Call such a pair `(n, y)` a power witness for `x`. Every element `x` algebraic over `K` has one:
some positive power of `A.valuation x` is the valuation of an element of `K` (Mathlib's
`Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic`). If `A` lies over `v`, the rational
order is additive and reverses the order of valuations on nonzero elements with power witnesses.
So when every element of `Ω` has a power witness, for instance when `Ω` is algebraic over `K`,
the rational order extended by `⊤` at `0` is an additive valuation `ord_A : Ω → WithTop ℚ`. It is
equivalent to the valuation of `A`, is `-log (v x)` on `Kˣ` and `⊤` at `0`, and is normalised by
`ord_A(ϖ) = 1` for the uniformisers `ϖ` of `K` at `v`.

## Main definitions

* `ValuationSubring.ordRat A v x`: the rational order of `x` at `A`, normalised by `v`.
* `ValuationSubring.LiesOver.ordAddValuation`: when every element of `Ω` has a power witness, the
  rational order as an additive valuation `Ω → WithTop ℚ`.

## Main results

* `ValuationSubring.LiesOver.ordRat_eq`: if `A` lies over `v` and `x ^ n` (`n > 0`) has the
  valuation of `y ∈ K`, then `A.ordRat v x = -log (v y) / n`.
* `ValuationSubring.LiesOver.ordRat_algebraMap`: on `K`, the rational order is the `v`-adic order;
  `ValuationSubring.LiesOver.ordRat_eq_one_of_valuation_eq`: uniformisers at `v` have order `1`.
* `ValuationSubring.ordRat_congr`: the rational order only depends on the valuation.
* `ValuationSubring.exists_ordRat_eq`, `ValuationSubring.ordRat_of_not_exists`: the two branches of
  the definition, for any `A`.
* `ValuationSubring.ordRat_pointwise_smul_smul`: `(g • A).ordRat v (g • x) = A.ordRat v x` for
  every `g` acting on `Ω` by ring automorphisms fixing `K`.
* `ValuationSubring.LiesOver.ordRat_le_ordRat_iff_valuation_ge`: on nonzero elements with power
  witnesses, `ord_A(x) ≤ ord_A(y)` exactly when `A.valuation y ≤ A.valuation x`.
* `ValuationSubring.LiesOver.ordRat_mul`: `ord_A(x y) = ord_A(x) + ord_A(y)` on nonzero elements
  with power witnesses; `ValuationSubring.LiesOver.ordRat_inv`,
  `ValuationSubring.LiesOver.ordRat_pow`, `ValuationSubring.LiesOver.ordRat_zpow` hold for every
  element.
* `ValuationSubring.LiesOver.min_ordRat_le_ordRat_add`: the ultrametric inequality
  `min (ord_A(x)) (ord_A(y)) ≤ ord_A(x + y)`, for `x + y ≠ 0` and `x`, `y`, `x + y` with power
  witnesses.
* `ValuationSubring.LiesOver.ordAddValuation_def`,
  `ValuationSubring.LiesOver.ordAddValuation_apply`,
  `ValuationSubring.LiesOver.ordAddValuation_algebraMap`: the additive valuation is `⊤` at `0` and
  the rational order elsewhere; on `K` it is `-log (v x)` on `Kˣ` and `⊤` at `0`.
* `ValuationSubring.LiesOver.ordAddValuation_le_ordAddValuation_iff_valuation_ge`,
  `ValuationSubring.LiesOver.isEquiv_toValuation_ordAddValuation`,
  `ValuationSubring.LiesOver.mem_iff_ordAddValuation_nonneg`,
  `ValuationSubring.LiesOver.valuationSubring_toValuation_ordAddValuation`: the additive valuation
  is equivalent to the valuation of `A`, and `A` consists of the elements of nonnegative order.
* `ValuationSubring.LiesOver.eq_ordAddValuation`: it is the only additive valuation with values in
  `WithTop ℚ` equivalent to the valuation of `A` and equal to the `v`-adic order on `Kˣ`.
* `ValuationSubring.LiesOver.ordAddValuation_smul_algEquiv`: it is invariant under translating `A`
  and `x` by a `K`-automorphism `g` of `Ω`: its value for `g • A` at `g x` is its value for `A` at
  `x`.

## Implementation notes

The value of `A.ordRat v x` is chosen among the rationals `-log (v y) / n` attached to the pairs
`(n, y)` with `n > 0` and `A.valuation (x ^ n) = A.valuation y`, and is `0` when there is no such
pair. The definition makes no assumption on `A`; when `A` lies over `v` all these rationals agree
(`ValuationSubring.LiesOver.ordRat_eq`). Every `x` algebraic over `K` admits such a pair, so only
transcendental elements can lack a power witness and trigger the fallback branch; a value `0` does
not by itself indicate either branch. The statements about products and sums therefore assume
power witnesses, and `ValuationSubring.LiesOver.ordAddValuation` assumes one for every element of
`Ω`. The order of `0` is the junk value `0` (`ValuationSubring.ordRat_zero`); the additive
valuation replaces it by `⊤`.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer (1999), Chapter II, §8, for
  the extensions of valuations to algebraic extensions.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II, §2.

## Provenance

The order and its statements follow `New.ordRat`, `New.IsPlaceOver.ordRat_ofBase` and
`New.IsPlaceOver.ordRat_smul` in `src/Lib/ClassField/Places/LocalFields.lean` and
`src/Lib/ClassField/Places/DecompositionCompletion.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted, not copied**: there the order is chosen
on the henselian local field fixed by the decomposition group of `A`, through its uniformisers;
here it is defined from the valuation of `A` and the `v`-adic valuation directly, so it needs no
local field theory, and the invariance holds for any `A`.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ValuationSubring

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

variable [NumberField K]

open Classical in
/-- **The rational order at a place, normalised by `v`.** If some power `x ^ n`, `n > 0`, has the
same `A`-valuation as an element `y` of `K`, then `A.ordRat v x` is one of the rationals
`-log (v y) / n`, the `v`-adic order of `y` divided by `n`; otherwise it is `0`. When `A` lies over
`v` these rationals all agree (`ValuationSubring.LiesOver.ordRat_eq`), and `A.ordRat v` is the
`v`-adic order on `K` (`ValuationSubring.LiesOver.ordRat_algebraMap`). -/
noncomputable def ordRat (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)) (x : Ω) : ℚ :=
  if h : ∃ q : ℚ, ∃ n : ℕ, 0 < n ∧ ∃ y : K,
      A.valuation (x ^ n) = A.valuation (algebraMap K Ω y) ∧
        q = -((v.valuation K y).log : ℚ) / n then h.choose else 0

variable {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 K)}

/-- If some pair `(n, y)` describes the valuation of `x`, the value of `A.ordRat v x` comes from
such a pair. This holds for any `A`; when `A` lies over `v`, use
`ValuationSubring.LiesOver.ordRat_eq` instead. -/
theorem exists_ordRat_eq (v : HeightOneSpectrum (𝓞 K)) {x : Ω} {n : ℕ} (hn : 0 < n) {y : K}
    (hxy : A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : K, A.valuation (x ^ m) = A.valuation (algebraMap K Ω z) ∧
      A.ordRat v x = -((v.valuation K z).log : ℚ) / m := by
  have hP : ∃ q : ℚ, ∃ m : ℕ, 0 < m ∧ ∃ z : K,
      A.valuation (x ^ m) = A.valuation (algebraMap K Ω z) ∧
        q = -((v.valuation K z).log : ℚ) / m :=
    ⟨-((v.valuation K y).log : ℚ) / n, n, hn, y, hxy, rfl⟩
  rw [ordRat, dite_eq_left hP]
  exact hP.choose_spec

/-- If no pair `(n, y)` describes the valuation of `x`, its rational order is the junk value `0`. -/
theorem ordRat_of_not_exists {x : Ω}
    (hx : ¬ ∃ n : ℕ, 0 < n ∧ ∃ y : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)) :
    A.ordRat v x = 0 := by
  exact dite_eq_right fun ⟨_, n, hn, y, hxy, _⟩ ↦ hx ⟨n, hn, y, hxy⟩

/-- The rational order only sees which pairs `(n, y)` describe the valuation: if the same pairs
describe `x` at `A` and `x'` at `A'`, the rational orders agree. -/
private theorem ordRat_eq_ordRat_of_iff {A' : ValuationSubring Ω} {x x' : Ω}
    (h : ∀ (n : ℕ) (y : K), A.valuation (x ^ n) = A.valuation (algebraMap K Ω y) ↔
      A'.valuation (x' ^ n) = A'.valuation (algebraMap K Ω y)) :
    A.ordRat v x = A'.ordRat v x' := by
  -- `simp` cannot rewrite the condition of the dependent `if`, so rewrite the whole predicate.
  have hP : (fun q : ℚ ↦ ∃ n : ℕ, 0 < n ∧ ∃ y : K,
      A.valuation (x ^ n) = A.valuation (algebraMap K Ω y) ∧
        q = -((v.valuation K y).log : ℚ) / n) =
      fun q : ℚ ↦ ∃ n : ℕ, 0 < n ∧ ∃ y : K,
        A'.valuation (x' ^ n) = A'.valuation (algebraMap K Ω y) ∧
          q = -((v.valuation K y).log : ℚ) / n := by
    simp only [h]
  unfold ordRat
  rw [hP]

/-- Over `v`, two pairs `(n, y)` and `(m, z)` describing the valuation of `x` give the same
rational. -/
private theorem LiesOver.div_eq_div (h : A.LiesOver v) {x : Ω} {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {y z : K} (hy : A.valuation (x ^ n) = A.valuation (algebraMap K Ω y))
    (hz : A.valuation (x ^ m) = A.valuation (algebraMap K Ω z)) :
    -((v.valuation K y).log : ℚ) / n = -((v.valuation K z).log : ℚ) / m := by
  -- `y ^ m` and `z ^ n` both have the valuation of `x ^ (n * m)` at `A`, hence at `v`.
  have hA : A.valuation (algebraMap K Ω (y ^ m)) = A.valuation (algebraMap K Ω (z ^ n)) := by
    simp only [map_pow] at hy hz ⊢
    rw [← hy, ← hz, ← pow_mul, ← pow_mul, mul_comm n m]
  have hlog := congrArg WithZero.log ((h.isEquiv.eq_iff (r := y ^ m) (s := z ^ n)).1 hA)
  simp only [map_pow, WithZero.log_pow, nsmul_eq_mul] at hlog
  have hlog' : (m : ℚ) * (v.valuation K y).log = n * (v.valuation K z).log := by
    exact_mod_cast hlog
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 hn.ne') (Nat.cast_ne_zero.2 hm.ne')]
  linarith

/-- **The rational order from one power.** If `A` lies over `v` and `x ^ n`, `n > 0`, has the
valuation of `y ∈ K` at `A`, then the rational order of `x` is `-log (v y) / n`. -/
theorem LiesOver.ordRat_eq (h : A.LiesOver v) {x : Ω} {n : ℕ} (hn : 0 < n) {y : K}
    (hxy : A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)) :
    A.ordRat v x = -((v.valuation K y).log : ℚ) / n := by
  obtain ⟨m, hm, z, hz, hq⟩ := exists_ordRat_eq v hn hxy
  rw [hq]
  exact h.div_eq_div hm hn hz hxy

/-- **On `K`, the rational order is the `v`-adic order.** If `A` lies over `v`, the rational
order of an element `x` of `K` is `-log (v x)`; in particular uniformisers at `v` have order `1`
(`ValuationSubring.LiesOver.ordRat_eq_one_of_valuation_eq`). -/
theorem LiesOver.ordRat_algebraMap (h : A.LiesOver v) (x : K) :
    A.ordRat v (algebraMap K Ω x) = -((v.valuation K x).log : ℚ) := by
  have := h.ordRat_eq (x := algebraMap K Ω x) (y := x) one_pos (by rw [pow_one])
  rwa [Nat.cast_one, div_one] at this

/-- The rational order only depends on the valuation: elements with the same `A`-valuation have
the same rational order, for any `A`. -/
theorem ordRat_congr {x x' : Ω} (hx : A.valuation x = A.valuation x') :
    A.ordRat v x = A.ordRat v x' :=
  ordRat_eq_ordRat_of_iff fun n y ↦ by rw [map_pow, map_pow, hx]

/-- On `K`, a rational order is determined by the `v`-adic valuation: an element of `K` of
valuation `exp (-1)` at `v` (a uniformiser) has order `1`. -/
theorem LiesOver.ordRat_eq_one_of_valuation_eq (h : A.LiesOver v) {π : K}
    (hπ : v.valuation K π = WithZero.exp (-1)) : A.ordRat v (algebraMap K Ω π) = 1 := by
  rw [h.ordRat_algebraMap, hπ, WithZero.log_exp]
  norm_num

/-- If `A` lies over `v`, the rational order of `1` is `0`. -/
@[simp]
theorem LiesOver.ordRat_one (h : A.LiesOver v) : A.ordRat v 1 = 0 := by
  simpa using h.ordRat_algebraMap 1

/-- The rational order of `0` is the junk value `0` (the order of `0` would be `∞`). -/
@[simp]
theorem ordRat_zero : A.ordRat v 0 = 0 := by
  obtain ⟨m, hm, z, hz, hq⟩ := exists_ordRat_eq (A := A) v (x := 0) (y := 0) one_pos (by simp)
  -- Only `0` has the valuation of `0 ^ m = 0`.
  have hz0 : z = 0 := by
    have hz' := hz.symm
    simpa [zero_pow hm.ne'] using hz'
  simp [hq, hz0]

/-- **Invariance of the rational order.** For `g` acting on `Ω` by ring automorphisms fixing `K`,
the rational order of `g • x` at the place `g • A` is that of `x` at `A`. -/
@[simp]
theorem ordRat_pointwise_smul_smul {G : Type*} [Group G] [MulSemiringAction G Ω]
    [SMulCommClass G K Ω]
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)) (g : G) (x : Ω) :
    (g • A).ordRat v (g • x) = A.ordRat v x := by
  -- The pairs `(n, y)` describing `g • x` at `g • A` are those describing `x` at `A`.
  have key (n : ℕ) (y : K) :
      (g • A).valuation ((g • x) ^ n) = (g • A).valuation (algebraMap K Ω y) ↔
        A.valuation (x ^ n) = A.valuation (algebraMap K Ω y) := by
    rw [← smul_pow', ← valuation_pointwise_smul_smul_eq_iff A g, smul_algebraMap]
  exact ordRat_eq_ordRat_of_iff key

/-! ### The order on elements with a power witness -/

omit [NumberField K] in
/-- Raising a pair `(n, a)` describing the valuation of `x` to the power `k` gives the pair
`(n k, a ^ k)`. -/
private theorem valuation_pow_mul_eq {x : Ω} {n : ℕ} {a : K}
    (hxa : A.valuation (x ^ n) = A.valuation (algebraMap K Ω a)) (k : ℕ) :
    A.valuation (x ^ (n * k)) = A.valuation (algebraMap K Ω (a ^ k)) := by
  rw [pow_mul, map_pow, hxa, ← map_pow, ← map_pow]

omit [NumberField K] in
/-- Two nonzero elements described by pairs `(n, a)` and `(m, b)` are described at the common
exponent `n m`, by nonzero elements of `K`; if `A` lies over `v`, both rational orders are then
computed by `ValuationSubring.LiesOver.ordRat_eq` at that exponent. -/
private theorem exists_common_pow {x y : Ω}
    (hx : ∃ n : ℕ, 0 < n ∧ ∃ a : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω a))
    (hy : ∃ n : ℕ, 0 < n ∧ ∃ b : K, A.valuation (y ^ n) = A.valuation (algebraMap K Ω b))
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      A.valuation (x ^ N) = A.valuation (algebraMap K Ω a) ∧
      A.valuation (y ^ N) = A.valuation (algebraMap K Ω b) := by
  obtain ⟨n, hn, a, ha⟩ := hx
  obtain ⟨m, hm, b, hb⟩ := hy
  -- Only `0` has the valuation of `0`, so `a` and `b` are nonzero.
  have ha0 : a ≠ 0 := by rintro rfl; simp [hx0, hn.ne'] at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp [hy0, hm.ne'] at hb
  refine ⟨n * m, Nat.mul_pos hn hm, a ^ m, b ^ n, pow_ne_zero m ha0, pow_ne_zero n hb0,
    valuation_pow_mul_eq ha m, ?_⟩
  rw [mul_comm]
  exact valuation_pow_mul_eq hb n

/-- **The rational order reverses the order of valuations.** Let `A` lie over `v`, and let `x`
and `y` be nonzero elements some positive powers of which have the valuations of elements of `K`
(for elements algebraic over `K`, such powers are given by
`Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic`). Then `ord_A(x) ≤ ord_A(y)` exactly
when `A.valuation y ≤ A.valuation x`. -/
theorem LiesOver.ordRat_le_ordRat_iff_valuation_ge (h : A.LiesOver v) {x y : Ω}
    (hx : ∃ n : ℕ, 0 < n ∧ ∃ a : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω a))
    (hy : ∃ n : ℕ, 0 < n ∧ ∃ b : K, A.valuation (y ^ n) = A.valuation (algebraMap K Ω b))
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    A.ordRat v x ≤ A.ordRat v y ↔ A.valuation y ≤ A.valuation x := by
  obtain ⟨N, hN, a, b, ha0, hb0, ha, hb⟩ := exists_common_pow hx hy hx0 hy0
  calc A.ordRat v x ≤ A.ordRat v y ↔ (v.valuation K).ord a ≤ (v.valuation K).ord b := by
        rw [h.ordRat_eq hN ha, h.ordRat_eq hN hb, ← Int.cast_neg, ← Int.cast_neg,
          ← Valuation.ord_def, ← Valuation.ord_def,
          div_le_div_iff_of_pos_right (by exact_mod_cast hN), Int.cast_le]
    _ ↔ v.valuation K b ≤ v.valuation K a := by
        rw [← not_lt, Valuation.ord_lt_ord_iff_valuation_gt _ ((Valuation.ne_zero_iff _).2 hb0)
          ((Valuation.ne_zero_iff _).2 ha0), not_lt]
    _ ↔ A.valuation (y ^ N) ≤ A.valuation (x ^ N) := by
        rw [ha, hb]
        exact h.isEquiv.le_iff_le.symm
    _ ↔ A.valuation y ≤ A.valuation x := by
        simp only [map_pow]
        exact pow_le_pow_iff_left₀ zero_le zero_le hN.ne'

/-- If `A` lies over `v`, nonzero elements some positive powers of which have the valuations of
elements of `K` have the same rational order exactly when they have the same valuation. -/
theorem LiesOver.ordRat_eq_ordRat_iff_valuation_eq (h : A.LiesOver v) {x y : Ω}
    (hx : ∃ n : ℕ, 0 < n ∧ ∃ a : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω a))
    (hy : ∃ n : ℕ, 0 < n ∧ ∃ b : K, A.valuation (y ^ n) = A.valuation (algebraMap K Ω b))
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    A.ordRat v x = A.ordRat v y ↔ A.valuation x = A.valuation y := by
  refine ⟨fun hxy ↦ le_antisymm ?_ ?_, ordRat_congr⟩
  · exact (h.ordRat_le_ordRat_iff_valuation_ge hy hx hy0 hx0).1 hxy.ge
  · exact (h.ordRat_le_ordRat_iff_valuation_ge hx hy hx0 hy0).1 hxy.le

/-- **The rational order is additive.** If `A` lies over `v`, then
`ord_A(x y) = ord_A(x) + ord_A(y)` for nonzero elements `x` and `y` some positive powers of which
have the valuations of elements of `K`, for instance for nonzero elements algebraic over `K`. -/
theorem LiesOver.ordRat_mul (h : A.LiesOver v) {x y : Ω}
    (hx : ∃ n : ℕ, 0 < n ∧ ∃ a : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω a))
    (hy : ∃ n : ℕ, 0 < n ∧ ∃ b : K, A.valuation (y ^ n) = A.valuation (algebraMap K Ω b))
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    A.ordRat v (x * y) = A.ordRat v x + A.ordRat v y := by
  obtain ⟨N, hN, a, b, ha0, hb0, ha, hb⟩ := exists_common_pow hx hy hx0 hy0
  have hab : A.valuation ((x * y) ^ N) = A.valuation (algebraMap K Ω (a * b)) := by
    simp only [mul_pow, map_mul, ha, hb]
  simp only [h.ordRat_eq hN hab, h.ordRat_eq hN ha, h.ordRat_eq hN hb, ← Int.cast_neg,
    ← Valuation.ord_def,
    Valuation.ord_mul _ ((Valuation.ne_zero_iff _).2 ha0) ((Valuation.ne_zero_iff _).2 hb0),
    Int.cast_add, add_div]

/-- If `A` lies over `v`, then `ord_A(x⁻¹) = -ord_A(x)` for every `x`. -/
@[simp]
theorem LiesOver.ordRat_inv (h : A.LiesOver v) (x : Ω) : A.ordRat v x⁻¹ = -A.ordRat v x := by
  -- The pair `(n, y)` describes `x` exactly when `(n, y⁻¹)` describes `x⁻¹`.
  have key (n : ℕ) (y : K) : A.valuation (x⁻¹ ^ n) = A.valuation (algebraMap K Ω y⁻¹) ↔
      A.valuation (x ^ n) = A.valuation (algebraMap K Ω y) := by
    simp only [inv_pow, map_inv₀, inv_inj]
  by_cases hx : ∃ n : ℕ, 0 < n ∧ ∃ y : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)
  · obtain ⟨n, hn, y, hxy⟩ := hx
    rw [h.ordRat_eq hn ((key n y).2 hxy), h.ordRat_eq hn hxy, ← Int.cast_neg, ← Int.cast_neg,
      ← Valuation.ord_def, ← Valuation.ord_def, Valuation.ord_inv, Int.cast_neg, neg_div]
  · refine (ordRat_of_not_exists fun ⟨n, hn, y, hxy⟩ ↦ hx ⟨n, hn, y⁻¹, ?_⟩).trans
      (by rw [ordRat_of_not_exists hx, neg_zero])
    rwa [← key, inv_inv]

/-- If `A` lies over `v`, then `ord_A(x ^ k) = k ord_A(x)` for every `x`. -/
@[simp]
theorem LiesOver.ordRat_pow (h : A.LiesOver v) (x : Ω) (k : ℕ) :
    A.ordRat v (x ^ k) = k * A.ordRat v x := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [h.ordRat_one]
  by_cases hx : ∃ n : ℕ, 0 < n ∧ ∃ y : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)
  · obtain ⟨n, hn, y, hxy⟩ := hx
    have hxy' : A.valuation ((x ^ k) ^ n) = A.valuation (algebraMap K Ω (y ^ k)) := by
      rw [pow_right_comm, ← pow_mul]
      exact valuation_pow_mul_eq hxy k
    rw [h.ordRat_eq hn hxy', h.ordRat_eq hn hxy, ← Int.cast_neg, ← Int.cast_neg,
      ← Valuation.ord_def, ← Valuation.ord_def, Valuation.ord_pow, Int.cast_mul, Int.cast_natCast,
      mul_div_assoc]
  · -- A pair `(n, y)` for `x ^ k` is the pair `(k n, y)` for `x`.
    have hx' : ¬ ∃ n : ℕ, 0 < n ∧ ∃ y : K,
        A.valuation ((x ^ k) ^ n) = A.valuation (algebraMap K Ω y) := by
      rintro ⟨n, hn, y, hxy⟩
      exact hx ⟨k * n, Nat.mul_pos hk hn, y, by rwa [pow_mul]⟩
    rw [ordRat_of_not_exists hx, ordRat_of_not_exists hx', mul_zero]

/-- If `A` lies over `v`, then `ord_A(x ^ k) = k ord_A(x)` for every integer `k`. -/
@[simp]
theorem LiesOver.ordRat_zpow (h : A.LiesOver v) (x : Ω) (k : ℤ) :
    A.ordRat v (x ^ k) = k * A.ordRat v x := by
  cases k with
  | ofNat k => simp [h.ordRat_pow]
  | negSucc k =>
    rw [zpow_negSucc, h.ordRat_inv, h.ordRat_pow, Int.negSucc_eq]
    push_cast
    ring

/-- **The ultrametric inequality for the rational order.** If `A` lies over `v`, then
`min (ord_A(x)) (ord_A(y)) ≤ ord_A(x + y)` whenever `x + y ≠ 0` and some positive powers of `x`,
`y` and `x + y` have the valuations of elements of `K`, for instance for `x` and `y` algebraic
over `K`. The condition `x + y ≠ 0` is needed: the junk value `ord_A(0) = 0` can lie below both
orders. -/
theorem LiesOver.min_ordRat_le_ordRat_add (h : A.LiesOver v) {x y : Ω}
    (hx : ∃ n : ℕ, 0 < n ∧ ∃ a : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω a))
    (hy : ∃ n : ℕ, 0 < n ∧ ∃ b : K, A.valuation (y ^ n) = A.valuation (algebraMap K Ω b))
    (hxy : ∃ n : ℕ, 0 < n ∧ ∃ c : K,
      A.valuation ((x + y) ^ n) = A.valuation (algebraMap K Ω c))
    (hxy0 : x + y ≠ 0) :
    min (A.ordRat v x) (A.ordRat v y) ≤ A.ordRat v (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [min_le_iff, h.ordRat_le_ordRat_iff_valuation_ge hx hxy hx0 hxy0,
    h.ordRat_le_ordRat_iff_valuation_ge hy hxy hy0 hxy0]
  exact A.valuation.map_add' x y

/-! ### The additive valuation -/

open Classical in
/-- **The additive valuation of a place over `v`.** Let `A` lie over `v`, and suppose that every
element of `Ω` has a positive power with the valuation of an element of `K`; when `Ω` is algebraic
over `K`, `Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic` provides these powers. Then
the rational order `A.ordRat v`, extended by `⊤` at `0`, is an additive valuation of `Ω` with
values in `WithTop ℚ`, normalised by `v`: on `Kˣ` it is the `v`-adic order
(`ValuationSubring.LiesOver.ordAddValuation_algebraMap`), so uniformisers at `v` have order `1`,
and it is equivalent to the valuation of `A`
(`ValuationSubring.LiesOver.ordAddValuation_le_ordAddValuation_iff_valuation_ge`). -/
noncomputable def LiesOver.ordAddValuation (h : A.LiesOver v)
    (hΩ : ∀ z : Ω, ∃ n : ℕ, 0 < n ∧ ∃ a : K, A.valuation (z ^ n) = A.valuation (algebraMap K Ω a)) :
    AddValuation Ω (WithTop ℚ) :=
  AddValuation.of (fun x ↦ if x = 0 then ⊤ else (A.ordRat v x : WithTop ℚ)) (by simp)
    (by simp [h.ordRat_one])
    (fun x y ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      by_cases hxy0 : x + y = 0
      · simp [hxy0]
      simp only [hx0, hy0, hxy0, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
      exact h.min_ordRat_le_ordRat_add (hΩ x) (hΩ y) (hΩ (x + y)) hxy0)
    (fun x y ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      simp only [mul_eq_zero, hx0, hy0, or_self, ↓reduceIte, ← WithTop.coe_add,
        h.ordRat_mul (hΩ x) (hΩ y) hx0 hy0])

variable (hΩ : ∀ z : Ω, ∃ n : ℕ, 0 < n ∧ ∃ a : K,
  A.valuation (z ^ n) = A.valuation (algebraMap K Ω a))

open Classical in
/-- The additive valuation of a place over `v` is `⊤` at `0` and the rational order elsewhere. -/
theorem LiesOver.ordAddValuation_def (h : A.LiesOver v) (x : Ω) :
    h.ordAddValuation hΩ x = if x = 0 then ⊤ else (A.ordRat v x : WithTop ℚ) := by
  simp [LiesOver.ordAddValuation]

/-- The additive valuation of a place over `v` is the rational order on nonzero elements. -/
@[simp]
theorem LiesOver.ordAddValuation_apply (h : A.LiesOver v) {x : Ω} (hx : x ≠ 0) :
    h.ordAddValuation hΩ x = A.ordRat v x := by
  simp [h.ordAddValuation_def, hx]

open Classical in
/-- On `K`, the additive valuation of a place over `v` is the `v`-adic order: it is
`-log (v x)` on `Kˣ` and `⊤` at `0`. -/
theorem LiesOver.ordAddValuation_algebraMap (h : A.LiesOver v) (x : K) :
    h.ordAddValuation hΩ (algebraMap K Ω x) =
      if x = 0 then ⊤ else ((-(v.valuation K x).log : ℚ) : WithTop ℚ) := by
  split_ifs with hx
  · simp [hx]
  · rw [h.ordAddValuation_apply hΩ ((map_ne_zero _).2 hx), h.ordRat_algebraMap]

/-- The additive valuation of a place over `v` reverses the order of the valuation of `A`. -/
theorem LiesOver.ordAddValuation_le_ordAddValuation_iff_valuation_ge (h : A.LiesOver v)
    (x y : Ω) :
    h.ordAddValuation hΩ x ≤ h.ordAddValuation hΩ y ↔ A.valuation y ≤ A.valuation x := by
  by_cases hy0 : y = 0
  · simp [hy0]
  by_cases hx0 : x = 0
  · simp [hx0, hy0]
  rw [h.ordAddValuation_apply hΩ hx0, h.ordAddValuation_apply hΩ hy0, WithTop.coe_le_coe,
    h.ordRat_le_ordRat_iff_valuation_ge (hΩ x) (hΩ y) hx0 hy0]

/-- The additive valuation of a place over `v`, read as a valuation, is equivalent to the valuation
of `A`. -/
theorem LiesOver.isEquiv_toValuation_ordAddValuation (h : A.LiesOver v) :
    (h.ordAddValuation hΩ).toValuation.IsEquiv A.valuation := fun x y ↦ by
  rw [AddValuation.toValuation_le_toValuation_iff,
    h.ordAddValuation_le_ordAddValuation_iff_valuation_ge]

/-- The elements of `A` are those of nonnegative order. -/
theorem LiesOver.mem_iff_ordAddValuation_nonneg (h : A.LiesOver v) {x : Ω} :
    x ∈ A ↔ 0 ≤ h.ordAddValuation hΩ x := by
  rw [← AddValuation.map_one (h.ordAddValuation hΩ),
    h.ordAddValuation_le_ordAddValuation_iff_valuation_ge, map_one, valuation_le_one_iff]

/-- The valuation subring of the additive valuation of a place over `v` is `A`. -/
@[simp]
theorem LiesOver.valuationSubring_toValuation_ordAddValuation (h : A.LiesOver v) :
    (h.ordAddValuation hΩ).toValuation.valuationSubring = A := by
  ext x
  rw [Valuation.mem_valuationSubring_iff, ← map_one (h.ordAddValuation hΩ).toValuation,
    AddValuation.toValuation_le_toValuation_iff, AddValuation.map_one,
    ← h.mem_iff_ordAddValuation_nonneg hΩ]

/-- **Uniqueness of the additive valuation.** An additive valuation `w : Ω → WithTop ℚ` that is
equivalent to the valuation of `A` and is the `v`-adic order on `Kˣ` is the additive valuation of
the place `A` over `v`. -/
theorem LiesOver.eq_ordAddValuation (h : A.LiesOver v) (w : AddValuation Ω (WithTop ℚ))
    (hw : w.toValuation.IsEquiv A.valuation)
    (hK : ∀ a : K, a ≠ 0 → w (algebraMap K Ω a) = ((-(v.valuation K a).log : ℚ) : WithTop ℚ)) :
    w = h.ordAddValuation hΩ := by
  refine AddValuation.ext fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  obtain ⟨n, hn, a, ha⟩ := hΩ z
  have ha0 : a ≠ 0 := by rintro rfl; simp [hz, hn.ne'] at ha
  -- `w` takes the same value at `z ^ n` and at `a`, as it is equivalent to the valuation of `A`.
  have hwa : n • w z = ((-(v.valuation K a).log : ℚ) : WithTop ℚ) := by
    rw [← hK a ha0, ← AddValuation.map_pow]
    simpa [AddValuation.toValuation_apply, -AddValuation.map_pow] using hw.eq_iff.2 ha
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff w).2 hz)
  rw [← hq, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at hwa
  rw [← hq, h.ordAddValuation_apply hΩ hz, h.ordRat_eq hn ha, WithTop.coe_inj, ← hwa,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

/-- **Invariance of the additive valuation.** For a `K`-automorphism `g` of `Ω`, the additive
valuation of the place `g • A` at `g x` is that of `A` at `x`. -/
theorem LiesOver.ordAddValuation_smul_algEquiv (h : A.LiesOver v) (g : Ω ≃ₐ[K] Ω)
    (hΩ' : ∀ z : Ω, ∃ n : ℕ, 0 < n ∧ ∃ a : K,
      (g • A).valuation (z ^ n) = (g • A).valuation (algebraMap K Ω a)) (x : Ω) :
    (h.smul_algEquiv (g := g)).ordAddValuation hΩ' (g x) = h.ordAddValuation hΩ x := by
  rw [LiesOver.ordAddValuation_def, LiesOver.ordAddValuation_def, ← AlgEquiv.smul_def,
    ordRat_pointwise_smul_smul, smul_eq_zero_iff_eq]

end ValuationSubring
