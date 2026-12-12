/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import Mathlib.RingTheory.Valuation.Algebraic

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

Every element `x` algebraic over `K` has such a power: the ultrametric inequality, applied to the
vanishing sum `p(x) = 0` for the minimal polynomial `p` of `x`, makes two of its terms have the
same valuation (Mathlib's `Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic`). On the
nonzero elements algebraic over `K` the rational order is therefore additive and reverses the
order of valuations, so for `Ω` algebraic over `K` it is an additive valuation `ord_A` of `Ω` with
values in `ℚ`, equivalent to the valuation of `A` and normalised by `ord_A(ϖ) = 1` for the
uniformisers `ϖ` of `K` at `v`.

## Main definitions

* `ValuationSubring.ordRat A v x`: the rational order of `x` at `A`, normalised by `v`.
* `ValuationSubring.LiesOver.ordAddValuation`: for `Ω` algebraic over `K`, the rational order as
  an additive valuation `Ω → WithTop ℚ`.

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
* `ValuationSubring.LiesOver.ordRat_le_ordRat_iff`: on nonzero algebraic elements,
  `ord_A(x) ≤ ord_A(y)` exactly when `A.valuation y ≤ A.valuation x`.
* `ValuationSubring.LiesOver.ordRat_mul`: `ord_A(x y) = ord_A(x) + ord_A(y)` on nonzero algebraic
  elements; `ValuationSubring.LiesOver.ordRat_inv`, `ValuationSubring.LiesOver.ordRat_pow`,
  `ValuationSubring.LiesOver.ordRat_zpow` hold for every element.
* `ValuationSubring.LiesOver.min_ordRat_le_ordRat_add`: the ultrametric inequality.
* `ValuationSubring.LiesOver.ordAddValuation_apply`,
  `ValuationSubring.LiesOver.ordAddValuation_algebraMap`,
  `ValuationSubring.LiesOver.ordAddValuation_le_ordAddValuation_iff`,
  `ValuationSubring.LiesOver.isEquiv_toValuation_ordAddValuation`: the additive valuation is
  the rational order on nonzero elements, the `v`-adic order on `K`, and equivalent to the
  valuation of `A`.

## Implementation notes

The value of `A.ordRat v x` is chosen among the rationals `-log (v y) / n` attached to the pairs
`(n, y)` with `n > 0` and `A.valuation (x ^ n) = A.valuation y`, and is `0` when there is no such
pair. The definition makes no assumption on `A`; when `A` lies over `v` all these rationals agree
(`ValuationSubring.LiesOver.ordRat_eq`). Every `x` algebraic over `K` admits such a pair, so the
junk value only occurs at transcendental elements; the statements about products and sums
therefore assume the elements algebraic, and `ValuationSubring.LiesOver.ordAddValuation` assumes
`Ω` algebraic over `K`.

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

/-! ### The order on algebraic elements -/

omit [NumberField K] in
/-- Two elements algebraic over `K` have a common power exponent at which both valuations at `A`
come from `K`, by Mathlib's `Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic`; so their
rational orders are computed by `ValuationSubring.LiesOver.ordRat_eq` at the same exponent. -/
private theorem exists_valuation_pow_eq_of_isAlgebraic₂ (A : ValuationSubring Ω) {x y : Ω}
    (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) :
    ∃ N : ℕ, 0 < N ∧ ∃ a b : K, A.valuation (x ^ N) = A.valuation (algebraMap K Ω a) ∧
      A.valuation (y ^ N) = A.valuation (algebraMap K Ω b) := by
  obtain ⟨n, a, hn, -, ha⟩ := A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  obtain ⟨m, b, hm, -, hb⟩ := A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hy
  refine ⟨n * m, Nat.mul_pos hn hm, a ^ m, b ^ n, ?_, ?_⟩
  · rw [pow_mul, map_pow, map_pow, ha, map_pow, map_pow]
  · rw [mul_comm n m, pow_mul, map_pow, map_pow, hb, map_pow, map_pow]

omit [NumberField K] in
/-- An element of `K` whose image has the valuation of a nonzero power is nonzero. -/
private theorem ne_zero_of_valuation_pow_eq {x : Ω} (hx : x ≠ 0) {n : ℕ} {y : K}
    (hxy : A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)) : y ≠ 0 := by
  rintro rfl
  simp [hx] at hxy

/-- **The rational order reverses the order of valuations.** If `A` lies over `v`, then for
nonzero elements `x` and `y` algebraic over `K`, `ord_A(x) ≤ ord_A(y)` exactly when
`A.valuation y ≤ A.valuation x`. -/
theorem LiesOver.ordRat_le_ordRat_iff (h : A.LiesOver v) {x y : Ω} (hx : IsAlgebraic K x)
    (hy : IsAlgebraic K y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    A.ordRat v x ≤ A.ordRat v y ↔ A.valuation y ≤ A.valuation x := by
  obtain ⟨N, hN, a, b, ha, hb⟩ := exists_valuation_pow_eq_of_isAlgebraic₂ A hx hy
  have ha0 : v.valuation K a ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (ne_zero_of_valuation_pow_eq hx0 ha)
  have hb0 : v.valuation K b ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (ne_zero_of_valuation_pow_eq hy0 hb)
  -- Both orders are computed at the exponent `N`; compare the `v`-adic logarithms, then the
  -- valuations at `v`, at `A` (as `A` lies over `v`), and finally their `N`-th roots.
  rw [h.ordRat_eq hN ha, h.ordRat_eq hN hb, div_le_div_iff_of_pos_right (by exact_mod_cast hN),
    neg_le_neg_iff, Int.cast_le, WithZero.log_le_log hb0 ha0, ← h.isEquiv.le_iff_le,
    Valuation.comap_apply, Valuation.comap_apply, ← ha, ← hb, map_pow, map_pow,
    pow_le_pow_iff_left₀ zero_le zero_le hN.ne']

/-- If `A` lies over `v`, nonzero elements algebraic over `K` have the same rational order
exactly when they have the same valuation. -/
theorem LiesOver.ordRat_eq_ordRat_iff (h : A.LiesOver v) {x y : Ω} (hx : IsAlgebraic K x)
    (hy : IsAlgebraic K y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    A.ordRat v x = A.ordRat v y ↔ A.valuation x = A.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, h.ordRat_le_ordRat_iff hx hy hx0 hy0,
    h.ordRat_le_ordRat_iff hy hx hy0 hx0, and_comm]

/-- **The rational order is additive.** If `A` lies over `v`, then
`ord_A(x y) = ord_A(x) + ord_A(y)` for nonzero elements `x` and `y` algebraic over `K`. -/
theorem LiesOver.ordRat_mul (h : A.LiesOver v) {x y : Ω} (hx : IsAlgebraic K x)
    (hy : IsAlgebraic K y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    A.ordRat v (x * y) = A.ordRat v x + A.ordRat v y := by
  obtain ⟨N, hN, a, b, ha, hb⟩ := exists_valuation_pow_eq_of_isAlgebraic₂ A hx hy
  have ha0 : v.valuation K a ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (ne_zero_of_valuation_pow_eq hx0 ha)
  have hb0 : v.valuation K b ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (ne_zero_of_valuation_pow_eq hy0 hb)
  have hab : A.valuation ((x * y) ^ N) = A.valuation (algebraMap K Ω (a * b)) := by
    rw [mul_pow, map_mul, ha, hb, map_mul, map_mul]
  rw [h.ordRat_eq hN hab, h.ordRat_eq hN ha, h.ordRat_eq hN hb, map_mul, WithZero.log_mul ha0 hb0]
  push_cast
  ring

/-- If `A` lies over `v`, then `ord_A(x⁻¹) = -ord_A(x)` for every `x`. -/
@[simp]
theorem LiesOver.ordRat_inv (h : A.LiesOver v) (x : Ω) : A.ordRat v x⁻¹ = -A.ordRat v x := by
  by_cases hx : ∃ n : ℕ, 0 < n ∧ ∃ y : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)
  · obtain ⟨n, hn, y, hxy⟩ := hx
    have hxy' : A.valuation (x⁻¹ ^ n) = A.valuation (algebraMap K Ω y⁻¹) := by
      rw [inv_pow, map_inv₀, hxy, map_inv₀, map_inv₀]
    rw [h.ordRat_eq hn hxy', h.ordRat_eq hn hxy, map_inv₀, WithZero.log_inv]
    push_cast
    ring
  · -- A pair `(n, y)` for `x⁻¹` would give the pair `(n, y⁻¹)` for `x`.
    have hx' : ¬ ∃ n : ℕ, 0 < n ∧ ∃ y : K,
        A.valuation (x⁻¹ ^ n) = A.valuation (algebraMap K Ω y) := by
      rintro ⟨n, hn, y, hxy⟩
      refine hx ⟨n, hn, y⁻¹, ?_⟩
      rw [map_inv₀, map_inv₀, ← hxy, inv_pow, map_inv₀, inv_inv]
    rw [ordRat_of_not_exists hx, ordRat_of_not_exists hx', neg_zero]

/-- If `A` lies over `v`, then `ord_A(x ^ k) = k ord_A(x)` for every `x`. -/
@[simp]
theorem LiesOver.ordRat_pow (h : A.LiesOver v) (x : Ω) (k : ℕ) :
    A.ordRat v (x ^ k) = k * A.ordRat v x := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [h.ordRat_one]
  by_cases hx : ∃ n : ℕ, 0 < n ∧ ∃ y : K, A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)
  · obtain ⟨n, hn, y, hxy⟩ := hx
    have hxy' : A.valuation ((x ^ k) ^ n) = A.valuation (algebraMap K Ω (y ^ k)) := by
      rw [← pow_mul, mul_comm, pow_mul, map_pow, hxy, map_pow, map_pow]
    rw [h.ordRat_eq hn hxy', h.ordRat_eq hn hxy, map_pow, WithZero.log_pow, nsmul_eq_mul]
    push_cast
    ring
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
`min (ord_A(x)) (ord_A(y)) ≤ ord_A(x + y)` for elements `x` and `y` algebraic over `K` with
`x + y ≠ 0`. -/
theorem LiesOver.min_ordRat_le_ordRat_add (h : A.LiesOver v) {x y : Ω} (hx : IsAlgebraic K x)
    (hy : IsAlgebraic K y) (hxy0 : x + y ≠ 0) :
    min (A.ordRat v x) (A.ordRat v y) ≤ A.ordRat v (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hxy : IsAlgebraic K (x + y) := (hx.isIntegral.add hy.isIntegral).isAlgebraic
  rcases le_total (A.valuation y) (A.valuation x) with hle | hle
  · refine min_le_of_left_le ((h.ordRat_le_ordRat_iff hx hxy hx0 hxy0).2 ?_)
    exact (A.valuation.map_add x y).trans (max_le le_rfl hle)
  · refine min_le_of_right_le ((h.ordRat_le_ordRat_iff hy hxy hy0 hxy0).2 ?_)
    exact (A.valuation.map_add x y).trans (max_le hle le_rfl)

open Classical in
/-- **The additive valuation of a place over `v`.** If `Ω` is algebraic over `K` and `A` lies
over `v`, the rational order `A.ordRat v`, extended by `⊤` at `0`, is an additive valuation of `Ω`
with values in `ℚ`, normalised by `v`: it is the `v`-adic order on `K`
(`ValuationSubring.LiesOver.ordAddValuation_algebraMap`), so uniformisers at `v` have order
`1`, and it is equivalent to the valuation of `A`
(`ValuationSubring.LiesOver.ordAddValuation_le_ordAddValuation_iff`). -/
noncomputable def LiesOver.ordAddValuation [Algebra.IsAlgebraic K Ω] (h : A.LiesOver v) :
    AddValuation Ω (WithTop ℚ) :=
  AddValuation.of (fun x ↦ if x = 0 then ⊤ else (A.ordRat v x : WithTop ℚ)) (by simp)
    (by simp [h.ordRat_one])
    (fun x y ↦ by
      have alg := Algebra.IsAlgebraic.isAlgebraic (R := K) (A := Ω)
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      by_cases hxy0 : x + y = 0
      · simp [hxy0]
      simp only [hx0, hy0, hxy0, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
      exact h.min_ordRat_le_ordRat_add (alg x) (alg y) hxy0)
    (fun x y ↦ by
      have alg := Algebra.IsAlgebraic.isAlgebraic (R := K) (A := Ω)
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      simp only [mul_eq_zero, hx0, hy0, or_self, ↓reduceIte, ← WithTop.coe_add,
        h.ordRat_mul (alg x) (alg y) hx0 hy0])

/-- The additive valuation of a place over `v` is the rational order on nonzero elements. -/
@[simp]
theorem LiesOver.ordAddValuation_apply [Algebra.IsAlgebraic K Ω] (h : A.LiesOver v) {x : Ω}
    (hx : x ≠ 0) : h.ordAddValuation x = A.ordRat v x := by
  simp [LiesOver.ordAddValuation, hx]

/-- On `K`, the additive valuation of a place over `v` is the `v`-adic order. -/
theorem LiesOver.ordAddValuation_algebraMap [Algebra.IsAlgebraic K Ω] (h : A.LiesOver v)
    {x : K} (hx : x ≠ 0) :
    h.ordAddValuation (algebraMap K Ω x) = ((-(v.valuation K x).log : ℚ) : WithTop ℚ) := by
  rw [h.ordAddValuation_apply ((map_ne_zero _).2 hx), h.ordRat_algebraMap]

/-- The additive valuation of a place over `v` is equivalent to the valuation of `A`. -/
theorem LiesOver.ordAddValuation_le_ordAddValuation_iff [Algebra.IsAlgebraic K Ω]
    (h : A.LiesOver v) (x y : Ω) :
    h.ordAddValuation x ≤ h.ordAddValuation y ↔ A.valuation y ≤ A.valuation x := by
  have alg := Algebra.IsAlgebraic.isAlgebraic (R := K) (A := Ω)
  by_cases hy0 : y = 0
  · simp [hy0]
  by_cases hx0 : x = 0
  · simp [hx0, hy0]
  rw [h.ordAddValuation_apply hx0, h.ordAddValuation_apply hy0, WithTop.coe_le_coe,
    h.ordRat_le_ordRat_iff (alg x) (alg y) hx0 hy0]

/-- The additive valuation of a place over `v`, read as a valuation, is equivalent to the valuation
of `A`. -/
theorem LiesOver.isEquiv_toValuation_ordAddValuation [Algebra.IsAlgebraic K Ω]
    (h : A.LiesOver v) : h.ordAddValuation.toValuation.IsEquiv A.valuation := fun x y ↦ by
  rw [AddValuation.toValuation_apply, AddValuation.toValuation_apply, Multiplicative.ofAdd_le,
    OrderDual.toDual_le_toDual, h.ordAddValuation_le_ordAddValuation_iff]

end ValuationSubring
