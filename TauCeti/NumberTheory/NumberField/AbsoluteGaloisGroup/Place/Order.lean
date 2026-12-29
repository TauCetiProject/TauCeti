/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over

import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Valuation.Algebraic

/-!
# The rational order at a place of a fixed closure

Let `K` be a number field, `Ω` a field over `K`, `v` a finite place of `K` and `A` a valuation
subring of `Ω` lying over `v` (`ValuationSubring.LiesOver`). The rational order
`A.ordRat v : Ω → ℚ` measures the valuation of `A` in units of the `v`-adic valuation: if some
power `x ^ n`, `n > 0`, has the valuation of an element `y` of `K`, then
`A.ordRat v x = ord_v(y) / n`, where `ord_v(y) = -log (v y)` is the `v`-adic order of `y`. This is
well defined, as the valuation of `A` restricted to `K` is equivalent to the `v`-adic valuation.
On `K` the rational order is the `v`-adic order, and it is invariant under translating `A` and `x`
by automorphisms of `Ω` fixing `K`. In a tower of number fields `K ⊆ L`, if `A` lies over a
prime `w` of `L`, its order normalized by `w` is the order normalized by the prime below `w`
multiplied by the ramification index.

## Main definitions

* `ValuationSubring.ordRat A v x`: the rational order of `x` at `A`, normalised by `v`.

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
* `ValuationSubring.LiesOver.ordRat_eq_ramificationIdx_mul`: when `A` lies over `w` in an extension,
  changing the base prime to `w` multiplies the rational order by the ramification index.
* `ValuationSubring.LiesOver.ordRat_eq_of_ramificationIdx_eq_one`: when `A` lies over `w` and the
  ramification index is one, the rational orders at `w` and at the prime below agree.

## Implementation notes

The value of `A.ordRat v x` is chosen among the rationals `-log (v y) / n` attached to the pairs
`(n, y)` with `n > 0` and `A.valuation (x ^ n) = A.valuation y`, and is `0` when there is no such
pair. The definition makes no assumption on `A`; when `A` lies over `v` all these rationals agree
(`ValuationSubring.LiesOver.ordRat_eq`). For `Ω` algebraic over `K` every `x` admits such a pair,
since the value group of `A` restricted to a finite extension of `K` contains that of `A ∩ K` with
finite index (`Valuation.isFiniteRelIndex_valueGroup_comap`); this, and the additivity of the order
on `Ωˣ` that follows from it, are not proved here.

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
local field theory, and the invariance holds for any `A`. The comparison when the ramification
index is one also appears in `New.IsPlaceOver.ramification_in_tower` in the latter source.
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

section Tower

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [Algebra L Ω]
  [IsScalarTower K L Ω] {w : HeightOneSpectrum (𝓞 L)}

/-- In a tower of number fields `K ⊆ L` below `Ω`, suppose `A` lies over a prime `w` of `L`. The
rational order normalized by `w` is `e(w/v)` times the order normalized by the prime `v` below
`w`. -/
theorem LiesOver.ordRat_eq_ramificationIdx_mul (h : A.LiesOver w) (x : Ω) :
    A.ordRat w x = (w.asIdeal.ramificationIdx (𝓞 K) : ℚ) * A.ordRat (w.under (𝓞 K)) x := by
  by_cases hx : ∃ n : ℕ, 0 < n ∧ ∃ y : K,
      A.valuation (x ^ n) = A.valuation (algebraMap K Ω y)
  · obtain ⟨n, hn, y, hy⟩ := hx
    have hyL : A.valuation (x ^ n) = A.valuation (algebraMap L Ω (algebraMap K L y)) := by
      simpa only [← IsScalarTower.algebraMap_apply] using hy
    rw [h.ordRat_eq hn hyL, (h.under (K := K)).ordRat_eq hn hy]
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := by
      rw [HeightOneSpectrum.under_asIdeal]
      infer_instance
    have hlog := congrArg WithZero.log ((w.under (𝓞 K)).valuation_liesOver L w y)
    rw [WithZero.log_pow, nsmul_eq_mul] at hlog
    have hlog' : ((w.valuation L (algebraMap K L y)).log : ℚ) =
        (w.asIdeal.ramificationIdx (𝓞 K) : ℚ) * ((w.under (𝓞 K)).valuation K y).log := by
      exact_mod_cast hlog.symm
    rw [hlog', ← mul_neg, mul_div_assoc]
  · have hL : ¬ ∃ n : ℕ, 0 < n ∧ ∃ z : L,
        A.valuation (x ^ n) = A.valuation (algebraMap L Ω z) := by
      rintro ⟨n, hn, z, hz⟩
      -- Any power witness over `L` gives one over `K`, since `L` is algebraic over `K`.
      have hz_alg : IsAlgebraic K (algebraMap L Ω z) :=
        (Algebra.IsAlgebraic.isAlgebraic (R := K) z).algebraMap
      obtain ⟨m, y, hm, -, hy⟩ :=
        A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hz_alg
      exact hx ⟨n * m, Nat.mul_pos hn hm, y, by rw [pow_mul, map_pow, hz, hy]⟩
    rw [ordRat_of_not_exists hL, ordRat_of_not_exists hx, mul_zero]

/-- If `A` lies over a prime `w` of ramification index one, the rational orders normalized by `w`
and by the prime below `w` agree. -/
theorem LiesOver.ordRat_eq_of_ramificationIdx_eq_one (h : A.LiesOver w)
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) (x : Ω) :
    A.ordRat w x = A.ordRat (w.under (𝓞 K)) x := by
  simpa only [he, Nat.cast_one, one_mul] using h.ordRat_eq_ramificationIdx_mul (K := K) x

end Tower

end ValuationSubring
