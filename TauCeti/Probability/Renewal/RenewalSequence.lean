/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Probability.Renewal.Measure

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.Renewal.Lattice.Blackwell

/-!
# Discrete renewal sequences and their convergence

For a sequence `p : ℕ → R` in a semiring `R`, its **renewal sequence** `u = renewalSeq p : ℕ → R`
is defined recursively by `u 0 = 1` and `u (n + 1) = ∑_{1 ≤ s ≤ n + 1} p s * u (n + 1 - s)`. The
entry `p 0` never enters the recursion. Over a commutative semiring, `renewalSeq p` is the
fundamental solution of the discrete renewal equation `b t = g t + ∑_{1 ≤ s ≤ t} p s * b (t - s)`:
every solution has the explicit form `b t = ∑_{j ≤ t} g j * renewalSeq p (t - j)`
(`TauCeti.eq_sum_mul_renewalSeq`).

For any measure `ν` on `ℕ` with `ν {0} = 0`, the singleton masses of its renewal measure
`ν.renewalMeasure` coincide with `renewalSeq (fun s => ν {s})` in `ℝ≥0∞`
(`TauCeti.renewalMeasure_singleton_eq_renewalSeq`). Pushing `ν` forward to `ℝ≥0` connects discrete
renewal sequences directly to Tau Ceti's lattice renewal theorem
(`MeasureTheory.Measure.IsLatticeSpan.tendsto_renewalMeasure_real_mul`), yielding the
Erdős–Feller–Pollard renewal theorem on `ℕ`: for a probability law `p` on the positive integers
with period `d = Nat.setGcd {s | 0 < p s}` and extended mean
`μ = ∑' s, (s : ℝ≥0∞) * ENNReal.ofReal (p s) ∈ (0, ∞]`, the renewal sequence satisfies
`0 ≤ u n ≤ 1`, vanishes whenever `¬ d ∣ n`, and converges along multiples of `d` to
`d * μ⁻¹.toReal` (interpreted as `0` when `μ = ∞`).

## Main definitions

* `TauCeti.renewalSeq p`: the discrete renewal sequence of `p : ℕ → R`.

## Main statements

* `TauCeti.renewalSeq_succ_eq_sum_range`, `TauCeti.renewalSeq_succ_eq_sum_Icc`,
  `TauCeti.renewalSeq_eq_ite_add_sum_Icc`: recursion identities for `renewalSeq`.
* `TauCeti.renewalSeq_congr`, `TauCeti.map_renewalSeq`, `TauCeti.renewalSeq_mul_pow`,
  `TauCeti.renewalSeq_single_one`: congruence on positive indices, compatibility with ring
  homomorphisms, exponential tilting, and the geometric renewal sequence.
* `TauCeti.sum_mul_renewalSeq_eq_add_sum_Icc`, `TauCeti.eq_sum_mul_renewalSeq`: existence and
  uniqueness of solutions to the discrete renewal equation over a commutative semiring.
* `TauCeti.renewalSeq_nonneg`, `TauCeti.renewalSeq_le_one_of_sum_le_one`,
  `TauCeti.renewalSeq_le_one`: nonnegativity and the upper bound `≤ 1`.
* `TauCeti.renewalSeq_eq_zero_of_not_dvd`: vanishing off multiples of any common divisor `d` of
  the positive support of `p`.
* `TauCeti.renewalMeasure_singleton_eq_renewalSeq`,
  `TauCeti.renewalMeasure_real_singleton_eq_renewalSeq`: identification of `renewalSeq` with the
  singleton masses of `MeasureTheory.Measure.renewalMeasure` on `ℕ`.
* `TauCeti.tendsto_renewalSeq_mul`, `TauCeti.tendsto_renewalSeq`: convergence of
  `renewalSeq p (d * n)` to `d * μ⁻¹.toReal`, together with bounds and off-period vanishing.
* `TauCeti.tendsto_renewalSeq_sub_ite_dvd`, `TauCeti.tendsto_renewalSeq_of_setGcd_eq_one`,
  `TauCeti.tendsto_renewalSeq_of_infinite_mean`, `TauCeti.tendsto_renewalSeq_mul_of_hasSum_mean`:
  full periodic asymptotics, the aperiodic case `d = 1`, the infinite-mean limit `0`, and the
  finite-mean division form `d / μ`.

## References

* Gerold Alsmeyer, *Renewal, Recurrence and Regeneration*, lecture notes, Münster (2010),
  Section 3.1, Theorem 3.1.1, pp. 65–66.
* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third
  edition (1968), Chapter XIII, Section 3.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti

section Basic

variable {R : Type*}

/-- The **renewal sequence** of `p : ℕ → R`: `u 0 = 1` and
`u (n + 1) = ∑_{1 ≤ s ≤ n + 1} p s * u (n + 1 - s)`. The value `p 0` is unused. -/
def renewalSeq [Semiring R] (p : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => ∑ s : Fin (n + 1), p (s + 1) * renewalSeq p (n - s)
decreasing_by omega

/-- The zeroth term of any renewal sequence is `1`. -/
@[simp]
theorem renewalSeq_zero [Semiring R] (p : ℕ → R) : renewalSeq p 0 = 1 := by
  rw [renewalSeq]

/-- The defining recursion of a renewal sequence indexed over `Fin (n + 1)`. -/
theorem renewalSeq_succ [Semiring R] (p : ℕ → R) (n : ℕ) :
    renewalSeq p (n + 1) = ∑ s : Fin (n + 1), p (s + 1) * renewalSeq p (n - s) := by
  rw [renewalSeq]

/-- The recursion of a renewal sequence written as a sum over `Finset.range (n + 1)`. -/
theorem renewalSeq_succ_eq_sum_range [Semiring R] (p : ℕ → R) (n : ℕ) :
    renewalSeq p (n + 1) = ∑ s ∈ range (n + 1), p (s + 1) * renewalSeq p (n - s) := by
  rw [renewalSeq_succ, Fin.sum_univ_eq_sum_range (fun s => p (s + 1) * renewalSeq p (n - s))]

/-- The recursion of a renewal sequence written as a sum over `Finset.Icc 1 (n + 1)`. -/
theorem renewalSeq_succ_eq_sum_Icc [Semiring R] (p : ℕ → R) (n : ℕ) :
    renewalSeq p (n + 1) = ∑ s ∈ Icc 1 (n + 1), p s * renewalSeq p (n + 1 - s) := by
  rw [renewalSeq_succ_eq_sum_range]
  refine sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_range] at hs
    simp only [mem_Icc]
    omega
  · intro s hs
    simp only [mem_Icc] at hs
    simp only [mem_range]
    omega
  · intro s _
    omega
  · intro s hs
    simp only [mem_Icc] at hs
    omega
  · intro s _
    rw [Nat.add_sub_add_right]

/-- Unified renewal equation for `renewalSeq p` valid at every `n : ℕ`, including `n = 0`. -/
theorem renewalSeq_eq_ite_add_sum_Icc [Semiring R] (p : ℕ → R) (n : ℕ) :
    renewalSeq p n = (if n = 0 then 1 else 0) + ∑ s ∈ Icc 1 n, p s * renewalSeq p (n - s) := by
  cases n with
  | zero => simp
  | succ n => simp [renewalSeq_succ_eq_sum_Icc]

/-- Two sequences that agree on all positive indices have the same renewal sequence. -/
theorem renewalSeq_congr [Semiring R] {p q : ℕ → R} (h : ∀ s, 0 < s → p s = q s) (n : ℕ) :
    renewalSeq p n = renewalSeq q n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [renewalSeq_succ_eq_sum_range, renewalSeq_succ_eq_sum_range]
      refine sum_congr rfl fun s _ => ?_
      have hlt : m - s < m + 1 := by omega
      rw [h (s + 1) (Nat.succ_pos s), ih (m - s) hlt]

/-- Ring homomorphisms commute with `renewalSeq`. -/
theorem map_renewalSeq {S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : ℕ → R) (n : ℕ) :
    f (renewalSeq p n) = renewalSeq (fun s => f (p s)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [renewalSeq_succ_eq_sum_range, renewalSeq_succ_eq_sum_range, map_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [map_mul, ih (m - s) (by omega)]

/-- Exponential tilting `p s ↦ p s * c ^ s` multiplies `renewalSeq p n` by `c ^ n`. -/
theorem renewalSeq_mul_pow [CommSemiring R] (p : ℕ → R) (c : R) (n : ℕ) :
    renewalSeq (fun s => p s * c ^ s) n = renewalSeq p n * c ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [renewalSeq_succ_eq_sum_range, renewalSeq_succ_eq_sum_range, sum_mul]
      refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      have hexp : s + 1 + (m - s) = m + 1 := by omega
      rw [ih (m - s) (by omega)]
      calc
        p (s + 1) * c ^ (s + 1) * (renewalSeq p (m - s) * c ^ (m - s))
            = p (s + 1) * renewalSeq p (m - s) * (c ^ (s + 1) * c ^ (m - s)) := by ring
        _ = p (s + 1) * renewalSeq p (m - s) * c ^ (m + 1) := by rw [← pow_add, hexp]

/-- For a point weight `c` at age `1` (`p 1 = c` and `p s = 0` for `s ≥ 2`), the renewal sequence
is the geometric sequence `n ↦ c ^ n`. -/
theorem renewalSeq_single_one [Semiring R] (c : R) (n : ℕ) :
    renewalSeq (fun s => if s = 1 then c else 0) n = c ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [renewalSeq_succ_eq_sum_range, sum_eq_single 0]
    · simp [ih, pow_succ']
    · intro s _ hs0
      simp [hs0]
    · simp

/-- If every positive index where `p` is nonzero is divisible by `d`, then `renewalSeq p n = 0`
whenever `¬ d ∣ n`. -/
theorem renewalSeq_eq_zero_of_not_dvd [Semiring R] {p : ℕ → R} {d : ℕ}
    (hd : ∀ s, 0 < s → p s ≠ 0 → d ∣ s) {n : ℕ} (hn : ¬ d ∣ n) :
    renewalSeq p n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact absurd (dvd_zero d) hn
    | succ m =>
      rw [renewalSeq_succ_eq_sum_range]
      refine sum_eq_zero fun s hs => ?_
      rw [mem_range] at hs
      by_cases hps : p (s + 1) = 0
      · simp [hps]
      · have hds : d ∣ s + 1 := hd (s + 1) (Nat.succ_pos s) hps
        have hndvd : ¬ d ∣ m - s := fun hdm => by
          have hsum : s + 1 + (m - s) = m + 1 := by omega
          exact hn (hsum ▸ dvd_add hds hdm)
        rw [ih (m - s) (by omega) hndvd, mul_zero]

/-- Swapping indices in the discrete renewal convolution sum. -/
private theorem sum_Icc_sum_range_swap [CommSemiring R] (p g : ℕ → R) (m : ℕ) :
    ∑ s ∈ Icc 1 (m + 1), p s * ∑ j ∈ range (m + 1 - s + 1), g j * renewalSeq p (m + 1 - s - j) =
      ∑ j ∈ range (m + 1), g j * ∑ s ∈ Icc 1 (m + 1 - j), p s * renewalSeq p (m + 1 - j - s) := by
  have hL :
      (∑ s ∈ Icc 1 (m + 1), p s *
          ∑ j ∈ range (m + 1 - s + 1), g j * renewalSeq p (m + 1 - s - j)) =
        ∑ s ∈ Icc 1 (m + 1), ∑ j ∈ range (m + 1),
          if j ≤ m + 1 - s then g j * (p s * renewalSeq p (m + 1 - s - j)) else 0 := by
    refine sum_congr rfl fun s hs => ?_
    rw [mem_Icc] at hs
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun j _ => by ring
    ext j
    simp only [mem_range, mem_filter]
    omega
  have hR :
      (∑ j ∈ range (m + 1), g j *
          ∑ s ∈ Icc 1 (m + 1 - j), p s * renewalSeq p (m + 1 - j - s)) =
        ∑ j ∈ range (m + 1), ∑ s ∈ Icc 1 (m + 1),
          if j ≤ m + 1 - s then g j * (p s * renewalSeq p (m + 1 - s - j)) else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun s _ => ?_
    · ext s
      simp only [mem_Icc, mem_filter]
      omega
    · rw [Nat.sub_right_comm]
  rw [hL, hR, sum_comm]

/-- Convolution of a forcing `g` with `renewalSeq p` solves the discrete renewal equation
`b t = g t + ∑_{1 ≤ s ≤ t} p s * b (t - s)`. -/
theorem sum_mul_renewalSeq_eq_add_sum_Icc [CommSemiring R] (p g : ℕ → R) (t : ℕ) :
    (∑ j ∈ range (t + 1), g j * renewalSeq p (t - j)) =
      g t + ∑ s ∈ Icc 1 t, p s * ∑ j ∈ range (t - s + 1), g j * renewalSeq p (t - s - j) := by
  cases t with
  | zero => simp
  | succ m =>
    rw [sum_Icc_sum_range_swap, sum_range_succ, Nat.sub_self, renewalSeq_zero, mul_one, add_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m + 1 - j ≠ 0)
    rw [hk, renewalSeq_succ_eq_sum_Icc]

/-- Uniqueness of solutions to the discrete renewal equation: every solution `b` of
`b t = g t + ∑_{1 ≤ s ≤ t} p s * b (t - s)` equals `∑_{j ≤ t} g j * renewalSeq p (t - j)`. -/
theorem eq_sum_mul_renewalSeq [CommSemiring R] {p g b : ℕ → R}
    (hb : ∀ t, b t = g t + ∑ s ∈ Icc 1 t, p s * b (t - s)) (t : ℕ) :
    b t = ∑ j ∈ range (t + 1), g j * renewalSeq p (t - j) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [hb t, sum_mul_renewalSeq_eq_add_sum_Icc]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [mem_Icc] at hs
    rw [ih (t - s) (by omega)]

end Basic

section Bounds

variable {R : Type*}

/-- A renewal sequence with nonnegative weights on positive indices is nonnegative. -/
theorem renewalSeq_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R] {p : ℕ → R}
    (hp : ∀ s, 0 < s → 0 ≤ p s) (n : ℕ) : 0 ≤ renewalSeq p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [renewalSeq_succ_eq_sum_range]
      exact sum_nonneg fun s _ =>
        mul_nonneg (hp (s + 1) (Nat.succ_pos s)) (ih (m - s) (by omega))

/-- If the weights on positive indices are nonnegative and all finite partial sums are at most `1`,
then every term of the renewal sequence is at most `1`. -/
theorem renewalSeq_le_one_of_sum_le_one [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {p : ℕ → R} (hp : ∀ s, 0 < s → 0 ≤ p s) (hsum : ∀ m, ∑ s ∈ range m, p (s + 1) ≤ 1) (n : ℕ) :
    renewalSeq p n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [renewalSeq_succ_eq_sum_range]
      calc
        ∑ s ∈ range (m + 1), p (s + 1) * renewalSeq p (m - s)
            ≤ ∑ s ∈ range (m + 1), p (s + 1) * 1 := by
              refine sum_le_sum fun s _ => ?_
              exact mul_le_mul_of_nonneg_left (ih (m - s) (by omega)) (hp (s + 1) (Nat.succ_pos s))
        _ = ∑ s ∈ range (m + 1), p (s + 1) := by simp
        _ ≤ 1 := hsum (m + 1)

/-- For a subprobability weight sequence `p` on the positive integers, `renewalSeq p n ≤ 1`. -/
theorem renewalSeq_le_one {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : Summable fun s => p (s + 1)) (hle : ∑' s, p (s + 1) ≤ 1) (n : ℕ) :
    renewalSeq p n ≤ 1 :=
  renewalSeq_le_one_of_sum_le_one hp
    (fun m => (hsum.sum_le_tsum (range m) fun s _ => hp (s + 1) (Nat.succ_pos s)).trans hle) n

/-- Converting a nonnegative real renewal sequence into `ℝ≥0∞` commutes with `renewalSeq`. -/
theorem ofReal_renewalSeq {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s) (n : ℕ) :
    ENNReal.ofReal (renewalSeq p n) = renewalSeq (fun s => ENNReal.ofReal (p s)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [renewalSeq_succ_eq_sum_range, renewalSeq_succ_eq_sum_range,
        ENNReal.ofReal_sum_of_nonneg fun s _ =>
          mul_nonneg (hp (s + 1) (Nat.succ_pos s)) (renewalSeq_nonneg hp (m - s))]
      refine sum_congr rfl fun s _ => ?_
      rw [ENNReal.ofReal_mul (hp (s + 1) (Nat.succ_pos s)), ih (m - s) (by omega)]

end Bounds

section MeasureBridge

/-- For any measure `ν` on `ℕ` with `ν {0} = 0`, the singleton masses of its renewal measure equal
`renewalSeq (fun s => ν {s})` in `ℝ≥0∞`. No finiteness assumption is needed. -/
theorem renewalMeasure_singleton_eq_renewalSeq (ν : Measure ℕ) (h0 : ν {0} = 0) (n : ℕ) :
    ν.renewalMeasure {n} = renewalSeq (fun s => ν {s}) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Measure.renewalMeasure_eq_dirac_add_conv, _root_.add_apply,
        Measure.conv_apply_singleton_nat]
      simp [h0]
    | succ m =>
      have hd : Measure.dirac (0 : ℕ) {m + 1} = 0 := by simp
      rw [Measure.renewalMeasure_eq_dirac_add_conv, _root_.add_apply,
        Measure.conv_apply_singleton_nat, hd, zero_add, sum_range_succ', h0, zero_mul, add_zero]
      simp only [Nat.add_sub_add_right, renewalSeq_succ_eq_sum_range]
      exact sum_congr rfl fun s _ => by rw [ih (m - s) (by omega)]

/-- Real-valued identification of `renewalSeq p` with the singleton masses of the renewal measure
of any measure `ν` on `ℕ` with `ν {0} = 0` and `ν {s} = ENNReal.ofReal (p s)` for `s > 0`. -/
theorem renewalMeasure_real_singleton_eq_renewalSeq {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    {ν : Measure ℕ} (h0 : ν {0} = 0) (hν : ∀ s, 0 < s → ν {s} = ENNReal.ofReal (p s)) (n : ℕ) :
    ν.renewalMeasure.real {n} = renewalSeq p n := by
  rw [measureReal_def, renewalMeasure_singleton_eq_renewalSeq ν h0 n, renewalSeq_congr hν n,
    ← ofReal_renewalSeq hp n, ENNReal.toReal_ofReal (renewalSeq_nonneg hp n)]

end MeasureBridge

section Limit

noncomputable section

/-- Dropping `0` from a predicate on natural numbers does not change its `Nat.setGcd`. -/
private theorem setGcd_pos_and_eq (P : ℕ → Prop) :
    Nat.setGcd {s | 0 < s ∧ P s} = Nat.setGcd {s | P s} := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_setGcd_iff.mpr fun m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact dvd_zero _
    · exact Nat.setGcd_dvd_of_mem ⟨hm0, hm⟩
  · exact Nat.dvd_setGcd_iff.mpr fun m hm => Nat.setGcd_dvd_of_mem hm.right

/-- The discrete step-size measure on `ℕ` attached to `p` on the positive integers. -/
private def stepMeasure (p : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun s : ℕ => ENNReal.ofReal (p (s + 1)) • Measure.dirac (s + 1)

private theorem stepMeasure_zero (p : ℕ → ℝ) : stepMeasure p {0} = 0 := by
  rw [stepMeasure, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_zero_iff]
  intro s
  simp [Measure.dirac_apply' _ (measurableSet_singleton 0)]

private theorem stepMeasure_succ (p : ℕ → ℝ) (s : ℕ) :
    stepMeasure p {s + 1} = ENNReal.ofReal (p (s + 1)) := by
  rw [stepMeasure, Measure.sum_apply _ (measurableSet_singleton (s + 1))]
  have hterm : (fun k : ℕ => (ENNReal.ofReal (p (k + 1)) • Measure.dirac (k + 1)) {s + 1}) =
      fun k : ℕ => if k = s then ENNReal.ofReal (p (s + 1)) else 0 := by
    funext k
    by_cases hk : k = s
    · subst hk
      simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
    · simp [hk, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [hterm, tsum_ite_eq]

private theorem isProbabilityMeasure_stepMeasure {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1) : IsProbabilityMeasure (stepMeasure p) := by
  refine ⟨?_⟩
  rw [stepMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => hp (s + 1) (Nat.succ_pos s)) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

private theorem map_stepMeasure_singleton (p : ℕ → ℝ) (m : ℕ) :
    ((stepMeasure p).map ((↑) : ℕ → ℝ≥0)) {(m : ℝ≥0)} = stepMeasure p {m} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext k
  simp

private theorem map_stepMeasure_renewalMeasure_real {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (m : ℕ) :
    ((stepMeasure p).map ((↑) : ℕ → ℝ≥0)).renewalMeasure.real {(m : ℝ≥0)} = renewalSeq p m := by
  have hmap := Measure.map_renewalMeasure (stepMeasure p) (Nat.castAddMonoidHom ℝ≥0)
    (measurable_of_countable _)
  have hcast : ⇑(Nat.castAddMonoidHom ℝ≥0) = ((↑) : ℕ → ℝ≥0) := rfl
  rw [hcast] at hmap
  rw [measureReal_def, ← hmap,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (((↑) : ℕ → ℝ≥0) ⁻¹' {(m : ℝ≥0)}) = {m} := by
    ext k
    simp
  rw [hpre, ← measureReal_def]
  exact renewalMeasure_real_singleton_eq_renewalSeq hp (stepMeasure_zero p)
    (fun s hs => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      exact stepMeasure_succ p k) m

private theorem isGreatest_isLatticeSpan_map_stepMeasure {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1) :
    let F := (stepMeasure p).map ((↑) : ℕ → ℝ≥0)
    IsGreatest {b | F.IsLatticeSpan b} (Nat.setGcd {s | 0 < p s} : ℝ≥0) := by
  intro F
  have : IsProbabilityMeasure (stepMeasure p) := isProbabilityMeasure_stepMeasure hp hsum
  have : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have h1 : F.IsLatticeSpan 1 := by
    refine ⟨one_pos, (ae_map_iff (measurable_of_countable _).aemeasurable
      (Set.countable_range _).measurableSet).mpr (Eventually.of_forall fun n => ⟨n, by simp⟩)⟩
  have hcompl : F {0}ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
    have hF0 : F {0} = 0 := by
      simpa using (map_stepMeasure_singleton p 0).trans (stepMeasure_zero p)
    simp [hF0]
  have hset : {n : ℕ | 0 < n ∧ 0 < F {(n : ℝ≥0) * 1}} = {s | 0 < s ∧ 0 < p s} := by
    ext n
    simp only [Set.mem_ofPred_eq, mul_one, F, map_stepMeasure_singleton]
    refine and_congr_right fun hn => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [stepMeasure_succ, ENNReal.ofReal_pos]
  have hmax := h1.isGreatest_setGcd_mul hcompl
  rw [hset, setGcd_pos_and_eq, mul_one] at hmax
  exact hmax

private theorem lintegral_map_stepMeasure (p : ℕ → ℝ) :
    ∫⁻ t, (t : ℝ≥0∞) ∂(stepMeasure p).map ((↑) : ℕ → ℝ≥0) =
      ∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s) := by
  rw [lintegral_map (by fun_prop) (measurable_of_countable _), lintegral_countable']
  refine tsum_congr fun s => ?_
  cases s with
  | zero => simp
  | succ k => simp [stepMeasure_succ]

/-- **Erdős–Feller–Pollard renewal theorem along multiples of the period.** For any sequence
`p : ℕ → ℝ` that is nonnegative on positive integers with `∑_{s ≥ 1} p s = 1` (the entry `p 0` is
unused), `renewalSeq p (d * n)` tends to `d * μ⁻¹.toReal`, where `d = Nat.setGcd {s | 0 < p s}`
and `μ = ∑' s, (s : ℝ≥0∞) * ENNReal.ofReal (p s) ∈ (0, ∞]`. Infinite mean gives limit `0`. -/
theorem tendsto_renewalSeq_mul {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1) :
    Tendsto (fun n => renewalSeq p (Nat.setGcd {s | 0 < p s} * n)) atTop
      (𝓝 (Nat.setGcd {s | 0 < p s} *
        (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal)) := by
  let F := (stepMeasure p).map ((↑) : ℕ → ℝ≥0)
  have : IsProbabilityMeasure (stepMeasure p) := isProbabilityMeasure_stepMeasure hp hsum
  have : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have hmax : IsGreatest {b | F.IsLatticeSpan b} (Nat.setGcd {s | 0 < p s} : ℝ≥0) :=
    isGreatest_isLatticeSpan_map_stepMeasure hp hsum
  have hlim := hmax.left.tendsto_renewalMeasure_real_mul hmax
  have hseq (n : ℕ) :
      F.renewalMeasure.real {(n : ℝ≥0) * (Nat.setGcd {s | 0 < p s} : ℝ≥0)} =
        renewalSeq p (Nat.setGcd {s | 0 < p s} * n) := by
    have hmul : (n : ℝ≥0) * (Nat.setGcd {s | 0 < p s} : ℝ≥0) =
        ((Nat.setGcd {s | 0 < p s} * n : ℕ) : ℝ≥0) := by
      push_cast
      ring
    rw [hmul]
    exact map_stepMeasure_renewalMeasure_real hp (Nat.setGcd {s | 0 < p s} * n)
  have hint : ∫⁻ t, (t : ℝ≥0∞) ∂F = ∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s) :=
    lintegral_map_stepMeasure p
  simpa only [hseq, hint, NNReal.coe_natCast] using hlim

/-- **The renewal theorem for renewal sequences.** For a probability law `p` on the positive
integers (`p s ≥ 0`, `p 0 = 0`, `HasSum p 1`) with period `d = Nat.setGcd {s | 0 < p s}` and
extended mean `μ = ∑' s, (s : ℝ≥0∞) * ENNReal.ofReal (p s)`, the renewal sequence lies in `[0, 1]`,
vanishes off multiples of `d`, and satisfies `renewalSeq p (d * n) → d * μ⁻¹.toReal`. -/
theorem tendsto_renewalSeq {p : ℕ → ℝ} (hp : ∀ s, 0 ≤ p s) (hp0 : p 0 = 0)
    (hsum : HasSum p 1) :
    (∀ n, 0 ≤ renewalSeq p n ∧ renewalSeq p n ≤ 1) ∧
      (∀ n, ¬ Nat.setGcd {s | 0 < p s} ∣ n → renewalSeq p n = 0) ∧
      Tendsto (fun n => renewalSeq p (Nat.setGcd {s | 0 < p s} * n)) atTop
        (𝓝 (Nat.setGcd {s | 0 < p s} *
          (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal)) := by
  have hp' : ∀ s, 0 < s → 0 ≤ p s := fun s _ => hp s
  have hsum' : HasSum (fun s => p (s + 1)) 1 := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum
    simpa [hp0] using h
  refine ⟨fun n => ⟨renewalSeq_nonneg hp' n, renewalSeq_le_one hp' hsum'.summable
    hsum'.tsum_eq.le n⟩, fun n hn => ?_, tendsto_renewalSeq_mul hp' hsum'⟩
  refine renewalSeq_eq_zero_of_not_dvd (fun s _ hps => ?_) hn
  exact Nat.setGcd_dvd_of_mem (lt_of_le_of_ne (hp s) hps.symm)

/-- **Aperiodic discrete renewal theorem.** When `Nat.setGcd {s | 0 < p s} = 1`, the full renewal
sequence `renewalSeq p n` converges to `μ⁻¹.toReal`. -/
theorem tendsto_renewalSeq_of_setGcd_eq_one {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1) (hd : Nat.setGcd {s | 0 < p s} = 1) :
    Tendsto (renewalSeq p) atTop
      (𝓝 (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal) := by
  simpa [hd] using tendsto_renewalSeq_mul hp hsum

/-- **Periodic discrete renewal asymptotics across all `n : ℕ`.** The difference between
`renewalSeq p n` and the `d`-periodic limit profile `if d ∣ n then d * μ⁻¹.toReal else 0` tends
to `0` as `n → ∞`. -/
theorem tendsto_renewalSeq_sub_ite_dvd {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1) :
    Tendsto (fun n : ℕ =>
      renewalSeq p n -
        if Nat.setGcd {s | 0 < p s} ∣ n then
          Nat.setGcd {s | 0 < p s} *
            (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal
        else 0) atTop (𝓝 0) := by
  set d := Nat.setGcd {s | 0 < p s}
  set L := (d : ℝ) * (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal
  have hdpos : 0 < d := by
    have hmax := isGreatest_isLatticeSpan_map_stepMeasure hp hsum
    exact Nat.cast_pos.mp hmax.left.pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_renewalSeq_mul hp hsum) ε hε
  refine ⟨d * N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases hdvd : d ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : N ≤ k := Nat.le_of_mul_le_mul_left hn hdpos
    have hdist := hN k hk
    rw [Real.dist_eq] at hdist
    simpa [d, L, dvd_mul_right] using hdist
  · have hzero : renewalSeq p n = 0 :=
      renewalSeq_eq_zero_of_not_dvd (fun s hs hps =>
        Nat.setGcd_dvd_of_mem (lt_of_le_of_ne (hp s hs) hps.symm)) hdvd
    simpa [d, hdvd, hzero] using hε

/-- The periodic limit `d * μ⁻¹.toReal` lies in `[0, 1]`. -/
theorem setGcd_mul_inv_mean_le_one {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1) :
    (Nat.setGcd {s | 0 < p s} : ℝ) *
      (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal ≤ 1 :=
  le_of_tendsto (tendsto_renewalSeq_mul hp hsum)
    (Eventually.of_forall fun _ => renewalSeq_le_one hp hsum.summable hsum.tsum_eq.le _)

/-- When the mean gap is infinite, the full renewal sequence converges to `0` regardless of
periodicity. -/
theorem tendsto_renewalSeq_of_infinite_mean {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1)
    (hinf : ∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s) = ⊤) :
    Tendsto (renewalSeq p) atTop (𝓝 0) := by
  simpa [hinf] using tendsto_renewalSeq_sub_ite_dvd hp hsum

/-- Finite-mean form of the discrete renewal theorem: when `∑ s * p s = μ` in `ℝ`,
`renewalSeq p (d * n) → d / μ`. -/
theorem tendsto_renewalSeq_mul_of_hasSum_mean {p : ℕ → ℝ} (hp : ∀ s, 0 < s → 0 ≤ p s)
    (hsum : HasSum (fun s => p (s + 1)) 1) {μ : ℝ}
    (hmean : HasSum (fun s : ℕ => (s : ℝ) * p s) μ) :
    Tendsto (fun n => renewalSeq p (Nat.setGcd {s | 0 < p s} * n)) atTop
      (𝓝 ((Nat.setGcd {s | 0 < p s} : ℝ) / μ)) := by
  have hnonneg : ∀ s : ℕ, 0 ≤ (s : ℝ) * p s := fun s => by
    cases s with
    | zero => simp
    | succ k => exact mul_nonneg (Nat.cast_nonneg _) (hp (k + 1) (Nat.succ_pos k))
  have hμ0 : 0 ≤ μ := hmean.nonneg hnonneg
  have htsum : (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s)) = ENNReal.ofReal μ := by
    have hterm : (fun s : ℕ => (s : ℝ≥0∞) * ENNReal.ofReal (p s)) =
        fun s : ℕ => ENNReal.ofReal ((s : ℝ) * p s) := by
      funext s
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg s), ENNReal.ofReal_natCast]
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hmean.summable, hmean.tsum_eq]
  have hlim := tendsto_renewalSeq_mul hp hsum
  rw [htsum, ENNReal.toReal_inv, ENNReal.toReal_ofReal hμ0, ← div_eq_mul_inv] at hlim
  exact hlim

end

end Limit

section Checks

/-! ### Concrete checks and sharpness examples -/

/-- Uniform law on `{1, 2}`: `u = 1, 1/2, 3/4, 5/8, 11/16, ...`, period `d = 1`, mean `μ = 3/2`,
and `renewalSeq p n → 2/3`. -/
example :
    let p : ℕ → ℝ := fun s => if s = 1 ∨ s = 2 then 1 / 2 else 0
    renewalSeq p 0 = 1 ∧ renewalSeq p 1 = 1 / 2 ∧ renewalSeq p 2 = 3 / 4 ∧
      renewalSeq p 3 = 5 / 8 ∧ renewalSeq p 4 = 11 / 16 ∧
      Nat.setGcd {s | 0 < p s} = 1 ∧ Tendsto (renewalSeq p) atTop (𝓝 (2 / 3)) := by
  intro p
  have hp : ∀ s, 0 < s → 0 ≤ p s := fun s _ => by dsimp only [p]; split_ifs <;> norm_num
  have hsum : HasSum (fun s => p (s + 1)) 1 := by
    have h : HasSum (fun s => p (s + 1)) (∑ s ∈ ({0, 1} : Finset ℕ), p (s + 1)) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [mem_insert, mem_singleton, not_or] at hs
        have h2 : s + 1 ≠ 2 := by omega
        simp [p, hs.left, h2]
    have hval : ∑ s ∈ ({0, 1} : Finset ℕ), p (s + 1) = 1 := by norm_num [p]
    rwa [hval] at h
  have hmean : HasSum (fun s : ℕ => (s : ℝ) * p s) (3 / 2) := by
    have h : HasSum (fun s : ℕ => (s : ℝ) * p s) (∑ s ∈ ({1, 2} : Finset ℕ), (s : ℝ) * p s) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [mem_insert, mem_singleton, not_or] at hs
        simp [p, hs.left, hs.right]
    have hval : ∑ s ∈ ({1, 2} : Finset ℕ), (s : ℝ) * p s = 3 / 2 := by norm_num [p]
    rwa [hval] at h
  have hd : Nat.setGcd {s | 0 < p s} = 1 :=
    Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem (s := {s | 0 < p s}) (by norm_num [p]))
  have hu1 : renewalSeq p 1 = 1 / 2 := by
    norm_num [p, renewalSeq_succ_eq_sum_range, sum_range_succ]
  have hu2 : renewalSeq p 2 = 3 / 4 := by
    norm_num [p, renewalSeq_succ_eq_sum_range, sum_range_succ, hu1]
  have hu3 : renewalSeq p 3 = 5 / 8 := by
    norm_num [p, renewalSeq_succ_eq_sum_range, sum_range_succ, hu1, hu2]
  have hu4 : renewalSeq p 4 = 11 / 16 := by
    norm_num [p, renewalSeq_succ_eq_sum_range, sum_range_succ, hu1, hu2, hu3]
  refine ⟨renewalSeq_zero p, hu1, hu2, hu3, hu4, hd, ?_⟩
  have hlim := tendsto_renewalSeq_mul_of_hasSum_mean hp hsum hmean
  simpa [hd, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] using hlim

/-- Uniform law on `{2, 4}`: period `d = 2`, mean `μ = 3`, `renewalSeq p` vanishes at all odd
indices, and `renewalSeq p (2 * n) → 2/3` (showing that the period factor `d = 2` is essential and
that `d = 1` cannot be dropped in `tendsto_renewalSeq_of_setGcd_eq_one`). -/
example :
    let p : ℕ → ℝ := fun s => if s = 2 ∨ s = 4 then 1 / 2 else 0
    Nat.setGcd {s | 0 < p s} = 2 ∧ (∀ n, renewalSeq p (2 * n + 1) = 0) ∧
      Tendsto (fun n => renewalSeq p (2 * n)) atTop (𝓝 (2 / 3)) ∧
      ¬ ∃ L, Tendsto (renewalSeq p) atTop (𝓝 L) := by
  intro p
  have hp : ∀ s, 0 < s → 0 ≤ p s := fun s _ => by dsimp only [p]; split_ifs <;> norm_num
  have hsum : HasSum (fun s => p (s + 1)) 1 := by
    have h : HasSum (fun s => p (s + 1)) (∑ s ∈ ({1, 3} : Finset ℕ), p (s + 1)) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [mem_insert, mem_singleton, not_or] at hs
        have h1 : s + 1 ≠ 2 := by omega
        have h2 : s + 1 ≠ 4 := by omega
        simp [p, h1, h2]
    rwa [show ∑ s ∈ ({1, 3} : Finset ℕ), p (s + 1) = 1 by norm_num [p]] at h
  have hmean : HasSum (fun s : ℕ => (s : ℝ) * p s) 3 := by
    have h : HasSum (fun s : ℕ => (s : ℝ) * p s) (∑ s ∈ ({2, 4} : Finset ℕ), (s : ℝ) * p s) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [mem_insert, mem_singleton, not_or] at hs
        simp [p, hs.left, hs.right]
    rwa [show ∑ s ∈ ({2, 4} : Finset ℕ), (s : ℝ) * p s = 3 by norm_num [p]] at h
  have hdvd2 : ∀ s, p s ≠ 0 → 2 ∣ s := fun s hs => by
    dsimp only [p] at hs
    split_ifs at hs with h24
    · rcases h24 with rfl | rfl <;> decide
    · exact absurd rfl hs
  have hd : Nat.setGcd {s | 0 < p s} = 2 := Nat.dvd_antisymm
    (Nat.setGcd_dvd_of_mem (s := {s | 0 < p s}) (by norm_num [p]))
    (Nat.dvd_setGcd_iff.mpr fun s hs => hdvd2 s (ne_of_gt hs))
  have hodd : ∀ n, renewalSeq p (2 * n + 1) = 0 := fun n =>
    renewalSeq_eq_zero_of_not_dvd (fun s _ hps => hdvd2 s hps) (by omega)
  have heven : Tendsto (fun n => renewalSeq p (2 * n)) atTop (𝓝 (2 / 3)) := by
    simpa [hd] using tendsto_renewalSeq_mul_of_hasSum_mean hp hsum hmean
  refine ⟨hd, hodd, heven, fun ⟨L, hL⟩ => ?_⟩
  have hL1 : L = 2 / 3 := tendsto_nhds_unique
    (hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)) heven
  have h2n1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hL2 : L = 0 := tendsto_nhds_unique (hL.comp h2n1) (by simp [Function.comp_def, hodd])
  norm_num [hL1] at hL2

/-- Sharpness of `p 0 = 0` in `tendsto_renewalSeq`: for `p 0 = p 1 = 1/2` (else `0`), `p ≥ 0` and
`HasSum p 1` hold, yet `renewalSeq p n = (1/2) ^ n → 0`, whereas `d = 1` and `μ = 1/2` give
`d * μ⁻¹.toReal = 2 ≠ 0`. -/
example :
    let p : ℕ → ℝ := fun s => if s = 0 ∨ s = 1 then 1 / 2 else 0
    (∀ s, 0 ≤ p s) ∧ HasSum p 1 ∧ Nat.setGcd {s | 0 < p s} = 1 ∧
      (∀ n, renewalSeq p n = (1 / 2 : ℝ) ^ n) ∧
      (Nat.setGcd {s | 0 < p s} : ℝ) *
        (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal = 2 ∧
      ¬ Tendsto (fun n => renewalSeq p (Nat.setGcd {s | 0 < p s} * n)) atTop
        (𝓝 (Nat.setGcd {s | 0 < p s} *
          (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal)) := by
  intro p
  have hp : ∀ s, 0 ≤ p s := fun s => by dsimp only [p]; split_ifs <;> norm_num
  have hsum : HasSum p 1 := by
    have h : HasSum p (∑ s ∈ ({0, 1} : Finset ℕ), p s) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [mem_insert, mem_singleton, not_or] at hs
        simp [p, hs.left, hs.right]
    rwa [show ∑ s ∈ ({0, 1} : Finset ℕ), p s = 1 by norm_num [p]] at h
  have hd : Nat.setGcd {s | 0 < p s} = 1 :=
    Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem (s := {s | 0 < p s}) (by norm_num [p]))
  have hu : ∀ n, renewalSeq p n = (1 / 2 : ℝ) ^ n := fun n => by
    rw [renewalSeq_congr (q := fun s => if s = 1 then (1 / 2 : ℝ) else 0)
      (fun s hs => by simp [p, hs.ne']) n, renewalSeq_single_one]
  have htsum : (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s)) = ENNReal.ofReal (1 / 2) := by
    rw [tsum_eq_single 1]
    · simp [p]
    · intro s hs
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      · simp [p, hs0, hs]
  have hlimval : (Nat.setGcd {s | 0 < p s} : ℝ) *
      (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal = 2 := by
    rw [hd, htsum, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨hp, hsum, hd, hu, hlimval, fun hlim => ?_⟩
  rw [hlimval, hd] at hlim
  have h0 : Tendsto (fun n : ℕ => renewalSeq p (1 * n)) atTop (𝓝 0) := by
    simpa [hu] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have heq : (2 : ℝ) = 0 := tendsto_nhds_unique hlim h0
  norm_num at heq

/-- Sharpness of `HasSum p 1` in the defective case (`∑ p < 1`): for `p 1 = 1/2` (else `0`),
`p ≥ 0` and `p 0 = 0`, yet `renewalSeq p n = (1/2) ^ n → 0`, whereas `d = 1` and `μ = 1/2` give
`d * μ⁻¹.toReal = 2 ≠ 0`. -/
example :
    let p : ℕ → ℝ := fun s => if s = 1 then 1 / 2 else 0
    (∀ s, 0 ≤ p s) ∧ p 0 = 0 ∧ HasSum p (1 / 2) ∧
      Nat.setGcd {s | 0 < p s} = 1 ∧
      ¬ Tendsto (fun n => renewalSeq p (Nat.setGcd {s | 0 < p s} * n)) atTop
        (𝓝 (Nat.setGcd {s | 0 < p s} *
          (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s))⁻¹.toReal)) := by
  intro p
  have hd : Nat.setGcd {s | 0 < p s} = 1 :=
    Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem (s := {s | 0 < p s}) (by norm_num [p]))
  have htsum : (∑' s : ℕ, (s : ℝ≥0∞) * ENNReal.ofReal (p s)) = ENNReal.ofReal (1 / 2) := by
    rw [tsum_eq_single 1]
    · simp [p]
    · intro s hs; simp [p, hs]
  refine ⟨fun s => by dsimp only [p]; split_ifs <;> norm_num, by simp [p],
    by simpa [p] using hasSum_ite_eq 1 (1 / 2 : ℝ), hd, fun hlim => ?_⟩
  rw [hd, htsum, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)] at hlim
  have h0 : Tendsto (fun n : ℕ => renewalSeq p (1 * n)) atTop (𝓝 0) := by
    simpa [p, renewalSeq_single_one] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have heq : (1 : ℝ) * (1 / 2 : ℝ)⁻¹ = 0 := by simpa using tendsto_nhds_unique hlim h0
  norm_num at heq

/-- Sharpness of nonnegativity `∀ s, 0 ≤ p s`: for `p 1 = -1`, `p 2 = 2` (else `0`), `p 0 = 0` and
`HasSum p 1`, yet `renewalSeq p 1 = -1 < 0` and `renewalSeq p 2 = 3 > 1`. -/
example :
    let p : ℕ → ℝ := fun s => if s = 1 then -1 else if s = 2 then 2 else 0
    p 0 = 0 ∧ HasSum p 1 ∧ renewalSeq p 1 < 0 ∧ 1 < renewalSeq p 2 := by
  intro p
  have hsum : HasSum p 1 := by
    have h : HasSum p (∑ s ∈ ({1, 2} : Finset ℕ), p s) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [mem_insert, mem_singleton, not_or] at hs
        simp [p, hs.left, hs.right]
    have hval : ∑ s ∈ ({1, 2} : Finset ℕ), p s = 1 := by norm_num [p]
    rwa [hval] at h
  have hu1 : renewalSeq p 1 = -1 := by
    norm_num [p, renewalSeq_succ_eq_sum_range, sum_range_succ]
  have hu2 : renewalSeq p 2 = 3 := by
    norm_num [p, renewalSeq_succ_eq_sum_range, sum_range_succ, hu1]
  exact ⟨by simp [p], hsum, by norm_num [hu1], by norm_num [hu2]⟩

/-- Sharpness of `HasSum p 1` (and `≤ 1` in `renewalSeq_le_one`): for `p 1 = 2` (else `0`),
`p ≥ 0` and `p 0 = 0`, yet `renewalSeq p 1 = 2 > 1`. -/
example :
    let p : ℕ → ℝ := fun s => if s = 1 then 2 else 0
    (∀ s, 0 ≤ p s) ∧ p 0 = 0 ∧ 1 < renewalSeq p 1 := by
  intro p
  refine ⟨fun s => by dsimp only [p]; split_ifs <;> norm_num, by simp [p], ?_⟩
  norm_num [p, renewalSeq_succ_eq_sum_range, sum_range_succ]

end Checks

end TauCeti
