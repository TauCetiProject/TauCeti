/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Bernoulli.Basic
public import TauCeti.Probability.Renewal.Bernoulli.Measure
public import TauCeti.Probability.Renewal.Equilibrium
public import TauCeti.Probability.Renewal.Excess.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Order.Floor.Semifield

/-!
# Examples: renewal processes with deterministic increments

Worked values and boundary cases for increments that all equal `a > 0`, that is, for the
increment law `δ_a`. This law is lattice with greatest span `a`
(`MeasureTheory.Measure.isGreatest_setOf_isLatticeSpan_dirac`), and it shows that the
nonlattice hypotheses of the renewal limit theorems cannot be dropped.

* The count over `[0, t]` is `⌊t / a⌋` (`TauCeti.Probability.renewalCountNat_const`), so
  `N_a = 1`: the arrival at time `a` is counted. A count over `[0, t)` would give `0`.
* The renewal measure puts unit mass at each multiple `n a`, and the renewal function is
  `⌊t / a⌋` (`TauCeti.Probability.renewalFunction_dirac`).
* For `δ₁` the renewal function is `⌊t⌋`, so `m(n + 1/2) - m(n) = 0` while
  `m(n + 1) - m(n + 1/2) = 1`. The increments `m(t + h) - m(t)` have no limit, for any window
  `0 < h < a`, although the nonlattice Blackwell theorem
  `MeasureTheory.Measure.tendsto_renewalFunction_add_sub` would predict the limit `h / a`.
* The excess at time `t` is `(⌊t / a⌋ + 1) a - t` (`TauCeti.Probability.renewalExcess_const`). It
  is periodic of period `a` with values in `(0, a]`, so for `0 < x < a` the probability
  `P(E_t ≤ x)` takes both values `0` and `1` at arbitrarily large times and has no limit. The
  excess-life limit `TauCeti.Probability.tendsto_measureReal_renewalExcess_le` would predict
  `x / a`, the value at `x` of the uniform equilibrium law on `(0, a)`.

## References

* Vincent Tassion, *Applied Stochastic Processes*, lecture notes, ETH Zürich, 2025,
  Propositions 5.1–5.2, Theorem 5.13 and Section 6.8.
* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.DeterministicRenewal

variable {Ω : Type*} {a : ℝ≥0}

/-! ### The count and the renewal measure -/

-- The arrival at time `a` is counted: `N_a = 1`.
example (ha : 0 < a) (ω : Ω) : renewalCountNat (fun (_ : ℕ) (_ : Ω) ↦ a) a ω = 1 := by
  simp [renewalCountNat_const ha, ha.ne']

-- A count over `[0, a)` would miss the first arrival, which is exactly at time `a`.
example (ω : Ω) :
    {n : ℕ | 1 ≤ n ∧ arrival (fun (_ : ℕ) (_ : Ω) ↦ a) n ω < a} = ∅ := by
  ext n
  simp only [arrival_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mem_ofPred_eq,
    mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hn
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast hn)

-- The renewal measure puts unit mass at each multiple of `a`, including the artificial arrival
-- at zero.
example : (Measure.dirac a).renewalMeasure = Measure.sum fun n : ℕ ↦ Measure.dirac (n • a) := by
  simpa using renewalMeasure_bernoulliMeasure (a := a) (q := 1) (by simp)

/-! ### Blackwell's theorem fails for `δ₁` -/

/-- For deterministic increments `a` and a window `0 < h < a`, the expected number of arrivals in
`(t, t + h]` has no limit as `t → ∞`: it is `0` at the multiples of `a` and `1` at the times `h`
before them.
The nonlattice hypothesis of `MeasureTheory.Measure.tendsto_renewalFunction_add_sub` cannot be
dropped. -/
theorem not_exists_tendsto_renewalFunction_dirac_add_sub {h : ℝ≥0} (hh : 0 < h) (hha : h < a) :
    ¬ ∃ L, Tendsto (fun t : ℝ≥0 ↦ ((Measure.dirac a).renewalFunction (t + h)).toReal -
      ((Measure.dirac a).renewalFunction t).toReal) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have ha : 0 < a := hh.trans hha
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) * a) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).atTop_mul_const ha
  -- A time `n a + b` with `b < a` lies in `[n a, (n + 1) a)`.
  have hfloor {b : ℝ≥0} (hb : b < a) (n : ℕ) : ⌊((n : ℝ≥0) * a + b) / a⌋₊ = n := by
    rw [add_div, mul_div_cancel_right₀ _ ha.ne', add_comm, Nat.floor_add_natCast zero_le,
      Nat.floor_eq_zero.2 ((div_lt_one ha).2 hb), zero_add]
  -- Along `t = n a` the window `(n a, n a + h]` contains no multiple of `a`.
  have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) := by
    refine (hL.comp hmul).congr fun n ↦ ?_
    simp [renewalFunction_dirac ha, hfloor hha, ha.ne']
  -- Along `t = n a + (a - h)` the window ends exactly at the multiple `(n + 1) a`.
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) * a + (a - h)) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_self_add) hmul
    refine (hL.comp ht).congr fun n ↦ ?_
    have hend : (n : ℝ≥0) * a + (a - h) + h = ((n + 1 : ℕ) : ℝ≥0) * a := by
      rw [add_assoc, tsub_add_cancel_of_le hha.le, Nat.cast_succ, add_one_mul]
    rw [Function.comp_apply, hend, renewalFunction_dirac ha, renewalFunction_dirac ha,
      mul_div_cancel_right₀ _ ha.ne', Nat.floor_natCast, hfloor (tsub_lt_self ha hh),
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_succ, add_sub_cancel_left]
  exact zero_ne_one ((tendsto_const_nhds_iff.1 hzero).trans (tendsto_const_nhds_iff.1 hone).symm)

-- The law `δ₁` is lattice, so the nonlattice Blackwell theorem does not apply to it.
example : (Measure.dirac (1 : ℝ≥0)).IsLattice :=
  (Measure.isLatticeSpan_dirac one_pos).isLattice

-- For `δ₁` the renewal function is `⌊t⌋`.
example (t : ℝ≥0) : (Measure.dirac (1 : ℝ≥0)).renewalFunction t = ⌊t⌋₊ := by
  simp [renewalFunction_dirac one_pos]

-- There is no arrival in `(n, n + 1/2]`.
example (n : ℕ) : ((Measure.dirac (1 : ℝ≥0)).renewalFunction (n + 1 / 2)).toReal -
    ((Measure.dirac (1 : ℝ≥0)).renewalFunction n).toReal = 0 := by
  simp [renewalFunction_dirac one_pos]

-- There is one arrival in `(n + 1/2, n + 1]`.
example (n : ℕ) : ((Measure.dirac (1 : ℝ≥0)).renewalFunction (n + 1)).toReal -
    ((Measure.dirac (1 : ℝ≥0)).renewalFunction (n + 1 / 2)).toReal = 1 := by
  simp [renewalFunction_dirac one_pos, Nat.floor_add_one, ENNReal.toReal_add]

-- The increments over windows of length `1/2` have no limit, although the nonlattice
-- prediction would be `1/2`.
example : ¬ ∃ L, Tendsto (fun t : ℝ≥0 ↦
    ((Measure.dirac (1 : ℝ≥0)).renewalFunction (t + 1 / 2)).toReal -
      ((Measure.dirac (1 : ℝ≥0)).renewalFunction t).toReal) atTop (𝓝 L) :=
  not_exists_tendsto_renewalFunction_dirac_add_sub (by norm_num) (by norm_num)

/-! ### The excess life has no limit law -/

-- The excess is periodic of period `a`.
example (ha : 0 < a) (t : ℝ≥0) (ω : Ω) :
    renewalExcess (fun (_ : ℕ) (_ : Ω) ↦ a) (t + a) ω =
      renewalExcess (fun (_ : ℕ) (_ : Ω) ↦ a) t ω := by
  rw [renewalExcess_const, renewalExcess_const, add_div, div_self ha.ne',
    Nat.floor_add_one zero_le, Nat.cast_succ, add_one_mul (_ + 1 : ℝ≥0),
    add_tsub_add_eq_tsub_right]

-- The excess takes values in `(0, a]`.
example (ha : 0 < a) (t : ℝ≥0) (ω : Ω) :
    renewalExcess (fun (_ : ℕ) (_ : Ω) ↦ a) t ω ∈ Ioc 0 a := by
  rw [renewalExcess_const]
  have hlo : (⌊t / a⌋₊ : ℝ≥0) * a ≤ t := (le_div_iff₀ ha).1 (Nat.floor_le zero_le)
  have hhi : t < (⌊t / a⌋₊ + 1) * a := (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one _)
  refine ⟨tsub_pos_of_lt hhi, tsub_le_iff_right.2 ?_⟩
  rw [add_one_mul, add_comm a]
  gcongr

/-- For deterministic increments `a` and `0 < x < a`, the probability `P(E_t ≤ x)` that the
excess at time `t` is at most `x` has no limit as `t → ∞`: it is `0` at the multiples of `a` and
`P(Ω) ≠ 0` at the times `x` before them. The nonlattice hypothesis of
`TauCeti.Probability.tendsto_measureReal_renewalExcess_le` cannot be dropped. -/
theorem not_exists_tendsto_measureReal_renewalExcess_const_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NeZero P] {x : ℝ≥0} (hx : 0 < x) (hxa : x < a) :
    ¬ ∃ L, Tendsto (fun t ↦ P.real {ω | renewalExcess (fun (_ : ℕ) (_ : Ω) ↦ a) t ω ≤ x})
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have ha : 0 < a := hx.trans hxa
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) * a) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).atTop_mul_const ha
  -- At `t = n a` the excess is `a > x`.
  have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) := by
    refine (hL.comp hmul).congr fun n ↦ ?_
    have hE (ω : Ω) : renewalExcess (fun (_ : ℕ) (_ : Ω) ↦ a) (n * a) ω = a := by
      rw [renewalExcess_const, mul_div_cancel_right₀ _ ha.ne', Nat.floor_natCast, add_one_mul,
        add_tsub_cancel_left]
    simp only [Function.comp_apply, hE]
    simp [not_le.2 hxa]
  -- At `t = n a + (a - x)` the excess is exactly `x`.
  have hone : Tendsto (fun _ : ℕ ↦ P.real univ) atTop (𝓝 L) := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) * a + (a - x)) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_self_add) hmul
    refine (hL.comp ht).congr fun n ↦ ?_
    -- The time `n a + (a - x)` lies in `[n a, (n + 1) a)`.
    have hfloor : ⌊((n : ℝ≥0) * a + (a - x)) / a⌋₊ = n := by
      rw [add_div, mul_div_cancel_right₀ _ ha.ne', add_comm, Nat.floor_add_natCast zero_le,
        Nat.floor_eq_zero.2 ((div_lt_one ha).2 (tsub_lt_self ha hx)), zero_add]
    have hE (ω : Ω) : renewalExcess (fun (_ : ℕ) (_ : Ω) ↦ a) (n * a + (a - x)) ω = x := by
      rw [renewalExcess_const, hfloor, add_one_mul, add_tsub_add_eq_tsub_left,
        tsub_tsub_cancel_of_le hxa.le]
    simp only [Function.comp_apply, hE, le_refl, ofPred_true]
  exact measureReal_univ_ne_zero
    ((tendsto_const_nhds_iff.1 hone).trans (tendsto_const_nhds_iff.1 hzero).symm)

-- The limit formula of the nonlattice theorem would give `x / a`, the value at `x` of the
-- uniform equilibrium law on `(0, a)`.
example [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x : ℝ≥0} (hxa : x < a) :
    (P.map fun _ ↦ a).equilibriumExcessLaw.real (Iic (x : ℝ)) = x / a := by
  have hxa' : (x : ℝ) < a := hxa
  have hset : Iic (x : ℝ) ∩ Ioo 0 a = Ioc 0 (x : ℝ) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans_lt hxa'⟩
  rw [Measure.map_const, measure_univ, one_smul, Measure.equilibriumExcessLaw_dirac,
    measureReal_def, smul_apply, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Ioc]
  simp [ENNReal.toReal_mul, div_eq_inv_mul]

end TauCeti.Examples.DeterministicRenewal
