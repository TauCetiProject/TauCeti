/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Real.Sqrt
import TauCeti.NumberTheory.AbelSummation.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DilateSq
import TauCeti.NumberTheory.ArithmeticFunction.Moebius.Basic
import TauCeti.NumberTheory.EulerProduct.Zeta

/-!
# The squarefree count and its remainder

The squarefree count `Q(x) = ∑_{n ≤ x} μ(n)²` (`TauCeti.squarefreeCount`) is the sum of the
square of the Möbius function over `Finset.Icc 1 ⌊x⌋₊`, so it vanishes for `x < 1`, like the
Mertens function `M(x) = TauCeti.moebiusSum x`.
The remainder `TauCeti.squarefreeRemainder` subtracts the main term `6 * x / Real.pi ^ 2`
from `TauCeti.squarefreeCount`; the count's floor identity gives the corresponding correction
for the remainder.

Both identities below come from `μ² = ζ * μ_□`, that is `μ(n)² = ∑_{d² ∣ n} μ(d)`
(`ArithmeticFunction.coe_zeta_mul_dilateSq_moebius_apply`). Summed over `n ≤ x`, this is a sum
over the pairs `(k, d)` with `k d² ≤ x`. Grouping the pairs by `d` gives
`Q(x) = ∑_{d ≤ √x} μ(d) ⌊x / d²⌋`; grouping them by `k` gives `Q(x) = ∑_{k ≤ x} M(√(x / k))`,
since the `d` paired with a given `k` are those with `d ≤ √(x / k)`.

The squarefree count and its expression through `M` are adapted from `Q-def` and
`mobius-lemma-1-sub` (`MobiusLemma.Q`, `MobiusLemma.mobius_lemma_1_sub`) in
[Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*][PNT-mobius-lemma].

Integrating `M(√(x/u))` from `0` to `x` gives the main term `6 * x / π²`. Each term
`μ(n)` contributes on `(0, x/n²]` for nonnegative `x`, so the sum and integral commute by
comparison with `∑ x/n²`. Reflection handles negative `x`. Subtracting the integral from the
finite Mertens sum gives the squarefree remainder.
These proofs adapt `integral_M_sqrt_div` and `mobius_lemma_1` from the
[Axiom Math mirror of the same project][PNT-mobius-integral].

Grouping by `d` with a condition `P` on `n` gives the Möbius expansion
`#{n ≤ N : n squarefree, P n} = ∑_{d ≤ √N} μ(d) #{n ≤ N : d² ∣ n, P n}`. The explicit bound
`|R(x)| ≤ 2√x + 5/3` (`TauCeti.abs_squarefreeRemainder_le`) is the case of modulus `1` of the
count of squarefree integers in a residue class, in
`TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Squarefree.ResidueClass`.

## Main declarations

* `TauCeti.squarefreeCount`: the squarefree count `Q`.
* `TauCeti.squarefreeCount_eq_card`: `Q(x)` counts the squarefree `n` with `1 ≤ n ≤ x`.
* `TauCeti.squarefreeCount_natCast`, `TauCeti.squarefreeCount_natFloor`,
  `TauCeti.squarefreeCount_natCast_add_one`: agreement with the sum over `Finset.Icc 1 N`,
  constancy on `[N, N + 1)` and the jump `μ(N + 1)²`.
* `TauCeti.squarefreeCount_one`: `Q(1) = 1`.
* `TauCeti.squarefreeCount_eq_sum_moebius_mul_natFloor`: `Q(x) = ∑_{d ≤ √x} μ(d) ⌊x / d²⌋`.
* `TauCeti.card_filter_squarefree_and_eq_sum_moebius_mul_card`: the Möbius expansion of the
  number of squarefree `n ≤ N` satisfying a condition `P`.
* `TauCeti.squarefreeCount_eq_sum_moebiusSum`: `Q(x) = ∑_{k ≤ x} M(√(x / k))`.
* `TauCeti.squarefreeRemainder`: the remainder `R(x) = Q(x) - 6x/π²`.
* `TauCeti.squarefreeRemainder_natFloor`: `R(x) = R(⌊x⌋₊) - 6(x - ⌊x⌋₊)/π²`.
* `TauCeti.integral_moebiusSum_sqrt_div`: the integral of `M(√(x/u))` from `0` to `x`.
* `TauCeti.squarefreeRemainder_eq_sum_moebiusSum_sub_integral`: the squarefree remainder through
  the finite Mertens sum and integral.

[PNT-mobius-integral]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/MobiusLemma.lean#L245-L399
[PNT-mobius-lemma]: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/IEANTN/MobiusLemma.lean#L30-L243
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TauCeti

variable {x : ℝ}

/-! ### The squarefree count -/

/-- The squarefree count `Q(x) = ∑_{n ≤ x} μ(n)²` at a real argument; the sum runs over
`Finset.Icc 1 ⌊x⌋₊`, so `Q(x) = 0` for `x < 1`. -/
noncomputable def squarefreeCount (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) ^ 2

/-- The defining sum of `Q(x)`. -/
theorem squarefreeCount_def (x : ℝ) :
    squarefreeCount x = ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) ^ 2 := (rfl)

/-- `Q(x) = 0` for `x < 1`: the sum is empty. -/
theorem squarefreeCount_of_lt_one (hx : x < 1) : squarefreeCount x = 0 :=
  sum_Icc_one_natFloor_eq_zero _ hx

/-- At a natural number `N`, `Q(N)` is the sum of `μ²` over `Finset.Icc 1 N`. -/
@[simp]
theorem squarefreeCount_natCast (N : ℕ) :
    squarefreeCount N = ∑ n ∈ Icc 1 N, (μ n : ℝ) ^ 2 := by
  simp [squarefreeCount]

/-- `Q` is constant on each interval `[N, N + 1)`: `Q(x) = Q(⌊x⌋₊)`. -/
@[simp high]
theorem squarefreeCount_natFloor (x : ℝ) : squarefreeCount ⌊x⌋₊ = squarefreeCount x := by
  simp [squarefreeCount]

/-- `Q` jumps by `μ(N + 1)²` at `N + 1`. -/
theorem squarefreeCount_natCast_add_one (N : ℕ) :
    squarefreeCount (N + 1) = squarefreeCount N + (μ (N + 1) : ℝ) ^ 2 := by
  rw [← Nat.cast_add_one, squarefreeCount_natCast, squarefreeCount_natCast,
    sum_Icc_succ_top (Nat.le_add_left 1 N)]

/-- `Q(1) = μ(1)² = 1`. -/
@[simp]
theorem squarefreeCount_one : squarefreeCount 1 = 1 := by
  simpa using squarefreeCount_natCast 1

/-- `Q(x)` is the number of squarefree `n` with `1 ≤ n ≤ x`, since `μ(n)²` is `1` for squarefree
`n` and `0` otherwise. -/
theorem squarefreeCount_eq_card (x : ℝ) :
    squarefreeCount x = #{n ∈ Icc 1 ⌊x⌋₊ | Squarefree n} := by
  rw [squarefreeCount_def, natCast_card_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  split_ifs <;> simp

/-! ### The squarefree count through the Möbius function -/

/-- `Q(x) = ∑_{d ≤ √x} μ(d) ⌊x / d²⌋`, the sum running over the naturals `1 ≤ d ≤ √x`: the pairs
`(k, d)` with `k d² ≤ x` grouped by `d`. -/
theorem squarefreeCount_eq_sum_moebius_mul_natFloor (x : ℝ) :
    squarefreeCount x = ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), (μ d : ℝ) * ⌊x / d ^ 2⌋₊ := by
  have hμ := ArithmeticFunction.coe_zeta_mul_dilateSq_moebius_apply (R := ℤ)
  simp only [ArithmeticFunction.intCoe_int, Int.cast_id] at hμ
  have h := ArithmeticFunction.sum_Icc_natFloor_mul_dilateSq (ζ : ArithmeticFunction ℤ) μ x
  simp only [hμ] at h
  push_cast at h
  rw [squarefreeCount_def, h]
  refine sum_congr rfl fun d _ ↦ congrArg _ ?_
  simp only [ArithmeticFunction.natCoe_apply, Int.cast_natCast]
  rw [← Nat.cast_sum, ← zero_add 1, Icc_add_one_left_eq_Ioc, ArithmeticFunction.sum_Ioc_zeta]

/-- **The Möbius expansion of a squarefree count.** For any condition `P`, the number of
squarefree `n` with `1 ≤ n ≤ N` satisfying `P` is `∑_{d ≤ √N} μ(d) #{n ≤ N : d² ∣ n, P n}`, by
the identity `μ(n)² = ∑_{d² ∣ n} μ(d)`. -/
theorem card_filter_squarefree_and_eq_sum_moebius_mul_card (P : ℕ → Prop) [DecidablePred P]
    (N : ℕ) :
    (#{n ∈ Icc 1 N | Squarefree n ∧ P n} : ℤ) =
      ∑ d ∈ Icc 1 N.sqrt, μ d * #{n ∈ Icc 1 N | d ^ 2 ∣ n ∧ P n} := by
  have hterm (n : ℕ) (hn : n ∈ Icc 1 N) :
      (if Squarefree n ∧ P n then 1 else 0 : ℤ) =
        ∑ d ∈ Icc 1 N.sqrt, if d ^ 2 ∣ n ∧ P n then μ d else 0 := by
    obtain ⟨hn1, hnN⟩ := mem_Icc.1 hn
    by_cases hP : P n
    · have h := ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius (R := ℤ) n
      simp only [Int.cast_id, ArithmeticFunction.moebius_sq,
        Nat.divisors_filter_sq_dvd_eq_Icc_filter (Nat.one_le_iff_ne_zero.1 hn1) hnN,
        sum_filter] at h
      simpa only [hP, and_true] using h.symm
    · simp [hP]
  rw [natCast_card_filter, sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- `Q(x) = ∑_{k ≤ x} M(√(x / k))`, the sum running over the naturals `1 ≤ k ≤ x`: the pairs
`(k, d)` with `k d² ≤ x` grouped by `k`. -/
theorem squarefreeCount_eq_sum_moebiusSum (x : ℝ) :
    squarefreeCount x = ∑ k ∈ Icc 1 ⌊x⌋₊, moebiusSum √(x / k) := by
  have hμ := ArithmeticFunction.coe_zeta_mul_dilateSq_moebius_apply (R := ℤ)
  simp only [ArithmeticFunction.intCoe_int, Int.cast_id] at hμ
  have h := congrArg (Int.cast : ℤ → ℝ) (ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    (ζ : ArithmeticFunction ℤ) (μ : ArithmeticFunction ℤ).dilateSq ⌊x⌋₊)
  simp only [hμ, ArithmeticFunction.sum_Ioc_dilateSq] at h
  push_cast at h
  simp only [← Icc_add_one_left_eq_Ioc, zero_add] at h
  rw [squarefreeCount_def, h]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne
    (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hk).1), Nat.cast_one, Int.cast_one, one_mul,
    moebiusSum_def, Real.nat_floor_real_sqrt_eq_nat_sqrt_floor, Nat.floor_div_natCast]

/-- The squarefree remainder `R(x)` is the count `Q(x)` minus `6 * x / Real.pi ^ 2`. -/
noncomputable def squarefreeRemainder (x : ℝ) : ℝ :=
  squarefreeCount x - 6 * x / Real.pi ^ 2

/-- The squarefree remainder `R(x)` is the count `Q(x)` minus `6 * x / Real.pi ^ 2`. -/
theorem squarefreeRemainder_def (x : ℝ) :
    squarefreeRemainder x = squarefreeCount x - 6 * x / Real.pi ^ 2 := by
  rw [squarefreeRemainder]

/-- For `x < 1`, the count is empty, so `R(x)` is the negative of the main term. -/
theorem squarefreeRemainder_of_lt_one (hx : x < 1) :
    squarefreeRemainder x = -(6 * x / Real.pi ^ 2) := by
  rw [squarefreeRemainder, squarefreeCount_of_lt_one hx, zero_sub]

/-- At a natural number `N`, `R(N)` is the sum of `μ²` over `Finset.Icc 1 N` minus the main term. -/
@[simp] theorem squarefreeRemainder_natCast (N : ℕ) :
    squarefreeRemainder N = (∑ n ∈ Icc 1 N, (μ n : ℝ) ^ 2) - 6 * N / Real.pi ^ 2 := by
  rw [squarefreeRemainder, squarefreeCount_natCast]

/-- The change from `R(⌊x⌋₊)` to `R(x)` comes entirely from the change in the main term. -/
theorem squarefreeRemainder_natFloor (x : ℝ) :
    squarefreeRemainder x = squarefreeRemainder ⌊x⌋₊ - 6 * (x - ⌊x⌋₊) / Real.pi ^ 2 := by
  rw [squarefreeRemainder, squarefreeRemainder, squarefreeCount_natFloor]
  ring

/-! ### The squarefree remainder through the Mertens function -/

/-- Each positive Möbius index contributes to the Mertens function on its cutoff interval. -/
private theorem moebiusSum_sqrt_div_eq_tsum_indicator {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    moebiusSum √(x / u) = ∑' n : ℕ,
      (Set.Ioc 0 (x / (n : ℝ) ^ 2)).indicator (fun _ ↦ (μ n : ℝ)) u := by
  have le_cutoff_iff {n : ℕ} (hn : 1 ≤ n) :
      u ≤ x / (n : ℝ) ^ 2 ↔ n ≤ ⌊√(x / u)⌋₊ := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt hn'.le (div_nonneg hx hu.le),
      le_div_iff₀ (sq_pos_of_pos hn'), le_div_iff₀ hu, mul_comm u]
  rw [moebiusSum_def, tsum_eq_sum (s := Finset.Icc 1 ⌊√(x / u)⌋₊)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_Icc.mp hn
    have hmem : u ∈ Set.Ioc 0 (x / (n : ℝ) ^ 2) :=
      ⟨hu, (le_cutoff_iff hn'.1).mpr hn'.2⟩
    exact (Set.indicator_of_mem hmem (fun _ ↦ (μ n : ℝ))).symm
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 := Nat.one_le_iff_ne_zero.mpr hn0
      have hmem : u ∉ Set.Ioc 0 (x / (n : ℝ) ^ 2) := fun hmem ↦
        hn (Finset.mem_Icc.mpr ⟨hn1, (le_cutoff_iff hn1).mp hmem.2⟩)
      exact Set.indicator_of_notMem hmem _

open MeasureTheory in
/-- Integrating the Möbius indicators gives the inverse-square sum scaled by `x`. -/
private theorem integral_moebiusSum_sqrt_div_eq_mul_tsum {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in 0..x, moebiusSum √(x / u)) = x * ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 := by
  let cutoff (n : ℕ) : ℝ := x / (n : ℝ) ^ 2
  let term (n : ℕ) : ℝ → ℝ := (Set.Ioc 0 (cutoff n)).indicator (fun _ ↦ (μ n : ℝ))
  have cutoff_nonneg (n : ℕ) : 0 ≤ cutoff n := div_nonneg hx (sq_nonneg _)
  have cutoff_le (n : ℕ) : cutoff n ≤ x := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [cutoff] using hx
    exact div_le_self hx (by exact_mod_cast Nat.one_le_pow 2 n (Nat.pos_of_ne_zero hn))
  have volume_ne_top : volume (Set.Ioc 0 x) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have term_integrable (n : ℕ) : IntegrableOn (term n) (Set.Ioc 0 x) volume :=
    (integrableOn_const (C := (μ n : ℝ)) volume_ne_top).indicator measurableSet_Ioc
  have indicator_integral (n : ℕ) (c : ℝ) :
      ∫ u in Set.Ioc 0 x, (Set.Ioc 0 (cutoff n)).indicator (fun _ ↦ c) u = cutoff n * c := by
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (cutoff_le n))]
    simp [Measure.real, Real.volume_Ioc, cutoff_nonneg n]
  have integral_norm (n : ℕ) :
      ∫ u in Set.Ioc 0 x, ‖term n u‖ = cutoff n * |(μ n : ℝ)| := by
    simpa only [term, norm_indicator_eq_indicator_norm, Real.norm_eq_abs] using
      indicator_integral n |(μ n : ℝ)|
  have norms_summable : Summable fun n ↦ ∫ u in Set.Ioc 0 x, ‖term n u‖ := by
    simp_rw [integral_norm]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (cutoff_nonneg n) (abs_nonneg _))
      (fun n ↦ mul_le_of_le_one_right (cutoff_nonneg n) ?_) ?_
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    · have htwo : 1 < (2 : ℕ) := by decide
      simpa [cutoff, div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr htwo).mul_left x
  have sum_eq (u : ℝ) (hu : u ∈ Set.Ioc 0 x) : moebiusSum √(x / u) = ∑' n, term n u :=
    moebiusSum_sqrt_div_eq_tsum_indicator hx hu.1
  rw [intervalIntegral.integral_of_le hx, setIntegral_congr_fun measurableSet_Ioc sum_eq,
    ← integral_tsum_of_summable_integral_norm term_integrable norms_summable]
  calc
    ∑' n : ℕ, ∫ u in Set.Ioc 0 x, term n u =
        ∑' n : ℕ, x * ((μ n : ℝ) / (n : ℝ) ^ 2) := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [term]
      rw [indicator_integral]
      dsimp [cutoff]
      ring
    _ = _ := tsum_mul_left

/-- The integral of `M(√(x/u))` from `0` to `x` is the main term of the squarefree count. -/
theorem integral_moebiusSum_sqrt_div (x : ℝ) :
    ∫ u in 0..x, moebiusSum √(x / u) = 6 * x / Real.pi ^ 2 := by
  have hnonneg (y : ℝ) (hy : 0 ≤ y) :
      ∫ u in 0..y, moebiusSum √(y / u) = 6 * y / Real.pi ^ 2 := by
    rw [integral_moebiusSum_sqrt_div_eq_mul_tsum hy, tsum_moebius_div_sq]
    ring
  by_cases hx : 0 ≤ x
  · exact hnonneg x hx
  · have hreflect := intervalIntegral.integral_comp_neg
      (a := 0) (b := x) (fun u ↦ moebiusSum √((-x) / u))
    simp only [neg_div_neg_eq, neg_zero] at hreflect
    rw [hreflect, intervalIntegral.integral_symm, hnonneg (-x) (neg_nonneg.mpr (le_of_not_ge hx))]
    ring

/-- The squarefree remainder as a finite Mertens sum minus its corresponding integral. -/
theorem squarefreeRemainder_eq_sum_moebiusSum_sub_integral (x : ℝ) :
    squarefreeRemainder x = (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, moebiusSum √(x / k)) -
      ∫ u in 0..x, moebiusSum √(x / u) := by
  rw [squarefreeRemainder_def, squarefreeCount_eq_sum_moebiusSum,
    integral_moebiusSum_sqrt_div]

end TauCeti
