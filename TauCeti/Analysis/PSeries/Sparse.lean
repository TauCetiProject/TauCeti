/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import TauCeti.Analysis.PSeries
import Mathlib.Order.Interval.Set.Nat

/-!
# Summability of reciprocals on sparse sets

A power saving in the counting function of a set of natural numbers suffices for convergence
of the series with weight `log n / n`. This lets one discard sparse exceptional sets from
families whose series with that weight diverges.

A saving of a power `(log x) ^ a` with `a > 1` suffices for convergence of the series with
weight `1 / n`. This is how an upper bound `O(x / (log x) ^ 2)` for the number of twin primes up
to `x` gives Brun's theorem that the reciprocals of the twin primes have a finite sum.
-/

public section

open Filter Asymptotics

namespace Set

/-- If the number of members of `S` up to `x` is `O(x ^ B)` for `B < 1`, then
`∑ n ∈ S, log n / n` converges. The term at zero is zero. -/
theorem summable_log_div_of_ncard_isBigO (S : Set ℕ) {B : ℝ} (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({n ∈ S | (n : ℝ) ≤ x}.ncard : ℝ)) =O[atTop] (· ^ B)) :
    Summable (fun n : S ↦ Real.log (n : ℝ) / (n : ℝ)) := by
  let p : ℝ := (max B 0 + 1) / 2
  have hp₀ : 0 ≤ p := by dsimp [p]; linarith [le_max_right B 0]
  have hp₁ : p < 1 := by dsimp [p]; linarith [max_lt hB zero_lt_one]
  have hBp : B < p := by dsimp [p]; linarith [le_max_left B 0, max_lt hB zero_lt_one]
  -- Clamping the radius at one preserves the large sublevel sets and includes the zero term.
  let r (n : S) : ℝ := max 1 (n : ℝ)
  have hfinite (x : ℝ) : {n : S | r n ≤ x}.Finite := by
    refine ((finite_Iic ⌊x⌋₊).preimage Subtype.val_injective.injOn).subset ?_
    intro n hn
    have hnx : (n : ℝ) ≤ x := (le_max_right _ _).trans hn
    exact Nat.le_floor (α := ℝ) hnx
  obtain ⟨C, -, hC⟩ := hcount.exists_nonneg
  have hsum := TauCeti.summable_mul_rpow_of_count_growth r (fun _ ↦ 1)
    (fun _ ↦ le_max_left _ _) (fun _ ↦ zero_le_one) hfinite hp₀ hBp (C := C) (by
      filter_upwards [hC.bound, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
      let _ := (hfinite x).fintype
      let e : {n : S | r n ≤ x} ≃ {n ∈ S | (n : ℝ) ≤ x} :=
        (Equiv.subtypeEquivRight fun _ ↦ max_le_iff.trans (and_iff_right hx₁)).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) fun n : ℕ ↦ (n : ℝ) ≤ x)
      simpa [tsum_fintype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx₁) B)] using hx)
  refine (hsum.mul_left (1 - p)⁻¹).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · rcases Nat.eq_zero_or_pos n.val with hn | hn
    · simp [hn, r, inv_nonneg.mpr (sub_nonneg.mpr hp₁.le)]
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (((n : ℝ) ^ (1 - p)) / (1 - p)) / n :=
        div_le_div_of_nonneg_right (Real.log_le_rpow_div (Nat.cast_nonneg _) (sub_pos.mpr hp₁))
          (Nat.cast_nonneg _)
      _ = (1 - p)⁻¹ * (1 * r n ^ (-p)) := by
        dsimp only [r]
        rw [max_eq_right hn₁, one_mul, div_right_comm, ← Real.rpow_sub_one (by positivity),
          sub_sub_cancel_left, div_eq_inv_mul]

/-- The reciprocals of the members of `S` in the dyadic block `[2 ^ k, 2 ^ (k + 1))` sum to at
most the number of members of `S` up to `2 ^ (k + 1)`, divided by `2 ^ k`. -/
private theorem sum_Ico_two_pow_indicator_one_div_le (S : Set ℕ) (k : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), S.indicator (fun n ↦ 1 / (n : ℝ)) n ≤
      ({n ∈ S | (n : ℝ) ≤ 2 ^ (k + 1)}.ncard : ℝ) / 2 ^ k := by
  classical
  have hsub : (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ S) : Finset ℕ) : Set ℕ) ⊆
      {n ∈ S | (n : ℝ) ≤ 2 ^ (k + 1)} := by
    intro n hn
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hn
    exact ⟨hn.2, by exact_mod_cast hn.1.2.le⟩
  have hfin : {n ∈ S | (n : ℝ) ≤ 2 ^ (k + 1)}.Finite :=
    (Set.finite_Iic (2 ^ (k + 1))).subset fun n hn ↦ by
      simp only [Set.mem_Iic]
      exact_mod_cast hn.2
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hcard
  calc _ = ∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ S), 1 / (n : ℝ) := by
        simp only [Finset.sum_filter, Set.indicator_apply]
    _ ≤ ∑ _n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ S), 1 / (2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn : 2 ^ k ≤ n := (Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1).1
        gcongr
        exact_mod_cast hn
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        gcongr

/-- If the number of members of `S` up to `x` is `O(x / (log x) ^ a)` for some `a > 1`, then
`∑ n ∈ S, 1 / n` converges. The term at zero is zero. -/
theorem summable_one_div_of_ncard_isBigO (S : Set ℕ) {a : ℝ} (ha : 1 < a)
    (hcount : (fun x : ℝ ↦ ({n ∈ S | (n : ℝ) ≤ x}.ncard : ℝ)) =O[atTop]
      fun x ↦ x / Real.log x ^ a) :
    Summable (fun n : S ↦ 1 / (n : ℝ)) := by
  classical
  let f : ℕ → ℝ := S.indicator fun n ↦ 1 / (n : ℝ)
  have hf (n : ℕ) : 0 ≤ f n := by
    simp only [f, Set.indicator_apply]
    split_ifs <;> positivity
  -- The sum of `f` over the dyadic block `[2 ^ k, 2 ^ (k + 1))`.
  let b (k : ℕ) : ℝ := ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n
  -- The counting hypothesis makes the block sums `O((k + 1) ^ (-a))`.
  obtain ⟨C, hC⟩ := hcount.bound
  have htwo : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hb : Summable b := by
    refine .of_norm_bounded_eventually_nat
      (((Real.summable_one_div_nat_add_rpow 1 a).2 ha).mul_left (2 * C / Real.log 2 ^ a)) ?_
    filter_upwards [htwo.eventually hC] with k hk
    have hlog : Real.log ((2 : ℝ) ^ (k + 1)) ^ a = ((k : ℝ) + 1) ^ a * Real.log 2 ^ a := by
      rw [Real.log_pow, ← Real.mul_rpow (by positivity) (Real.log_nonneg one_le_two)]
      push_cast
      ring_nf
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), hlog, Real.norm_of_nonneg (by positivity)] at hk
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ hf n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    refine (sum_Ico_two_pow_indicator_one_div_le S k).trans ?_
    calc _ ≤ C * ((2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) ^ a * Real.log 2 ^ a)) / 2 ^ k := by
          gcongr
      _ = _ := by
          rw [pow_succ]
          field_simp
  -- The partial sums of `f` are bounded by the sum of the block sums.
  have hrange (K : ℕ) : ∑ n ∈ Finset.range (2 ^ K), f n = ∑ k ∈ Finset.range K, b k := by
    induction K with
    | zero => simp [f]
    | succ K ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos K.le_succ), ih,
        Finset.sum_range_succ]
  refine (summable_subtype_iff_indicator (f := fun n : ℕ ↦ 1 / (n : ℝ))).2 ?_
  refine summable_of_sum_range_le hf (c := ∑' k, b k) fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, f n ≤ ∑ n ∈ Finset.range (2 ^ N), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 Nat.lt_two_pow_self.le) fun n _ _ ↦ hf n
    _ = ∑ k ∈ Finset.range N, b k := hrange N
    _ ≤ ∑' k, b k :=
        hb.sum_le_tsum _ fun k _ ↦ Finset.sum_nonneg fun n _ ↦ hf n

end Set
