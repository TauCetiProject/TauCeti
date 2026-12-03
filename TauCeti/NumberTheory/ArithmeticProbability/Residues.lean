/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Divisibility
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.ZMod.Basic

/-!
# Residues of a uniform positive integer

For `m : ℕ` put `N = m + 1` and let `μ_N = empiricalMeasure (· + 1) m` be the uniform probability
measure on `{1, …, N}`. Fix a positive modulus `d` and write `R = N % d`. This file computes the law
of the residue of the sample in `ZMod d` exactly and compares it with the uniform law on `ZMod d`.

Because the sample starts at `1` rather than `0`, the residues that receive an extra point are
those `a` whose shifted representative `(a - 1).val` is below `R`; we call them *heavy*. There are
exactly `R` of them.

* Each residue `a` has probability `(⌊N / d⌋ + 1_{(a - 1).val < R}) / N`
  (`empiricalMeasure_add_one_real_natCast_eq`), so it differs from `1 / d` by the signed error
  `(1_{(a - 1).val < R} - R / d) / N`: positive, equal to `(d - R) / (N d)`, on heavy residues and
  negative, equal to `-R / (N d)`, on the others. Every atom error is less than `1 / N` in absolute
  value.
* The atom errors sum in absolute value to exactly `2 R (d - R) / (N d)`; half of this is the total
  variation distance from the uniform law.
* For every set `A` of residues, the probability that the residue lies in `A` is within
  `R (d - R) / (N d)` of `|A| / d`, and the set of heavy residues attains this bound. More
  generally, for a statistic `F : ZMod d → ℝ` with values in `[L, U]`, the average of `F` over the
  residues of the sample is within `(U - L) R (d - R) / (N d)` of the uniform average of `F`.
* Over a complete period, `d ∣ N`, the residue is exactly uniform.

The residue `0` is never heavy: its event is `d ∣ n`, with the divisibility probability
`⌊N / d⌋ / N` of `TauCeti.Probability.empiricalMeasure_add_one_real_dvd`, whose error against
`1 / d` is never positive. Other residues may have positive error.

## References

* T. Tao, *254A, Supplement 4: Probabilistic models and heuristics for the primes*, lecture
  notes (2015), Section 3.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti

namespace Probability

variable {d : ℕ} [NeZero d]

/-- Among `0, …, n - 1`, the number of `k` with `k + 1 ≡ a (mod d)` is `⌊n / d⌋`, plus one when the
shifted representative `(a - 1).val` is below `n % d`. -/
theorem card_filter_range_natCast_add_one_eq (n : ℕ) (a : ZMod d) :
    #{k ∈ range n | ((k + 1 : ℕ) : ZMod d) = a} =
      n / d + if (a - 1).val < n % d then 1 else 0 := by
  have h : {k ∈ range n | ((k + 1 : ℕ) : ZMod d) = a} =
      {k ∈ range n | k ≡ (a - 1).val [MOD d]} := by
    refine filter_congr fun k _ => ?_
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_succ, eq_sub_iff_add_eq]
  rw [h, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card n (NeZero.pos d),
    Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- Exactly `n % d` residues `a` modulo `d` have `(a - 1).val < n % d`. -/
theorem card_filter_val_sub_one_lt_mod (n : ℕ) :
    #{a : ZMod d | (a - 1).val < n % d} = n % d := by
  have h := card_eq_sum_card_fiberwise (f := fun k : ℕ => ((k + 1 : ℕ) : ZMod d))
    (s := range n) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
  simp only [card_range, card_filter_range_natCast_add_one_eq, sum_add_distrib, sum_const,
    card_univ, ZMod.card, smul_eq_mul, sum_boole, Nat.cast_id] at h
  -- Counting `0, …, n - 1` by the residue of `k + 1` gives `n = d ⌊n / d⌋ + #{a | …}`.
  have := Nat.div_add_mod n d
  omega

/-- Under the uniform probability measure on `{1, …, N}`, the residue `a` modulo `d` has
probability `(⌊N / d⌋ + 1_{(a - 1).val < N % d}) / N`. The shift by one reflects that the sample
starts at `1`. -/
theorem empiricalMeasure_add_one_real_natCast_eq (m : ℕ) (a : ZMod d) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} =
      (((m + 1) / d : ℕ) + if (a - 1).val < (m + 1) % d then 1 else 0) / (m + 1 : ℝ) := by
  rw [← integral_indicator_one .of_discrete, integral_empiricalMeasure_add_one, smul_eq_mul,
    inv_mul_eq_div]
  congr 1
  have h : ∑ k ∈ range (m + 1), {n : ℕ | (n : ZMod d) = a}.indicator (1 : ℕ → ℝ) (k + 1) =
      #{k ∈ range (m + 1) | ((k + 1 : ℕ) : ZMod d) = a} := by
    rw [← sum_boole]
    exact sum_congr rfl fun k _ => by simp [Set.indicator_apply]
  rw [h, card_filter_range_natCast_add_one_eq]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The signed error of the probability of the residue `a` modulo `d` against the uniform value
`1 / d` is `(1_{(a - 1).val < N % d} - (N % d) / d) / N`. -/
theorem empiricalMeasure_add_one_real_natCast_eq_sub_inv (m : ℕ) (a : ZMod d) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} - (d : ℝ)⁻¹ =
      ((if (a - 1).val < (m + 1) % d then 1 else 0) - ((m + 1) % d : ℕ) / (d : ℝ)) /
        (m + 1 : ℝ) := by
  rw [empiricalMeasure_add_one_real_natCast_eq]
  have hdiv := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod (m + 1) d)
  push_cast at hdiv
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hm : (m + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero m
  generalize (if (a - 1).val < (m + 1) % d then (1 : ℝ) else 0) = c
  field_simp
  linear_combination hdiv

/-- The probability of each residue modulo `d` is within less than `1 / N` of the uniform value
`1 / d`. -/
theorem abs_empiricalMeasure_add_one_real_natCast_eq_sub_inv_lt (m : ℕ) (a : ZMod d) :
    |(empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} - (d : ℝ)⁻¹| <
      (m + 1 : ℝ)⁻¹ := by
  have hm : (0 : ℝ) < m + 1 := Nat.cast_add_one_pos m
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hR : (((m + 1) % d : ℕ) : ℝ) / d < 1 :=
    (div_lt_one hd).2 (Nat.cast_lt.2 (Nat.mod_lt _ (NeZero.pos d)))
  rw [empiricalMeasure_add_one_real_natCast_eq_sub_inv, abs_div, abs_of_pos hm,
    div_lt_iff₀ hm, inv_mul_cancel₀ hm.ne', abs_lt]
  split_ifs with h
  · have hR0 : (0 : ℝ) < (((m + 1) % d : ℕ) : ℝ) / d :=
      div_pos (Nat.cast_pos.2 (Nat.zero_le _ |>.trans_lt h)) hd
    constructor <;> linarith
  · have hR0 : (0 : ℝ) ≤ (((m + 1) % d : ℕ) : ℝ) / d := by positivity
    constructor <;> linarith

/-- Over a complete period, `d ∣ N`, every residue modulo `d` has probability exactly `1 / d`. -/
theorem empiricalMeasure_add_one_real_natCast_eq_of_dvd {m : ℕ} (h : d ∣ m + 1) (a : ZMod d) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} = (d : ℝ)⁻¹ := by
  have := empiricalMeasure_add_one_real_natCast_eq_sub_inv m a
  simpa [Nat.mod_eq_zero_of_dvd h, sub_eq_zero] using this

/-- The absolute errors of the residue probabilities modulo `d` against the uniform value `1 / d`
sum to exactly `2 R (d - R) / (N d)`, where `R = N % d`. Half of this sum is the total variation
distance between the law of the residue and the uniform law on `ZMod d`. -/
theorem sum_abs_empiricalMeasure_add_one_real_natCast_eq_sub_inv (m : ℕ) :
    ∑ a : ZMod d,
        |(empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} - (d : ℝ)⁻¹| =
      2 * ((m + 1) % d : ℕ) * (d - ((m + 1) % d : ℕ)) / ((m + 1) * d) := by
  have hm : (0 : ℝ) < m + 1 := Nat.cast_add_one_pos m
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hRd : (((m + 1) % d : ℕ) : ℝ) ≤ d := Nat.cast_le.2 (Nat.mod_lt _ (NeZero.pos d)).le
  have key (a : ZMod d) :
      |(empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} - (d : ℝ)⁻¹| =
        if (a - 1).val < (m + 1) % d then ((d : ℝ) - ((m + 1) % d : ℕ)) / ((m + 1) * d)
        else (((m + 1) % d : ℕ) : ℝ) / ((m + 1) * d) := by
    rw [empiricalMeasure_add_one_real_natCast_eq_sub_inv]
    split_ifs
    · rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 ((div_le_one hd).2 hRd)) hm.le)]
      field_simp
    · have : (0 : ℝ) - ((m + 1) % d : ℕ) / d ≤ 0 := by
        rw [zero_sub, neg_nonpos]
        positivity
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg this hm.le)]
      field_simp
      ring
  simp_rw [key]
  rw [sum_ite, sum_const, sum_const, card_filter_val_sub_one_lt_mod, filter_not, card_sdiff,
    card_univ, ZMod.card, inter_eq_left.2 (subset_univ _), card_filter_val_sub_one_lt_mod,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (Nat.mod_lt _ (NeZero.pos d)).le]
  field_simp
  ring

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Averaging a function of the residue modulo `d` over `{1, …, N}` is weighting each residue by its
probability. -/
theorem integral_empiricalMeasure_add_one_natCast_eq_sum (m : ℕ) (F : ZMod d → E) :
    ∫ n, F (n : ZMod d) ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ a, (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} • F a := by
  rw [integral_empiricalMeasure_add_one,
    ← sum_fiberwise' (range (m + 1)) (fun k : ℕ => ((k + 1 : ℕ) : ZMod d)) F, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, empiricalMeasure_add_one_real_natCast_eq,
    card_filter_range_natCast_add_one_eq, inv_mul_eq_div]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Over a complete period, `d ∣ N`, averaging a function of the residue modulo `d` over
`{1, …, N}` is averaging it uniformly over `ZMod d`. -/
theorem integral_empiricalMeasure_add_one_natCast_of_dvd {m : ℕ} (h : d ∣ m + 1)
    (F : ZMod d → E) :
    ∫ n, F (n : ZMod d) ∂(empiricalMeasure (· + 1) m : Measure ℕ) = (d : ℝ)⁻¹ • ∑ a, F a := by
  simp_rw [integral_empiricalMeasure_add_one_natCast_eq_sum,
    empiricalMeasure_add_one_real_natCast_eq_of_dvd h, smul_sum]

end Integral

/-- The error of the residue average of `F` against its uniform average, split between the heavy
residues, each overweighted by `(d - R) / (N d)`, and the others, each underweighted by
`R / (N d)`. -/
private lemma integral_empiricalMeasure_add_one_natCast_sub_eq (m : ℕ) (F : ZMod d → ℝ) :
    ∫ n, F (n : ZMod d) ∂(empiricalMeasure (· + 1) m : Measure ℕ) - (d : ℝ)⁻¹ * ∑ a, F a =
      (d - ((m + 1) % d : ℕ)) / ((m + 1) * d) * ∑ a with (a - 1).val < (m + 1) % d, F a -
        (((m + 1) % d : ℕ) : ℝ) / ((m + 1) * d) * ∑ a with ¬(a - 1).val < (m + 1) % d, F a := by
  have hm : (m + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have key (a : ZMod d) :
      ((empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) = a} - (d : ℝ)⁻¹) * F a =
        if (a - 1).val < (m + 1) % d then (d - ((m + 1) % d : ℕ)) / ((m + 1) * d) * F a
        else -((((m + 1) % d : ℕ) : ℝ) / ((m + 1) * d) * F a) := by
    rw [empiricalMeasure_add_one_real_natCast_eq_sub_inv]
    split_ifs
    · field_simp
    · field_simp
      ring
  rw [integral_empiricalMeasure_add_one_natCast_eq_sum, mul_sum, ← sum_sub_distrib]
  simp_rw [smul_eq_mul]
  simp_rw [← sub_mul, key]
  rw [sum_ite, sum_neg_distrib, ← mul_sum, ← mul_sum, ← sub_eq_add_neg]

/-- For a function `F` of the residue modulo `d` with values in `[L, U]`, its average over
`{1, …, N}` is within `(U - L) R (d - R) / (N d)` of its uniform average over `ZMod d`, where
`R = N % d`. -/
theorem abs_integral_empiricalMeasure_add_one_natCast_sub_le (m : ℕ) {F : ZMod d → ℝ} {L U : ℝ}
    (hL : ∀ a, L ≤ F a) (hU : ∀ a, F a ≤ U) :
    |∫ n, F (n : ZMod d) ∂(empiricalMeasure (· + 1) m : Measure ℕ) - (d : ℝ)⁻¹ * ∑ a, F a| ≤
      (U - L) * ((m + 1) % d : ℕ) * (d - ((m + 1) % d : ℕ)) / ((m + 1) * d) := by
  rw [integral_empiricalMeasure_add_one_natCast_sub_eq]
  set R : ℕ := (m + 1) % d
  have hRd : R ≤ d := (Nat.mod_lt _ (NeZero.pos d)).le
  have hcard : #{a : ZMod d | (a - 1).val < R} = R := card_filter_val_sub_one_lt_mod _
  have hcard' : #{a : ZMod d | ¬(a - 1).val < R} = d - R := by
    rw [filter_not, card_sdiff, card_univ, ZMod.card, inter_eq_left.2 (subset_univ _), hcard]
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hdR : (0 : ℝ) ≤ d - R := sub_nonneg.2 (Nat.cast_le.2 hRd)
  have hc₁ : (0 : ℝ) ≤ (d - R) / ((m + 1) * d) := by positivity
  have hc₂ : (0 : ℝ) ≤ R / ((m + 1) * d) := by positivity
  -- Bound each of the two partial sums by the number of its terms times `L` and `U`.
  have h₁L := card_nsmul_le_sum {a : ZMod d | (a - 1).val < R} F L fun a _ => hL a
  have h₁U := sum_le_card_nsmul {a : ZMod d | (a - 1).val < R} F U fun a _ => hU a
  have h₂L := card_nsmul_le_sum {a : ZMod d | ¬(a - 1).val < R} F L fun a _ => hL a
  have h₂U := sum_le_card_nsmul {a : ZMod d | ¬(a - 1).val < R} F U fun a _ => hU a
  rw [hcard, nsmul_eq_mul] at h₁L h₁U
  rw [hcard', nsmul_eq_mul, Nat.cast_sub hRd] at h₂L h₂U
  rw [abs_le]
  constructor
  · linear_combination mul_le_mul_of_nonneg_left h₁L hc₁ + mul_le_mul_of_nonneg_left h₂U hc₂
  · linear_combination mul_le_mul_of_nonneg_left h₁U hc₁ + mul_le_mul_of_nonneg_left h₂L hc₂

/-- For every set `A` of residues modulo `d`, the probability that the residue of a uniform sample
from `{1, …, N}` lies in `A` is within `R (d - R) / (N d)` of `|A| / d`, where `R = N % d`. The
heavy residues attain the bound
(`empiricalMeasure_add_one_real_val_natCast_sub_one_lt_sub_div`). -/
theorem abs_empiricalMeasure_add_one_real_natCast_mem_sub_le (m : ℕ) (A : Finset (ZMod d)) :
    |(empiricalMeasure (· + 1) m : Measure ℕ).real {n | (n : ZMod d) ∈ A} - #A / (d : ℝ)| ≤
      ((m + 1) % d : ℕ) * (d - ((m + 1) % d : ℕ)) / ((m + 1) * d) := by
  have h := abs_integral_empiricalMeasure_add_one_natCast_sub_le m
    (F := fun a => if a ∈ A then (1 : ℝ) else 0) (L := 0) (U := 1)
    (fun a => by split_ifs <;> norm_num) (fun a => by split_ifs <;> norm_num)
  rw [sub_zero, one_mul] at h
  convert h using 3
  · rw [← integral_indicator_one .of_discrete]
    simp [Set.indicator_apply]
  · simp [div_eq_inv_mul]

/-- The heavy residues `a`, those with `(a - 1).val < R` where `R = N % d`, are hit with probability
exactly `R (d - R) / (N d)` more than their uniform share `R / d`. -/
theorem empiricalMeasure_add_one_real_val_natCast_sub_one_lt_sub_div (m : ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ((n : ZMod d) - 1).val < (m + 1) % d} -
        ((m + 1) % d : ℕ) / (d : ℝ) =
      ((m + 1) % d : ℕ) * (d - ((m + 1) % d : ℕ)) / ((m + 1) * d) := by
  have h := integral_empiricalMeasure_add_one_natCast_sub_eq (d := d) m
    (fun a => if (a - 1).val < (m + 1) % d then (1 : ℝ) else 0)
  rw [sum_boole, card_filter_val_sub_one_lt_mod, sum_ite_of_true fun _ ha => (mem_filter.1 ha).2,
    sum_ite_of_false fun _ ha => (mem_filter.1 ha).2, sum_const, sum_const_zero,
    card_filter_val_sub_one_lt_mod, nsmul_eq_mul, mul_one, mul_zero, sub_zero] at h
  rw [← integral_indicator_one .of_discrete]
  convert h using 1
  · simp [Set.indicator_apply, div_eq_inv_mul]
  · ring

end Probability

end TauCeti
