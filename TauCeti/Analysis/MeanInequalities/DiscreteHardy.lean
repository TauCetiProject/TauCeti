/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Discrete Hardy inequalities with geometric weights

For `s > 0`, `ρ > 0` and every exponent `0 < q ≤ ∞` there is a constant `C` such that every
sequence `a : ℕ → ℝ≥0∞` satisfies the two inequalities

`‖(2^{ks} (∑_{j ≥ k} a_j^ρ)^{1/ρ})_k‖_{ℓ_q} ≤ C ‖(2^{ks} a_k)_k‖_{ℓ_q}` (tails),

`‖(2^{-ks} (∑_{j ≤ k} a_j^ρ)^{1/ρ})_k‖_{ℓ_q} ≤ C ‖(2^{-ks} a_k)_k‖_{ℓ_q}` (partial sums).

The `ℓ_q` quasi-norm of a sequence is its `L^q` seminorm `eLpNorm · q count` for the counting
measure. These inequalities hold for the whole range `0 < q ≤ ∞` and `ρ > 0`: neither is assumed
to be at least `1`. They are the basic tool of approximation theory for comparing the decay of a
sequence of errors of best approximation `E_{2^k}(f)` at dyadic levels with the decay of the
blocks of a decomposition of `f`, and of the discrete real interpolation method.

## Main results

* `TauCeti.exists_eLpNorm_iSup_two_rpow_neg_mul_abs_sub_mul_le`: for `c > 0`, the two-sided
  geometric maximal function `k ↦ ⨆ j, 2^{-c|k - j|} b_j` is bounded on `ℓ_q` for every `q`.
* `TauCeti.exists_eLpNorm_two_rpow_mul_rpow_tsum_le`: the tail inequality.
* `TauCeti.exists_eLpNorm_two_rpow_neg_mul_rpow_sum_range_le`: the partial-sum inequality.

## Implementation notes

The usual route writes the left-hand sides as convolutions with geometric sequences and applies
Young's inequality in `ℓ_{q/ρ}`, which needs `q ≥ ρ`, and a separate argument for `q < ρ`. Both
cases are avoided here by a domination of the terms by a maximal function. With `b_j = 2^{js} a_j`,
each term of the tail satisfies `2^{ks} a_j = 2^{-(j - k)s / 2} 2^{-(j - k)s / 2} b_j`, and the
second factor times `b_j` is at most `M_k = ⨆ j, 2^{-s|k - j| / 2} b_j`; so the `ρ`-sum is at most
`(∑_m 2^{-sρ|m| / 2}) M_k^ρ`, with a constant independent of `k`. The partial sums are handled in
the same way with `b_j = 2^{-js} a_j`. It remains to bound `M` on `ℓ_q`: for `q = ∞` because the
weights are at most `1`, and for `q < ∞` because `M_k^q ≤ ∑_j 2^{-sq|k - j| / 2} b_j^q`, whose sum
over `k` is at most `(∑_m 2^{-sq|m| / 2}) ∑_j b_j^q`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 2 (Hardy inequalities for sequences).
* R. A. DeVore and V. A. Popov, *Interpolation of Besov spaces*, Trans. Amer. Math. Soc. **305**
  (1988), 397–414.
-/

public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

/-- If the terms `x i` are dominated by `2^{-c|k - e i|} M` along an injective reindexing `e` of
`ℕ`, then `(∑ x_i^ρ)^{1/ρ} ≤ (∑_{m ∈ ℤ} 2^{-cρ|m|})^{1/ρ} M`. -/
private theorem rpow_tsum_rpow_le_of_le {ι : Type*} {c ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} {e : ι → ℕ}
    (he : Function.Injective e) {x : ι → ℝ≥0∞} {M : ℝ≥0∞}
    (hx : ∀ i, x i ≤ (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - e i|)) * M) :
    (∑' i, x i ^ ρ) ^ (1 / ρ) ≤
      (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * ρ * |(m : ℝ)|))) ^ (1 / ρ) * M := by
  have hterm (j : ℕ) : ((2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * M) ^ ρ =
      (2 : ℝ≥0∞) ^ (-(c * ρ * |(k : ℝ) - j|)) * M ^ ρ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hρ.le, ← ENNReal.rpow_mul]
    congr 2
    ring
  have hsum : ∑' i, x i ^ ρ ≤ (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * ρ * |(m : ℝ)|))) * M ^ ρ :=
    calc ∑' i, x i ^ ρ
        ≤ ∑' i, ((2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - e i|)) * M) ^ ρ :=
          tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (hx i) hρ.le
      _ ≤ ∑' j : ℕ, ((2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * M) ^ ρ :=
          tsum_comp_le_tsum_of_injective he fun j : ℕ ↦
            ((2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * M) ^ ρ
      _ = (∑' j : ℕ, (2 : ℝ≥0∞) ^ (-(c * ρ * |(k : ℝ) - j|))) * M ^ ρ := by
          simp only [hterm, ENNReal.tsum_mul_right]
      _ ≤ _ := by
          gcongr
          exact tsum_two_rpow_neg_mul_abs_natCast_sub_le (c * ρ) k
  calc (∑' i, x i ^ ρ) ^ (1 / ρ)
      ≤ ((∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * ρ * |(m : ℝ)|))) * M ^ ρ) ^ (1 / ρ) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hρ.ne', ENNReal.rpow_one]

/-- For `q < ∞`, the two-sided geometric maximal function `k ↦ ⨆ j, 2^{-c|k - j|} b_j` is bounded
on `ℓ_q` with constant `(∑_{m ∈ ℤ} 2^{-cq|m|})^{1/q}`. -/
theorem eLpNorm_iSup_two_rpow_neg_mul_abs_sub_mul_le {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (c : ℝ) (b : ℕ → ℝ≥0∞) :
    eLpNorm (fun k : ℕ ↦ ⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) q count ≤
      (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * q.toReal * |(m : ℝ)|))) ^ (1 / q.toReal) *
        eLpNorm b q count := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  set Z := ∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * q.toReal * |(m : ℝ)|))
  have hterm (k j : ℕ) : ((2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) ^ q.toReal =
      (2 : ℝ≥0∞) ^ (-(c * q.toReal * |(j : ℝ) - k|)) * b j ^ q.toReal := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul, abs_sub_comm]
    congr 2
    ring
  have hsum : ∑' k : ℕ, (⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) ^ q.toReal ≤
      Z * ∑' j : ℕ, b j ^ q.toReal :=
    calc ∑' k : ℕ, (⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) ^ q.toReal
        ≤ ∑' k : ℕ, ∑' j : ℕ, ((2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) ^ q.toReal := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [ENNReal.iSup_rpow_of_pos hq']
          exact iSup_le fun j ↦ le_tsum
            (fun j : ℕ ↦ ((2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) ^ q.toReal) j
      _ = ∑' j : ℕ, (∑' k : ℕ, (2 : ℝ≥0∞) ^ (-(c * q.toReal * |(j : ℝ) - k|))) *
            b j ^ q.toReal := by
          simp only [hterm]
          rw [tsum_comm]
          simp only [ENNReal.tsum_mul_right]
      _ ≤ ∑' j : ℕ, Z * b j ^ q.toReal :=
          tsum_le_tsum fun j ↦ by
            gcongr
            exact tsum_two_rpow_neg_mul_abs_natCast_sub_le (c * q.toReal) j
      _ = Z * ∑' j : ℕ, b j ^ q.toReal := ENNReal.tsum_mul_left
  simp only [eLpNorm_count_eq_tsum hq0 hq, eNorm_eq_self]
  calc (∑' k : ℕ, (⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) ^ q.toReal) ^
        (1 / q.toReal)
      ≤ (Z * ∑' j : ℕ, b j ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- **The two-sided geometric maximal function is bounded on `ℓ_q`.** For `c > 0` and every
exponent `q` there is a constant `C` such that every `b : ℕ → ℝ≥0∞` satisfies
`‖(⨆ j, 2^{-c|k - j|} b_j)_k‖_{ℓ_q} ≤ C ‖b‖_{ℓ_q}`. -/
theorem exists_eLpNorm_iSup_two_rpow_neg_mul_abs_sub_mul_le {c : ℝ} (hc : 0 < c) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ b : ℕ → ℝ≥0∞,
      eLpNorm (fun k : ℕ ↦ ⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j) q count ≤
        C * eLpNorm b q count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, fun b ↦ by simp [eLpNorm_exponent_zero .of_discrete]⟩
  rcases eq_or_ne q ∞ with rfl | hq
  · refine ⟨1, fun b ↦ ?_⟩
    simp only [eLpNorm_count_top, eNorm_eq_self, ENNReal.coe_one, one_mul]
    refine iSup_le fun k ↦ iSup_le fun j ↦ ?_
    calc (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) * b j ≤ 1 * b j := by
          gcongr
          exact (ENNReal.rpow_le_rpow_of_exponent_le one_le_two
            (neg_nonpos.2 (by positivity))).trans_eq ENNReal.rpow_zero
      _ ≤ ⨆ j, b j := by rw [one_mul]; exact le_iSup b j
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hZ : (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * q.toReal * |(m : ℝ)|))) ^ (1 / q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (tsum_two_rpow_neg_mul_abs_ne_top (mul_pos hc hq'))
  refine ⟨((∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * q.toReal * |(m : ℝ)|))) ^ (1 / q.toReal)).toNNReal,
    fun b ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hZ]
  exact eLpNorm_iSup_two_rpow_neg_mul_abs_sub_mul_le hq0 hq c b

/-- Passing from a pointwise domination by the two-sided geometric maximal function of `b`, with
the constant `(∑_{m ∈ ℤ} 2^{-sρ|m|/2})^{1/ρ}` produced by `rpow_tsum_rpow_le_of_le`, to an `ℓ_q`
bound by `b`. -/
private theorem exists_eLpNorm_le_of_le_iSup {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ f b : ℕ → ℝ≥0∞,
      (∀ k, f k ≤ (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(s / 2 * ρ * |(m : ℝ)|))) ^ (1 / ρ) *
        ⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - j|)) * b j) →
        eLpNorm f q count ≤ C * eLpNorm b q count := by
  set Z := (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(s / 2 * ρ * |(m : ℝ)|))) ^ (1 / ρ)
  have hZ : Z ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (tsum_two_rpow_neg_mul_abs_ne_top (by positivity))
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_iSup_two_rpow_neg_mul_abs_sub_mul_le (half_pos hs) q
  refine ⟨Z.toNNReal * C₁, fun f b hf ↦ ?_⟩
  calc eLpNorm f q count
      ≤ Z.toNNReal *
          eLpNorm (fun k : ℕ ↦ ⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - j|)) * b j) q count :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul' .of_discrete
          (.of_forall fun k ↦ by simpa only [eNorm_eq_self, ENNReal.coe_toNNReal hZ] using hf k) q
    _ ≤ Z.toNNReal * (C₁ * eLpNorm b q count) := by gcongr; exact hC₁ b
    _ = (Z.toNNReal * C₁ : ℝ≥0) * eLpNorm b q count := by push_cast; ring

/-- `2^x * 2^y = 1` in `ℝ≥0∞` when `x + y = 0`. -/
private theorem two_rpow_mul_two_rpow_of_add_eq_zero {x y : ℝ} (h : x + y = 0) :
    (2 : ℝ≥0∞) ^ x * 2 ^ y = 1 := by
  rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, h, ENNReal.rpow_zero]

/-- **Discrete Hardy inequality for tails.** For `s > 0`, `ρ > 0` and every exponent `q` there is
a constant `C` such that every `a : ℕ → ℝ≥0∞` satisfies
`‖(2^{ks} (∑_{j ≥ k} a_j^ρ)^{1/ρ})_k‖_{ℓ_q} ≤ C ‖(2^{ks} a_k)_k‖_{ℓ_q}`. -/
theorem exists_eLpNorm_two_rpow_mul_rpow_tsum_le {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ a : ℕ → ℝ≥0∞,
      eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * (∑' j, a (k + j) ^ ρ) ^ (1 / ρ)) q
          count ≤
        C * eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * a k) q count := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_le_iSup hs hρ q
  refine ⟨C, fun a ↦ hC _ _ fun k ↦ ?_⟩
  set Z := (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(s / 2 * ρ * |(m : ℝ)|))) ^ (1 / ρ)
  set M := ⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - j|)) * (2 ^ ((j : ℝ) * s) * a j)
  -- Each term of the tail is dominated by the maximal function.
  have hx (i : ℕ) : a (k + i) ≤
      (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - (k + i : ℕ)|)) * (2 ^ (-((k : ℝ) * s)) * M) := by
    have habs : |(k : ℝ) - (k + i : ℕ)| = i := by push_cast; simp
    have hM := le_iSup (fun j : ℕ ↦
      (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - j|)) * (2 ^ ((j : ℝ) * s) * a j)) (k + i)
    calc a (k + i)
        = ((2 : ℝ≥0∞) ^ (-(s / 2 * i)) * 2 ^ (-((k : ℝ) * s))) *
            ((2 : ℝ≥0∞) ^ (-(s / 2 * i)) * 2 ^ (((k + i : ℕ) : ℝ) * s)) * a (k + i) := by
          rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
            ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
            two_rpow_mul_two_rpow_of_add_eq_zero (by push_cast; ring), one_mul]
      _ ≤ ((2 : ℝ≥0∞) ^ (-(s / 2 * i)) * 2 ^ (-((k : ℝ) * s))) * M := by
          rw [mul_assoc]
          gcongr
          simpa only [habs, mul_assoc] using hM
      _ = _ := by rw [habs, mul_assoc]
  calc (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * (∑' j, a (k + j) ^ ρ) ^ (1 / ρ)
      ≤ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * (Z * (2 ^ (-((k : ℝ) * s)) * M)) := by
        gcongr
        exact rpow_tsum_rpow_le_of_le hρ (add_right_injective k) hx
    _ = Z * M := by
        rw [mul_left_comm, ← mul_assoc ((2 : ℝ≥0∞) ^ ((k : ℝ) * s)),
          two_rpow_mul_two_rpow_of_add_eq_zero (by ring), one_mul]

/-- **Discrete Hardy inequality for partial sums.** For `s > 0`, `ρ > 0` and every exponent `q`
there is a constant `C` such that every `a : ℕ → ℝ≥0∞` satisfies
`‖(2^{-ks} (∑_{j ≤ k} a_j^ρ)^{1/ρ})_k‖_{ℓ_q} ≤ C ‖(2^{-ks} a_k)_k‖_{ℓ_q}`. -/
theorem exists_eLpNorm_two_rpow_neg_mul_rpow_sum_range_le {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ a : ℕ → ℝ≥0∞,
      eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (-((k : ℝ) * s)) *
          (∑ j ∈ Finset.range (k + 1), a j ^ ρ) ^ (1 / ρ)) q count ≤
        C * eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (-((k : ℝ) * s)) * a k) q count := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_le_iSup hs hρ q
  refine ⟨C, fun a ↦ hC _ _ fun k ↦ ?_⟩
  set Z := (∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(s / 2 * ρ * |(m : ℝ)|))) ^ (1 / ρ)
  set M := ⨆ j : ℕ, (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - j|)) * (2 ^ (-((j : ℝ) * s)) * a j)
  -- Each term of the partial sum is dominated by the maximal function.
  have hx (j : Finset.range (k + 1)) : a j ≤
      (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - (j : ℕ)|)) * (2 ^ ((k : ℝ) * s) * M) := by
    have hjk : ((j : ℕ) : ℝ) ≤ k := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property)
    have habs : |(k : ℝ) - (j : ℕ)| = k - (j : ℕ) := abs_of_nonneg (sub_nonneg.2 hjk)
    have hM := le_iSup (fun i : ℕ ↦
      (2 : ℝ≥0∞) ^ (-(s / 2 * |(k : ℝ) - i|)) * (2 ^ (-((i : ℝ) * s)) * a i)) j
    calc a j
        = ((2 : ℝ≥0∞) ^ (-(s / 2 * (k - (j : ℕ)))) * 2 ^ ((k : ℝ) * s)) *
            ((2 : ℝ≥0∞) ^ (-(s / 2 * (k - (j : ℕ)))) * 2 ^ (-(((j : ℕ) : ℝ) * s))) * a j := by
          rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
            ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
            two_rpow_mul_two_rpow_of_add_eq_zero (by ring), one_mul]
      _ ≤ ((2 : ℝ≥0∞) ^ (-(s / 2 * (k - (j : ℕ)))) * 2 ^ ((k : ℝ) * s)) * M := by
          rw [mul_assoc]
          gcongr
          simpa only [habs, mul_assoc] using hM
      _ = _ := by rw [habs, mul_assoc]
  calc (2 : ℝ≥0∞) ^ (-((k : ℝ) * s)) * (∑ j ∈ Finset.range (k + 1), a j ^ ρ) ^ (1 / ρ)
      ≤ (2 : ℝ≥0∞) ^ (-((k : ℝ) * s)) * (Z * (2 ^ ((k : ℝ) * s) * M)) := by
        gcongr
        rw [← Finset.tsum_subtype]
        exact rpow_tsum_rpow_le_of_le hρ Subtype.val_injective hx
    _ = Z * M := by
        rw [mul_left_comm, ← mul_assoc ((2 : ℝ≥0∞) ^ (-((k : ℝ) * s))),
          two_rpow_mul_two_rpow_of_add_eq_zero (by ring), one_mul]

end TauCeti
