/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Group.Int
import TauCeti.Algebra.Order.Ring.Int.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.PSeries.Tail
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums weighted by `(1 + ‖x‖) ^ s`

On a seminormed additive group, the weights `(1 + ‖x‖) ^ s` define the weighted `ℓ²` spaces.
On the circle these correspond, through Fourier coefficients, to the Sobolev spaces `H^s`. This
file records bounds for unconditional sums in `ℝ≥0∞`, including tail bounds on `ℤ` for weights
that are powers of `|k|`.

## Main statements

* `TauCeti.sq_tsum_le_tsum_one_add_norm_rpow_mul`: by the Cauchy–Schwarz inequality, a weighted
  `ℓ²` family is summable whenever the weights `(1 + ‖x‖) ^ (-2 s)` are:
  `(∑' x, h x) ^ 2 ≤ (∑' x, (1 + ‖x‖) ^ (-2 s)) * ∑' x, ((1 + ‖x‖) ^ s * h x) ^ 2`.
* `TauCeti.ofReal_sq_one_add_abs_rpow_mul_norm`: on `ℤ`, the real weighted square
  `((1 + |n|) ^ s * ‖v‖) ^ 2` in `ℝ≥0∞` is `((1 + ‖n‖) ^ s * ‖v‖ₑ) ^ 2`. This converts between
  real weighted sums on `ℤ` and the `ℝ≥0∞` sums used here.
* `TauCeti.sq_tsum_compl_Icc_le`: with the weights `|k| ^ (2 m)` instead, for `m > 1 / 2` and
  `N ≥ 1`, the square of the sum of an `ℝ≥0∞`-valued family over the integers outside `[-N, N]`
  is at most `2 / (2 m - 1) * N ^ (1 - 2 m)` times its weighted sum of squares over the
  same omitted frequencies.
* `TauCeti.tsum_compl_Icc_le_mul_tsum_abs_int_rpow`: the sum of a family over `|k| > N`
  is at most `N ^ (-s)` times its full sum weighted by `|k| ^ s`, for `s ≥ 0` and `N ≥ 1`.
* `TauCeti.summable_of_tsum_abs_int_rpow_mul_sq_ne_top`: for `m > 1 / 2`, a family in `ℝ≥0` on
  the integers with finite weighted sum of squares `∑ |k| ^ (2 m) a k ^ 2` is summable.
* `TauCeti.exists_sq_tsum_ite_abs_ge_add_mul_le`: over one residue class modulo `2N`, the
  corresponding bound for terms with absolute index at least `N` has rate `N ^ (-2 m)`.
* `TauCeti.exists_sum_Icc_sq_tsum_ite_abs_ge_add_mul_le`: summed over the frequencies
  `k ∈ [-N, N]`, these squared residue-class sums are at most `2 C N ^ (-2 m)` times the full
  weighted sum of squares `∑ |j| ^ (2 m) a j ^ 2`.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-- **Weighted `ℓ²` bounds `ℓ¹`.** By the Cauchy–Schwarz inequality,
`(∑' x, h x) ^ 2 ≤ (∑' x, (1 + ‖x‖) ^ (-2 s)) * ∑' x, ((1 + ‖x‖) ^ s * h x) ^ 2`
for every family `h` in `ℝ≥0∞`. On `ℤ` the first factor is finite for `s > 1 / 2`
(`TauCeti.summable_one_add_abs_int_rpow`). -/
theorem sq_tsum_le_tsum_one_add_norm_rpow_mul {G : Type*} [SeminormedAddGroup G] (s : ℝ)
    (h : G → ℝ≥0∞) :
    (∑' x, h x) ^ 2 ≤ (∑' x : G, ENNReal.ofReal ((1 + ‖x‖) ^ (-2 * s))) *
      ∑' x, (ENNReal.ofReal ((1 + ‖x‖) ^ s) * h x) ^ 2 := by
  have hw (x : G) : 0 < 1 + ‖x‖ := by positivity
  -- Weighted Cauchy–Schwarz with the weights `(1 + ‖x‖) ^ (2 s)`.
  have hinv (x : G) : (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * s)))⁻¹ =
      ENNReal.ofReal ((1 + ‖x‖) ^ (-2 * s)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (hw x) _), neg_mul,
      Real.rpow_neg (hw x).le]
  have hsq (x : G) : ENNReal.ofReal ((1 + ‖x‖) ^ (2 * s)) * h x ^ 2 =
      (ENNReal.ofReal ((1 + ‖x‖) ^ s) * h x) ^ 2 :=
    (ENNReal.sq_ofReal_rpow_mul (hw x).le s (h x)).symm
  simpa only [hinv, hsq] using sq_tsum_le_tsum_inv_mul_tsum_mul_sq h
    (fun x ↦ ENNReal.ofReal ((1 + ‖x‖) ^ (2 * s)))
    (fun x ↦ (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hw x) _)).ne')
    fun _ ↦ ENNReal.ofReal_ne_top

/-- On `ℤ`, the real weighted square `((1 + |n|) ^ s * ‖v‖) ^ 2`, viewed in `ℝ≥0∞`, is
`((1 + ‖n‖) ^ s * ‖v‖ₑ) ^ 2`. -/
theorem ofReal_sq_one_add_abs_rpow_mul_norm {X : Type*} [SeminormedAddGroup X] (s : ℝ) (n : ℤ)
    (v : X) :
    ENNReal.ofReal (((1 + |(n : ℝ)|) ^ s * ‖v‖) ^ 2) =
      (ENNReal.ofReal ((1 + ‖n‖) ^ s) * ‖v‖ₑ) ^ 2 := by
  rw [Int.norm_eq_abs, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_norm]

/-- The square of a sum over the integers outside `[-N, N]` is bounded by the weighted sum of
squares over the same omitted frequencies with the weights `|k| ^ (2 m)`, multiplied by
`2 / (2 * m - 1) * N ^ (1 - 2 * m)`, for `m > 1 / 2` and `N ≥ 1`. This follows from the
Cauchy–Schwarz inequality and the tail bound
`∑_{|k| > N} |k| ^ (-2 m) ≤ 2 N ^ (1 - 2 m) / (2 m - 1)`. -/
theorem sq_tsum_compl_Icc_le (a : ℤ → ℝ≥0∞) {m : ℝ} (hm : 1 / 2 < m) {N : ℕ}
    (hN : 1 ≤ N) :
    (∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, a k) ^ 2 ≤
      ENNReal.ofReal (2 / (2 * m - 1) * (N : ℝ) ^ (1 - 2 * m)) *
        ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
          ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)) * a k ^ 2 := by
  have hpos (k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) : 0 < |((k : ℤ) : ℝ)| ^ (2 * m) := by
    refine Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 fun h0 ↦ k.property ?_)) _
    rw [h0, Finset.mem_Icc]
    omega
  refine (sq_tsum_le_tsum_inv_mul_tsum_mul_sq
    (ι := {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) (fun k ↦ a k)
    (fun k ↦ ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)))
    (fun k ↦ (ENNReal.ofReal_pos.2 (hpos k)).ne') fun k ↦ ENNReal.ofReal_ne_top).trans ?_
  gcongr
  have hs : Summable fun k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N} ↦
      |((k : ℤ) : ℝ)| ^ (-(2 * m)) :=
    (Real.summable_abs_int_rpow (by linarith)).subtype _
  calc ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
        (ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)))⁻¹
      = ENNReal.ofReal (∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
          |((k : ℤ) : ℝ)| ^ (-(2 * m))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
        exact tsum_congr fun k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N} ↦ by
          rw [← ENNReal.ofReal_inv_of_pos (hpos k), Real.rpow_neg (abs_nonneg _)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal
        ((tsum_compl_Icc_abs_int_rpow_neg_le (by linarith) hN).trans_eq ?_)
      ring

/-- For `s ≥ 0` and `N > 0`, the sum of an `ℝ≥0∞`-valued family over the integers outside
`[-N, N]` is at most `N ^ (-s)` times its full sum weighted by `|k| ^ s`. -/
theorem tsum_compl_Icc_le_mul_tsum_abs_int_rpow (a : ℤ → ℝ≥0∞) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hN : 0 < N) :
    ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, a k ≤
      ENNReal.ofReal ((N : ℝ) ^ (-s)) * ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ s) * a k := by
  let D := ENNReal.ofReal ((N : ℝ) ^ (-s))
  let w (k : ℤ) := ENNReal.ofReal (|(k : ℝ)| ^ s) * a k
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  calc
    _ ≤ ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, D * w k := by
      refine tsum_le_tsum fun k ↦ ?_
      have hk : (N : ℤ) < |(k : ℤ)| := by
        simpa only [Finset.mem_Icc, ← abs_le, not_le] using k.property
      have hk' : (N : ℝ) ≤ |((k : ℤ) : ℝ)| := by exact_mod_cast hk.le
      have h1 : 1 ≤ D * ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ s) := by
        simp only [D]
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hN'.le, inv_mul_eq_div,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.rpow_pos_of_pos hN' _)).2
          (by simpa only [one_mul] using Real.rpow_le_rpow hN'.le hk' hs))
      simpa only [w, mul_assoc, one_mul] using mul_le_mul_left h1 (a k)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (tsum_comp_le_tsum_of_injective Subtype.val_injective w) D

/-- An integer-indexed family in `ℝ≥0` is summable if its sum of squares weighted by
`|k| ^ (2 m)` is finite for `m > 1 / 2`. -/
theorem summable_of_tsum_abs_int_rpow_mul_sq_ne_top (a : ℤ → ℝ≥0) {m : ℝ} (hm : 1 / 2 < m)
    (ha : (∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * (a k : ℝ≥0∞) ^ 2) ≠ ∞) :
    Summable a := by
  let s := Finset.Icc (-1 : ℤ) 1
  refine ENNReal.tsum_coe_ne_top_iff_summable.1 ?_
  rw [← sum_add_tsum_compl (s := s) (f := fun k ↦ (a k : ℝ≥0∞))]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.coe_ne_top, ?_⟩
  refine (ENNReal.pow_ne_top_iff.1 ?_).resolve_right (by decide : (2 : ℕ) ≠ 0)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    (sq_tsum_compl_Icc_le (fun k ↦ (a k : ℝ≥0∞)) hm (N := 1) le_rfl)
  exact ne_top_of_le_ne_top ha (tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun k : ℤ ↦ ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * (a k : ℝ≥0∞) ^ 2))

private theorem exists_sq_tsum_ite_abs_ge_add_mul_le_of_abs_le {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℤ → ℝ≥0∞) {N : ℕ}, 0 < N → ∀ {k : ℤ}, |k| ≤ N →
      (∑' l : ℤ, if (N : ℤ) ≤ |k + l * (2 * N)| then a (k + l * (2 * N)) else 0) ^ 2 ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * m))) *
          ∑' l : ℤ, ENNReal.ofReal (|((k + l * (2 * N) : ℤ) : ℝ)| ^ (2 * m)) *
            a (k + l * (2 * N)) ^ 2 := by
  let B := ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (-2 * m)
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  refine ⟨B * (2 : ℝ) ^ (2 * m), by positivity, fun a N hN k hk ↦ ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let f (l : ℤ) := k + l * (2 * N)
  let b (l : ℤ) := if (N : ℤ) ≤ |f l| then a (f l) else 0
  let D := ENNReal.ofReal ((2 / (N : ℝ)) ^ (2 * m))
  have hw (l : ℤ) : (ENNReal.ofReal ((1 + ‖l‖) ^ m) * b l) ^ 2 ≤
      D * (ENNReal.ofReal (|(f l : ℝ)| ^ (2 * m)) * a (f l) ^ 2) := by
    by_cases hl : (N : ℤ) ≤ |f l|
    · have h : (N : ℤ) * (1 + |l|) ≤ 2 * |f l| := by
        have hf : (N : ℤ) * |l| ≤ |f l| := Int.mul_abs_le_abs_add_mul_two_mul hk l
        simpa only [mul_add, mul_one, two_mul] using add_le_add hl hf
      have hle : 1 + |(l : ℝ)| ≤ 2 / (N : ℝ) * |(f l : ℝ)| := by
        have hr : (N : ℝ) * (1 + |(l : ℝ)|) ≤ 2 * |(f l : ℝ)| := by exact_mod_cast h
        rw [div_mul_eq_mul_div, le_div_iff₀ hN', mul_comm (1 + |(l : ℝ)|)]
        exact hr
      -- Raise the comparison of weights to the power `2 m` before passing to `ℝ≥0∞`.
      have hmono := Real.rpow_le_rpow (by positivity) hle (by linarith : 0 ≤ 2 * m)
      rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hmono
      rw [Int.norm_eq_abs, ENNReal.sq_ofReal_rpow_mul (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      simpa only [b, ite_eq_left hl] using
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hmono) (a (f l) ^ 2)
    · simp [b, hl]
  have hsB := summable_one_add_abs_int_rpow (r := -2 * m) (by linarith)
  have hscale : ENNReal.ofReal B * D =
      ENNReal.ofReal (B * 2 ^ (2 * m) * (N : ℝ) ^ (-(2 * m))) := by
    simp only [D]
    rw [← ENNReal.ofReal_mul hB, Real.div_rpow (by positivity) hN'.le, Real.rpow_neg hN'.le]
    simp only [div_eq_mul_inv, mul_assoc]
  refine (sq_tsum_le_tsum_one_add_norm_rpow_mul m b).trans ?_
  simp only [Int.norm_eq_abs, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsB]
  calc
    _ ≤ ENNReal.ofReal B * ∑' l, D * (ENNReal.ofReal (|(f l : ℝ)| ^ (2 * m)) * a (f l) ^ 2) :=
      mul_le_mul_right (tsum_le_tsum hw) _
    _ = _ := by rw [ENNReal.tsum_mul_left, ← mul_assoc, hscale]

/-- For `m > 1 / 2`, the square of the sum of a nonnegative family over the indices
`k + l * (2N)` of absolute value at least `N` is bounded by its weighted sum of squares
over that residue class times `C N ^ (-2 m)`. The weights are `|j| ^ (2 m)` and the grid
parameter `N` is positive. -/
theorem exists_sq_tsum_ite_abs_ge_add_mul_le {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℤ → ℝ≥0∞) {N : ℕ}, 0 < N → ∀ k : ℤ,
      (∑' l : ℤ, if (N : ℤ) ≤ |k + l * (2 * N)| then a (k + l * (2 * N)) else 0) ^ 2 ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * m))) *
          ∑' l : ℤ, ENNReal.ofReal (|((k + l * (2 * N) : ℤ) : ℝ)| ^ (2 * m)) *
            a (k + l * (2 * N)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_sq_tsum_ite_abs_ge_add_mul_le_of_abs_le hm
  refine ⟨C, hC, fun a N hN k ↦ ?_⟩
  -- Pass to the centered representative `k₀ = k - q (2N)` with `|k₀| ≤ N`.
  have h2N : (0 : ℤ) < 2 * N := by omega
  have hlo := Int.emod_nonneg (k + N) h2N.ne'
  have hhi := Int.emod_lt_of_pos (k + N) h2N
  obtain ⟨k₀, q, hk₀, rfl⟩ : ∃ k₀ q : ℤ, |k₀| ≤ N ∧ k = k₀ + q * (2 * N) :=
    ⟨(k + N) % (2 * N) - N, (k + N) / (2 * N), abs_le.2 ⟨by linarith, by linarith⟩,
      by linear_combination -Int.emod_add_ediv_mul (k + N) (2 * N)⟩
  have hshift (g : ℤ → ℝ≥0∞) :
      ∑' l : ℤ, g (k₀ + q * (2 * N) + l * (2 * N)) = ∑' l : ℤ, g (k₀ + l * (2 * N)) := by
    rw [← (Equiv.addLeft q).tsum_eq fun l ↦ g (k₀ + l * (2 * N))]
    exact tsum_congr fun l ↦ by rw [Equiv.coe_addLeft, add_mul, add_assoc]
  rw [hshift fun j ↦ if (N : ℤ) ≤ |j| then a j else 0,
    hshift fun j ↦ ENNReal.ofReal (|(j : ℝ)| ^ (2 * m)) * a j ^ 2]
  exact hbound a hN hk₀

/-- For `m > 1 / 2` there is `C ≥ 0`, depending only on `m`, such that for `N ≥ 1`, summed over
`k ∈ [-N, N]`, the squares of the sums of a nonnegative family over the indices `k + l * (2N)` of
absolute value at least `N` are at most `C N ^ (-2 m)` times twice its weighted sum of squares
`∑ |j| ^ (2 m) a j ^ 2`: every integer lies in at most two of these residue classes. -/
theorem exists_sum_Icc_sq_tsum_ite_abs_ge_add_mul_le {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℤ → ℝ≥0∞) {N : ℕ}, 0 < N →
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (∑' l : ℤ, if (N : ℤ) ≤ |k + l * (2 * N)| then a (k + l * (2 * N)) else 0) ^ 2 ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * m))) *
          (2 * ∑' j : ℤ, ENNReal.ofReal (|(j : ℝ)| ^ (2 * m)) * a j ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_sq_tsum_ite_abs_ge_add_mul_le hm
  refine ⟨C, hC, fun a N hN ↦ ?_⟩
  have : NeZero (2 * N) := ⟨by omega⟩
  have htop : -(N : ℤ) + ↑(2 * N) = (N : ℤ) := by omega
  have hcount := sum_Icc_tsum_add_mul_le
    (fun j ↦ ENNReal.ofReal (|(j : ℝ)| ^ (2 * m)) * a j ^ 2) (-(N : ℤ)) (2 * N)
  rw [htop] at hcount
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hcount
  refine (Finset.sum_le_sum fun k _ ↦ hbound a hN k).trans ?_
  rw [← Finset.mul_sum]
  gcongr

end TauCeti
