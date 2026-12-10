/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Series of trigamma values

For the trigamma function `ψ′ = Complex.polygamma 1` this file proves the two series of DLMF 5.16:

* `∑_{k ≥ 1} (−1)ᵏ ψ′(k) = −π²/8` (DLMF 5.16.1). The series converges only conditionally, so it is
  stated as the limit of its partial sums;
* `∑_{k ≥ 1} ψ′(k + 1)/k = ζ(3)` (DLMF 5.16.2), an absolutely convergent series.

Both rest on Gauss' series `ψ′(x) = ∑ₙ 1/(x + n)²` at `x > 0` (`Real.hasSum_deriv_digamma`).

For the alternating series, `ψ′(k) − ψ′(k + 1) = 1/k²` gives the even partial sums
`−∑_{j<M} 1/(2j + 1)²`, whose limit is `−π²/8` by Mathlib's `hasSum_zeta_two`; the odd partial sums
differ from them by a value of `ψ′`, which tends to `0`.

For the second series, the double series `∑_{p,q ≥ 0} 1/((p + 1)(q + 1)(p + q + 2))` is summed in
two ways. As `1/((p + 1)(q + 1)(p + q + 2)) = g(p, q) + g(q, p)` with
`g(p, q) = 1/((p + 1)(p + q + 2)²)`, whose row sums are the terms `ψ′(p + 2)/(p + 1)` of the series,
it is twice the series. Summed over `q` first it is `∑_p H_{p+1}/(p + 1)²`, with the harmonic
numbers `H`, and after a triangular interchange `ζ(3)` plus the series. The rearrangements are
done in `ℝ≥0∞`, where they need no summability hypotheses.

## Main results

* `Complex.tendsto_sum_neg_one_pow_polygamma_one`: DLMF 5.16.1.
* `Complex.hasSum_polygamma_one_div`: DLMF 5.16.2.

## References

* *NIST Digital Library of Mathematical Functions*, §5.16, equations 5.16.1–5.16.2,
  <https://dlmf.nist.gov/5.16>.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Gamma/Integrals/FourierAndTrigamma.lean` (`sum_alternating_trigamma`, `sum_trigamma_div`),
  whose proofs for the real trigamma function these proofs follow.
-/

public section

open Filter Topology Finset
open scoped Real ENNReal

namespace Complex

/-- A positive real number is not a pole of `ψ`. -/
private theorem ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -m := fun m h => by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Gauss' series `ψ′(x) = ∑ₙ 1/(x + n)²` at `x > 0`. -/
private theorem hasSum_deriv_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / (x + n) ^ 2) (deriv Real.digamma x) :=
  Real.hasSum_deriv_digamma (ne_neg_natCast_of_pos hx)

/-- At `x > 0`, the trigamma function `ψ′(x)` is the real value `deriv Real.digamma x`. -/
private theorem polygamma_one_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    polygamma 1 x = ((deriv Real.digamma x : ℝ) : ℂ) := by
  rw [polygamma_ofReal 1 (ne_neg_natCast_of_pos hx), iteratedDeriv_one]

/-- The recurrence `ψ′(x) = 1/x² + ψ′(x + 1)` at `x > 0`. -/
private theorem deriv_digamma_eq_add {x : ℝ} (hx : 0 < x) :
    deriv Real.digamma x = 1 / x ^ 2 + deriv Real.digamma (x + 1) := by
  rw [← (hasSum_deriv_digamma_of_pos hx).tsum_eq,
    ← (hasSum_deriv_digamma_of_pos (by linarith : 0 < x + 1)).tsum_eq,
    (hasSum_deriv_digamma_of_pos hx).summable.tsum_eq_zero_add]
  push_cast
  congr 1
  · simp
  · exact tsum_congr fun n => by ring_nf

/-- `ψ′(x) ≥ 0` at `x > 0`. -/
private theorem deriv_digamma_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ deriv Real.digamma x :=
  (hasSum_deriv_digamma_of_pos hx).nonneg fun n => by positivity

/-- `ψ′(k + 1) → 0` as `k → ∞`. -/
private theorem tendsto_deriv_digamma_natCast_add_one :
    Tendsto (fun k : ℕ => deriv Real.digamma ((k : ℝ) + 1)) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2).congr fun k => ?_
  rw [← (hasSum_deriv_digamma_of_pos (by positivity : (0 : ℝ) < k + 1)).tsum_eq]
  exact tsum_congr fun n => by push_cast; ring_nf

/-- `∑ⱼ 1/(2j + 1)² = π²/8`, from `ζ(2) = π²/6`. -/
private theorem hasSum_one_div_odd_sq :
    HasSum (fun j : ℕ => (1 : ℝ) / (2 * j + 1) ^ 2) (π ^ 2 / 8) := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2 with hf
  have h : HasSum f (π ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun j : ℕ => f (2 * j)) (π ^ 2 / 24) := by
    have h4 := h.div_const 4
    rw [show π ^ 2 / 6 / 4 = π ^ 2 / 24 by ring] at h4
    refine h4.congr_fun fun j => ?_
    simp only [hf]
    push_cast
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      field_simp
      ring
  have hinj : Function.Injective fun j : ℕ => 2 * j + 1 := fun a b h => by
    simp only at h
    omega
  have ho : HasSum (fun j : ℕ => f (2 * j + 1)) (∑' j : ℕ, f (2 * j + 1)) :=
    (h.summable.comp_injective hinj).hasSum
  have ho' : ∑' j : ℕ, f (2 * j + 1) = π ^ 2 / 8 := by
    linarith [h.unique (HasSum.even_add_odd (f := f) he ho)]
  rw [ho'] at ho
  refine ho.congr_fun fun j => ?_
  simp only [hf]
  push_cast
  ring

/-! ### The alternating series -/

/-- The partial sums `∑_{k<N} (−1)^{k+1} ψ′(k + 1)` of the alternating series, in `ℝ`. -/
private theorem sum_range_neg_one_pow_deriv_digamma (N : ℕ) :
    ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * deriv Real.digamma ((k : ℝ) + 1) =
      -∑ j ∈ range (N / 2), 1 / (2 * (j : ℝ) + 1) ^ 2 -
        if Even N then 0 else deriv Real.digamma (((N - 1 : ℕ) : ℝ) + 1) := by
  -- The even partial sums, by pairing `ψ′(2j + 1) − ψ′(2j + 2) = 1/(2j + 1)²`.
  have e1 (M : ℕ) : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have e2 (M : ℕ) : (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 := by rw [pow_succ, e1]; norm_num
  have heven (M : ℕ) : ∑ k ∈ range (2 * M), (-1 : ℝ) ^ (k + 1) * deriv Real.digamma ((k : ℝ) + 1) =
      -∑ j ∈ range M, 1 / (2 * (j : ℝ) + 1) ^ 2 := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, e1, e2]
      have hd := deriv_digamma_eq_add (x := 2 * (M : ℝ) + 1) (by positivity)
      push_cast
      linear_combination -hd
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' N
  · simp only [heven, show 2 * M / 2 = M by omega, even_two_mul, ↓reduceIte, sub_zero]
  · rw [sum_range_succ, heven, show (2 * M + 1) / 2 = M by omega, e1,
      show 2 * M + 1 - 1 = 2 * M by omega]
    simp only [Nat.not_even_bit1, ↓reduceIte]
    ring

/-- The partial sums of the alternating series converge to `−π²/8`, in `ℝ`. -/
private theorem tendsto_sum_range_neg_one_pow_deriv_digamma :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * deriv Real.digamma ((k : ℝ) + 1))
      atTop (𝓝 (-π ^ 2 / 8)) := by
  simp_rw [sum_range_neg_one_pow_deriv_digamma]
  have hA : Tendsto (fun N : ℕ => ∑ j ∈ range (N / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) atTop
      (𝓝 (π ^ 2 / 8)) :=
    hasSum_one_div_odd_sq.tendsto_sum_nat.comp (Nat.tendsto_div_const_atTop two_ne_zero)
  have hT : Tendsto (fun N : ℕ => deriv Real.digamma (((N - 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_deriv_digamma_natCast_add_one.comp (tendsto_sub_atTop_nat 1)
  have hE : Tendsto (fun N : ℕ => if Even N then 0 else
      deriv Real.digamma (((N - 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_) hT
    · split_ifs
      exacts [le_rfl, deriv_digamma_nonneg (by positivity)]
    · split_ifs
      exacts [deriv_digamma_nonneg (by positivity), le_rfl]
  simpa [neg_div] using hA.neg.sub hE

/-- The partial sums of DLMF 5.16.1 are real. -/
private theorem sum_Icc_neg_one_pow_polygamma_one (N : ℕ) :
    ∑ k ∈ Icc 1 N, (-1) ^ k * polygamma 1 k =
      ((∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * deriv Real.digamma ((k : ℝ) + 1) : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hp := polygamma_one_ofReal_of_pos (x := (N : ℝ) + 1) (by positivity)
    push_cast at hp
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, Nat.cast_succ, hp]
    push_cast
    ring

/-- **DLMF 5.16.1**: `∑_{k ≥ 1} (−1)ᵏ ψ′(k) = −π²/8`. The series converges only conditionally, so
the statement is the limit of its partial sums; Lean's unordered sum `∑'` of it would be `0`. -/
theorem tendsto_sum_neg_one_pow_polygamma_one :
    Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, (-1) ^ k * Complex.polygamma 1 k) atTop
      (𝓝 (-π ^ 2 / 8)) := by
  simp_rw [sum_Icc_neg_one_pow_polygamma_one]
  convert tendsto_sum_range_neg_one_pow_deriv_digamma.ofReal using 2
  push_cast
  ring

/-! ### The series `∑ ψ′(k + 1)/k` -/

/-- `ψ′(k + 2) ≤ 1/(k + 1)`, by comparison with a telescoping series. -/
private theorem deriv_digamma_natCast_add_two_le (k : ℕ) :
    deriv Real.digamma ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
  rw [← (hasSum_deriv_digamma_of_pos (by positivity : (0 : ℝ) < k + 2)).tsum_eq]
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  have htel := sum_range_sub' (fun n : ℕ => 1 / ((k : ℝ) + 1 + n)) N
  have hle (n : ℕ) : 1 / ((k : ℝ) + 2 + n) ^ 2 ≤
      1 / ((k : ℝ) + 1 + n) - 1 / ((k : ℝ) + 1 + ((n + 1 : ℕ) : ℝ)) := by
    rw [show 1 / ((k : ℝ) + 1 + n) - 1 / ((k : ℝ) + 1 + ((n + 1 : ℕ) : ℝ)) =
        1 / (((k : ℝ) + 1 + n) * ((k : ℝ) + 2 + n)) by push_cast; field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine (sum_le_sum fun n _ => hle n).trans ?_
  rw [htel, Nat.cast_zero, add_zero]
  have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1 + N) := by positivity
  linarith

/-- `∑_q (1/(q + 1) − 1/(m + q + 1)) = ∑_{j<m} 1/(j + 1)`, a telescoping series with nonnegative
terms. -/
private theorem hasSum_one_div_sub_one_div (m : ℕ) :
    HasSum (fun q : ℕ => 1 / ((q : ℝ) + 1) - 1 / ((m : ℝ) + q + 1))
      (∑ j ∈ range m, 1 / ((j : ℝ) + 1)) := by
  set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hf
  have hterm (q : ℕ) : 1 / ((q : ℝ) + 1) - 1 / ((m : ℝ) + q + 1) = f q - f (m + q) := by
    simp only [hf]
    push_cast
    ring
  simp_rw [hterm]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun q => ?_) _).mpr ?_
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [m.cast_nonneg (α := ℝ)])
  have hpart (N : ℕ) : ∑ q ∈ range N, (f q - f (m + q)) =
      ∑ j ∈ range m, f j - ∑ j ∈ range m, f (N + j) := by
    have h := (sum_range_add f N m).symm.trans ((congrArg (fun n => ∑ x ∈ range n, f x)
      (add_comm N m)).trans (sum_range_add f m N))
    rw [sum_sub_distrib]
    linarith
  simp_rw [hpart]
  have hT : Tendsto (fun N => ∑ j ∈ range m, f (N + j)) atTop (𝓝 0) := by
    simpa [hf] using tendsto_finsetSum (range m) fun j _ =>
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat j)
  simpa using tendsto_const_nhds.sub hT

/-- The terms `ψ′(k + 2)/(k + 1)` of DLMF 5.16.2 form a summable series, as
`0 ≤ ψ′(k + 2)/(k + 1) ≤ 1/(k + 1)²`. -/
private theorem summable_one_div_mul_deriv_digamma :
    Summable fun k : ℕ => 1 / ((k : ℝ) + 1) * deriv Real.digamma ((k : ℝ) + 2) := by
  have hs : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
    (deriv_digamma_nonneg (by positivity))) (fun k => ?_) hs
  calc 1 / ((k : ℝ) + 1) * deriv Real.digamma ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) * (1 / (k + 1)) :=
        mul_le_mul_of_nonneg_left (deriv_digamma_natCast_add_two_le k) (by positivity)
    _ = 1 / ((k : ℝ) + 1) ^ 2 := by rw [one_div_mul_one_div, sq]

/-- The row sums of the double series: `∑_q 1/((p + 1)(p + q + 2)²) = ψ′(p + 2)/(p + 1)`. -/
private theorem tsum_ofReal_row (p : ℕ) :
    ∑' q : ℕ, ENNReal.ofReal (1 / (((p : ℝ) + 1) * ((p : ℝ) + q + 2) ^ 2)) =
      ENNReal.ofReal (1 / ((p : ℝ) + 1) * deriv Real.digamma ((p : ℝ) + 2)) := by
  have hS := hasSum_deriv_digamma_of_pos (by positivity : (0 : ℝ) < p + 2)
  rw [show (fun q : ℕ => ENNReal.ofReal (1 / (((p : ℝ) + 1) * ((p : ℝ) + q + 2) ^ 2))) =
      fun q : ℕ => ENNReal.ofReal (1 / ((p : ℝ) + 1)) *
        ENNReal.ofReal (1 / ((p : ℝ) + 2 + q) ^ 2) by
      funext q
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div]
      ring_nf,
    ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hS.summable,
    hS.tsum_eq, ← ENNReal.ofReal_mul (by positivity)]

/-- The column sums of the double series:
`∑_q 1/((p + 1)(q + 1)(p + q + 2)) = ∑_{j ≤ p} 1/((j + 1)(p + 1)²)`. -/
private theorem tsum_ofReal_col (p : ℕ) :
    ∑' q : ℕ, ENNReal.ofReal (1 / (((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + q + 2))) =
      ∑ j ∈ range (p + 1), ENNReal.ofReal (1 / (((j : ℝ) + 1) * ((p : ℝ) + 1) ^ 2)) := by
  have hS := hasSum_one_div_sub_one_div (p + 1)
  have hnn (q : ℕ) : 0 ≤ 1 / ((q : ℝ) + 1) - 1 / (((p + 1 : ℕ) : ℝ) + q + 1) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [p.cast_nonneg (α := ℝ)])
  rw [show (fun q : ℕ => ENNReal.ofReal (1 / (((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + q + 2)))) =
      fun q : ℕ => ENNReal.ofReal (1 / ((p : ℝ) + 1) ^ 2) *
        ENNReal.ofReal (1 / ((q : ℝ) + 1) - 1 / (((p + 1 : ℕ) : ℝ) + q + 1)) by
      funext q
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp
      ring,
    ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hnn hS.summable, hS.tsum_eq,
    ← ENNReal.ofReal_mul (by positivity), mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine sum_congr rfl fun j _ => ?_
  rw [one_div_mul_one_div, mul_comm]

/-- After the triangular interchange:
`∑_{p ≥ j} 1/((j + 1)(p + 1)²) = 1/(j + 1)³ + ψ′(j + 2)/(j + 1)`. -/
private theorem tsum_ite_ofReal (j : ℕ) :
    ∑' p : ℕ, (if j ≤ p then ENNReal.ofReal (1 / (((j : ℝ) + 1) * ((p : ℝ) + 1) ^ 2)) else 0) =
      ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 3) +
        ENNReal.ofReal (1 / ((j : ℝ) + 1) * deriv Real.digamma ((j : ℝ) + 2)) := by
  have hS := hasSum_deriv_digamma_of_pos (by positivity : (0 : ℝ) < j + 1)
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := j), sum_eq_zero fun i hi => by
      simp only [mem_range] at hi
      simp [show ¬j ≤ i by omega], zero_add]
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]
  rw [show (fun i : ℕ => ENNReal.ofReal (1 / (((j : ℝ) + 1) * (((i + j : ℕ) : ℝ) + 1) ^ 2))) =
      fun i : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1)) *
        ENNReal.ofReal (1 / ((j : ℝ) + 1 + i) ^ 2) by
      funext i
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div]
      push_cast
      ring_nf,
    ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hS.summable,
    hS.tsum_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (deriv_digamma_nonneg (by positivity))),
    deriv_digamma_eq_add (x := (j : ℝ) + 1) (by positivity), show (j : ℝ) + 1 + 1 = j + 2 by ring,
    mul_add, one_div_mul_one_div, ← pow_succ']

/-- The real form of DLMF 5.16.2: `∑_k ψ′(k + 2)/(k + 1) = ∑_j 1/(j + 1)³`. -/
private theorem tsum_one_div_mul_deriv_digamma :
    ∑' k : ℕ, 1 / ((k : ℝ) + 1) * deriv Real.digamma ((k : ℝ) + 2) =
      ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 3 := by
  set a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) * deriv Real.digamma ((k : ℝ) + 2)
  have ha0 (k : ℕ) : 0 ≤ a k := mul_nonneg (by positivity) (deriv_digamma_nonneg (by positivity))
  have hzS : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 3 := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  set L : ℝ≥0∞ := ∑' k, ENNReal.ofReal (a k) with hL
  -- The double series of `1/((p + 1)(q + 1)(p + q + 2)) = g(p, q) + g(q, p)` is `2 L` ...
  set g : ℕ → ℕ → ℝ := fun p q => 1 / (((p : ℝ) + 1) * ((p : ℝ) + q + 2) ^ 2) with hg
  have hfg (p q : ℕ) : ENNReal.ofReal (1 / (((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + q + 2))) =
      ENNReal.ofReal (g p q) + ENNReal.ofReal (g q p) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [hg]
    field_simp
    ring
  have hsym : ∑' p : ℕ, ∑' q : ℕ,
      ENNReal.ofReal (1 / (((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + q + 2))) = 2 * L := by
    simp_rw [hfg, tsum_add]
    rw [tsum_comm (f := fun p q => ENNReal.ofReal (g q p))]
    simp_rw [hg, tsum_ofReal_row]
    rw [hL, two_mul]
  -- ... and, summed over `q` first and then interchanged, `ζ(3) + L`.
  have htri : ∑' p : ℕ, ∑' q : ℕ,
      ENNReal.ofReal (1 / (((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + q + 2))) =
        ENNReal.ofReal (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 3) + L := by
    have h1 (p : ℕ) :
        ∑ j ∈ range (p + 1), ENNReal.ofReal (1 / (((j : ℝ) + 1) * ((p : ℝ) + 1) ^ 2)) =
          ∑' j : ℕ, if j ≤ p then ENNReal.ofReal (1 / (((j : ℝ) + 1) * ((p : ℝ) + 1) ^ 2))
            else 0 := by
      rw [tsum_eq_sum (s := range (p + 1)) fun j hj => ite_eq_right (by simpa using hj)]
      exact sum_congr rfl fun j hj => (ite_eq_left (by simpa [Nat.lt_succ_iff] using hj)).symm
    simp_rw [tsum_ofReal_col, h1]
    rw [tsum_comm]
    simp_rw [tsum_ite_ofReal]
    rw [tsum_add, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hzS]
  have hLfin : L = ENNReal.ofReal (∑' k, a k) :=
    (ENNReal.ofReal_tsum_of_nonneg ha0 summable_one_div_mul_deriv_digamma).symm
  have hEq : L = ENNReal.ofReal (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 3) := by
    have h := hsym.symm.trans htri
    rw [two_mul] at h
    exact (ENNReal.add_left_inj (hLfin ▸ ENNReal.ofReal_ne_top)).mp h
  rw [hLfin] at hEq
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha0) (tsum_nonneg fun j => by positivity)).mp hEq

/-- **DLMF 5.16.2**: `∑_{k ≥ 1} ψ′(k + 1)/k = ζ(3)`, written with the summation index shifted to
start at `0`. The series converges absolutely. -/
theorem hasSum_polygamma_one_div :
    HasSum (fun k : ℕ => Complex.polygamma 1 (k + 2) / (k + 1)) (riemannZeta 3) := by
  have hz : riemannZeta 3 = ((∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [cpow_natCast]
    push_cast
    ring
  rw [hz, ← tsum_one_div_mul_deriv_digamma]
  refine (hasSum_ofReal.mpr summable_one_div_mul_deriv_digamma.hasSum).congr_fun fun k => ?_
  have hp := polygamma_one_ofReal_of_pos (x := (k : ℝ) + 2) (by positivity)
  push_cast at hp ⊢
  rw [hp]
  ring

end Complex
