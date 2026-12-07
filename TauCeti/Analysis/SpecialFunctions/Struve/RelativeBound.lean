/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The relative bound for `𝐇_ν` and the Struve functions on other sheets

Write `𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x`, so that
`𝐇_ν(z) = (z/2)^{ν+1} 𝐅₁₂(3/2, ν + 3/2; −(z/2)²)`. Normalizing the entire factor by its value
`(Γ(3/2) Γ(ν + 3/2))⁻¹` at `0`, its power series is `∑ₖ xᵏ / ((3/2)ₖ (ν + 3/2)ₖ)`. If every factor
`ν + 3/2 + n` has modulus at least `d > 0`, the terms after the first are dominated by the terms
of `(2/3)(exp(|x|/d) − 1)`, strictly at the second one. This gives DLMF 11.4.14 with the bound
11.4.15 in the corrected form

`𝐇_ν(z) = 2 (z/2)^{ν+1} (√π Γ(ν + 3/2))⁻¹ (1 + ϑ)`, `|ϑ| < (2/3)(exp(|z|²/(4d)) − 1)`,

for `z ≠ 0`. The printed DLMF bound `(2/3) exp(¼|z|²/|ν₀ + 3/2| − 1)` subtracts the `1` inside the
exponential; it fails, for instance, at `ν = 1000`, `d = ν + 3/2`, `z = iy` with
`y²/4 = ν + 3/2`, where the printed bound is `2/3` and `ϑ = 1.0294…` (the corrected bound is
`(2/3)(e − 1) = 1.1455…`).

For the principal-branch forms of DLMF 11.4.16–11.4.17, the entire factor is even in `z`, so
`𝐇_ν(z e^{mπi}) = e^{(ν+1)mπi} 𝐇_ν(z)` and `𝐋_ν(z e^{mπi}) = e^{(ν+1)mπi} 𝐋_ν(z)` for `m ∈ ℤ`,
whenever the principal phase of `z e^{mπi}` is `ph z + mπ`. This condition restricts `m` to
`{−1, 0, 1}`.

## Main results

* `Complex.norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt`: the relative bound for the
  normalized entire factor `Γ(3/2) Γ(ν + 3/2) 𝐅₁₂(3/2, ν + 3/2; x)`.
* `Complex.tendsto_Gamma_mul_Gamma_mul_regularizedHGFun`: the normalized entire factor
  tends to `1` as the order tends to infinity in a closed sector avoiding the negative real axis.
* `Complex.struveH_relative_bound`: DLMF 11.4.14 with the corrected bound 11.4.15.
* `Complex.struveH_mul_exp_intCast_mul_pi_mul_I`,
  `Complex.struveL_mul_exp_intCast_mul_pi_mul_I`: principal-branch forms of DLMF 11.4.16–11.4.17.

## References

* *NIST Digital Library of Mathematical Functions*, §11.4(ii) and §11.4(iii),
  <https://dlmf.nist.gov/11.4>.
* W. Magnus, F. Oberhettinger, R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, Springer, 1966, §3.10.3, p. 115.

The relative bound is adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/Struve/RelativeBounds.lean` (`struveH_relative_bound` and its auxiliary lemmas), and
the sheet relations from `DLMF/Struve/SeriesAndEquations.lean` (`struveHOnLog_shift`,
`struveLOnLog_shift`), where they are stated in a logarithmic coordinate.
-/

public section

open scoped Real Nat

namespace Complex

/-- The normalized Struve series: for `ν + 3/2 ∉ {0, −1, …}`,
`Γ(3/2) Γ(ν + 3/2) 𝐅₁₂(3/2, ν + 3/2; x) = ∑ₖ xᵏ / ((3/2)ₖ (ν + 3/2)ₖ)`. -/
private theorem hasSum_Gamma_mul_Gamma_mul_regularizedHGFun {ν : ℂ}
    (hν : ∀ m : ℕ, ν + 3 / 2 ≠ -m) (x : ℂ) :
    HasSum (fun k => x ^ k / ((ascPochhammer ℂ k).eval (3 / 2) *
        (ascPochhammer ℂ k).eval (ν + 3 / 2)))
      (Gamma (3 / 2) * Gamma (ν + 3 / 2) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x) := by
  have h32 : ∀ m : ℕ, (3 / 2 : ℂ) ≠ -m := ne_neg_natCast_of_re_pos (by norm_num)
  have h : HasSum (fun k : ℕ => (Gamma (3 / 2 + k))⁻¹ * (Gamma (ν + 3 / 2 + k))⁻¹ * x ^ k)
      (regularizedHGFun {1} {3 / 2, ν + 3 / 2} x) := by
    simpa using hasSum_regularizedHGFun (a := {1}) (b := {3 / 2, ν + 3 / 2}) (by simp) x
  refine (h.mul_left _).congr_fun fun k => ?_
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul h32,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul hν]
  generalize ν + 3 / 2 = b at hν ⊢
  field_simp [Gamma_ne_zero h32, Gamma_ne_zero hν]

/-- Each term of the normalized Struve series after the first is at most the corresponding term
`(2/3) (|x|/d)ⁿ⁺¹ / (n + 1)!` of the exponential majorant, if `0 < d ≤ |ν + 3/2 + k|` for all
`k`. -/
private theorem norm_struve_term_le {ν x : ℂ} {d : ℝ} (hd : 0 < d)
    (hdν : ∀ n : ℕ, d ≤ ‖ν + 3 / 2 + n‖) (n : ℕ) :
    ‖x ^ (n + 1) / ((ascPochhammer ℂ (n + 1)).eval (3 / 2) *
        (ascPochhammer ℂ (n + 1)).eval (ν + 3 / 2))‖ ≤
      2 / 3 * ((‖x‖ / d) ^ (n + 1) / ((n + 1)! : ℝ)) := by
  rw [norm_div, norm_pow, norm_mul]
  calc _ ≤ ‖x‖ ^ (n + 1) / (3 / 2 * ((n + 1)! : ℝ) * d ^ (n + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul
          (by simpa using
            (TauCeti.mul_factorial_le_norm_ascPochhammer_eval (R := ℂ) (a := 3 / 2)
              (by norm_num) n))
          (TauCeti.pow_le_norm_ascPochhammer_eval hd.le fun k _ => hdν k) (by positivity)
          (norm_nonneg _))
    _ = _ := by
      rw [div_pow]
      field_simp

/-- The second term of the normalized Struve series is strictly below the corresponding term of
the exponential majorant, for `x ≠ 0` and `0 < d ≤ |ν + 3/2 + k|` for all `k`. -/
private theorem norm_struve_term_two_lt {ν x : ℂ} (hx : x ≠ 0) {d : ℝ} (hd : 0 < d)
    (hdν : ∀ n : ℕ, d ≤ ‖ν + 3 / 2 + n‖) :
    ‖x ^ 2 / ((ascPochhammer ℂ 2).eval (3 / 2) * (ascPochhammer ℂ 2).eval (ν + 3 / 2))‖ <
      2 / 3 * ((‖x‖ / d) ^ 2 / ((2 : ℕ)! : ℝ)) := by
  have hP : (ascPochhammer ℂ 2).eval (3 / 2 : ℂ) = 15 / 4 := by norm_num [ascPochhammer_succ_eval]
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_div, norm_pow, norm_mul, hP]
  calc _ ≤ ‖x‖ ^ 2 / (15 / 4 * d ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          rw [show ‖(15 / 4 : ℂ)‖ = 15 / 4 by norm_num]
          exact mul_le_mul_of_nonneg_left
            (TauCeti.pow_le_norm_ascPochhammer_eval hd.le fun k _ => hdν k) (by norm_num))
    _ < _ := by
      rw [div_pow]
      field_simp
      norm_num [Nat.factorial]

/-- A positive uniform lower bound on the factors excludes the nonpositive integer poles. -/
private theorem ne_neg_natCast_of_le_norm {ν : ℂ} {d : ℝ} (hd : 0 < d)
    (hdν : ∀ n : ℕ, d ≤ ‖ν + 3 / 2 + n‖) : ∀ m : ℕ, ν + 3 / 2 ≠ -m := by
  intro m h
  have h' := hdν m
  rw [h, neg_add_cancel, norm_zero] at h'
  linarith

/-- **The relative bound for the Struve series.** If `d > 0` and `d ≤ |ν + 3/2 + n|` for every
`n ∈ ℕ`, then for `x ≠ 0` the normalized entire factor of the Struve functions satisfies
`|Γ(3/2) Γ(ν + 3/2) 𝐅₁₂(3/2, ν + 3/2; x) − 1| < (2/3)(exp(|x|/d) − 1)`. -/
theorem norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt {ν x : ℂ} (hx : x ≠ 0) {d : ℝ}
    (hd : 0 < d) (hdν : ∀ n : ℕ, d ≤ ‖ν + 3 / 2 + n‖) :
    ‖Gamma (3 / 2) * Gamma (ν + 3 / 2) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x - 1‖ <
      2 / 3 * (Real.exp (‖x‖ / d) - 1) := by
  have hν := ne_neg_natCast_of_le_norm hd hdν
  set T : ℕ → ℂ := fun k => x ^ k / ((ascPochhammer ℂ k).eval (3 / 2) *
    (ascPochhammer ℂ k).eval (ν + 3 / 2))
  have ht : HasSum (fun n => T (n + 1))
      (Gamma (3 / 2) * Gamma (ν + 3 / 2) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x - 1) := by
    simpa [T] using (hasSum_nat_add_iff' 1).mpr (hasSum_Gamma_mul_Gamma_mul_regularizedHGFun hν x)
  -- the exponential majorant `(2/3) ∑ₙ (|x|/d)ⁿ⁺¹ / (n + 1)!`
  have hm : HasSum (fun n : ℕ => 2 / 3 * ((‖x‖ / d) ^ (n + 1) / ((n + 1)! : ℝ)))
      (2 / 3 * (Real.exp (‖x‖ / d) - 1)) := by
    have hE : HasSum (fun n : ℕ => (‖x‖ / d) ^ n / (n ! : ℝ)) (Real.exp (‖x‖ / d)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    simpa using ((hasSum_nat_add_iff' 1).mpr hE).mul_left (2 / 3 : ℝ)
  have hbound (n : ℕ) := norm_struve_term_le (x := x) hd hdν n
  have hs : Summable fun n => ‖T (n + 1)‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hbound hm.summable
  calc _ = ‖∑' n, T (n + 1)‖ := by rw [ht.tsum_eq]
    _ ≤ ∑' n, ‖T (n + 1)‖ := norm_tsum_le_tsum_norm hs
    _ < _ := (Summable.tsum_lt_tsum_of_nonneg (i := 1) (fun _ => norm_nonneg _) hbound
      (norm_struve_term_two_lt hx hd hdν) hm.summable).trans_eq hm.tsum_eq

open Filter Bornology Topology in
/-- In the sector `|arg ν| ≤ π − δ` with `δ > 0`, the normalized entire factor
`Γ(3/2) Γ(ν + 3/2) 𝐅₁₂(3/2, ν + 3/2; x)` tends to `1` for every fixed `x`. -/
theorem tendsto_Gamma_mul_Gamma_mul_regularizedHGFun (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ν => Gamma (3 / 2) * Gamma (ν + 3 / 2) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x)
      (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}) (𝓝 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- at `x = 0` the factor is `1` as soon as `Γ(ν + 3/2) ≠ 0`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_add_mem_slitPlane_cobounded_sector (3 / 2) hδ] with ν hν
    have hΓ := Gamma_ne_zero (TauCeti.ne_neg_natCast_of_mem_slitPlane hν)
    have hΓ₀ : Gamma (3 / 2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
    simp only [regularizedHGFun_zero, Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair,
      Nat.cast_zero, add_zero]
    generalize Gamma (ν + 3 / 2) = g at hΓ ⊢
    field_simp
  -- The sector is empty for `δ > π`; otherwise its half-angle has positive sine.
  by_cases hδπ : δ ≤ π
  · have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hδ) (by linarith [Real.pi_pos])
    have hnorm : Tendsto (fun ν : ℂ => ‖ν‖ * Real.sin (δ / 2))
        (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}) atTop :=
      (tendsto_norm_cobounded_atTop.mono_left inf_le_left).atTop_mul_const hsin
    have hb : Tendsto (fun ν : ℂ => 2 / 3 * (Real.exp (‖x‖ / (‖ν‖ * Real.sin (δ / 2))) - 1))
        (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}) (𝓝 0) := by
      have h := ((Real.continuous_exp.tendsto 0).comp
        ((tendsto_const_nhds (x := ‖x‖)).div_atTop hnorm)).sub_const 1 |>.const_mul (2 / 3)
      simpa [Function.comp_def] using h
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hb)
    rw [eventually_inf_principal]
    filter_upwards [eventually_ne_cobounded 0] with ν hν0 hν
    refine (norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt hx (by positivity) fun n => ?_).le
    have h := (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 3 / 2 + n)) hsin.le).trans
      (sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ.le hν (3 / 2 + n))
    push_cast at h
    simpa only [mul_comm, ← add_assoc] using h
  · simp [(setOf_abs_arg_le_pi_sub_eq_empty_iff).2 (lt_of_not_ge hδπ)]

/-- **DLMF 11.4.14 with the corrected bound 11.4.15.** If `z ≠ 0`, `d > 0` and
`d ≤ |ν + 3/2 + n|` for every `n ∈ ℕ`, then
`𝐇_ν(z) = 2 (z/2)^{ν+1} (√π Γ(ν + 3/2))⁻¹ (1 + ϑ)` with `|ϑ| < (2/3)(exp(|z|²/(4d)) − 1)`. -/
theorem struveH_relative_bound {ν z : ℂ} (hz : z ≠ 0) {d : ℝ} (hd : 0 < d)
    (hdν : ∀ n : ℕ, d ≤ ‖ν + 3 / 2 + n‖) :
    ∃ θ : ℂ, struveH ν z = 2 * (z / 2) ^ (ν + 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 3 / 2))⁻¹ *
      (1 + θ) ∧ ‖θ‖ < 2 / 3 * (Real.exp (‖z‖ ^ 2 / (4 * d)) - 1) := by
  have hν : Gamma (ν + 3 / 2) ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_le_norm hd hdν)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hx : -(z / 2) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ (div_ne_zero hz two_ne_zero))
  have hn : ‖-(z / 2) ^ 2‖ / d = ‖z‖ ^ 2 / (4 * d) := by
    rw [norm_neg, norm_pow, norm_div, RCLike.norm_two]
    ring
  refine ⟨_, ?_, hn ▸ norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt hx hd hdν⟩
  rw [struveH_def, Gamma_three_halves]
  generalize ν + 3 / 2 = b at hν ⊢
  field_simp
  ring

/-- `(z e^{mπi}/2)^s = e^{s mπi} (z/2)^s` when the principal phase of `z e^{mπi}` is `ph z + mπ`. -/
private theorem mul_exp_div_two_cpow {z : ℂ} {m : ℤ}
    (harg : arg (z * exp (m * π * I)) = arg z + m * π) (s : ℂ) :
    (z * exp (m * π * I) / 2) ^ s = exp (s * (m * π * I)) * (z / 2) ^ s := by
  have h2 (w : ℂ) : arg (w / 2) = arg w := by simp
  have he : (m : ℂ) * π * I = ((m * π : ℝ) : ℂ) * I := by push_cast; ring
  have hrot : z * exp (m * π * I) / 2 = z / 2 * exp (((m * π : ℝ) : ℂ) * I) := by
    rw [← he]
    ring
  rw [hrot, TauCeti.mul_exp_mul_I_cpow_of_arg_eq, ← he, mul_comm s]
  rw [← hrot, h2, harg, h2]

/-- `(z e^{mπi}/2)² = (z/2)²` for every integer `m`. -/
private theorem mul_exp_intCast_mul_pi_mul_I_div_two_sq (z : ℂ) (m : ℤ) :
    (z * exp (m * π * I) / 2) ^ 2 = (z / 2) ^ 2 := by
  have he : exp (m * π * I) ^ 2 = 1 := by
    rw [← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (m * π * I) = m * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
  rw [div_pow, mul_pow, he, mul_one, div_pow]

/-- **Principal-branch form of DLMF 11.4.16:** `𝐇_ν(z e^{mπi}) = e^{(ν+1)mπi} 𝐇_ν(z)` when the
principal phase of `z e^{mπi}` is `ph z + mπ`. This condition restricts `m` to `{−1, 0, 1}`. -/
theorem struveH_mul_exp_intCast_mul_pi_mul_I (ν z : ℂ) {m : ℤ}
    (harg : arg (z * exp (m * π * I)) = arg z + m * π) :
    struveH ν (z * exp (m * π * I)) = exp ((ν + 1) * (m * π * I)) * struveH ν z := by
  rw [struveH_def, struveH_def, mul_exp_intCast_mul_pi_mul_I_div_two_sq, mul_exp_div_two_cpow harg,
    mul_assoc]

/-- **Principal-branch form of DLMF 11.4.17:** `𝐋_ν(z e^{mπi}) = e^{(ν+1)mπi} 𝐋_ν(z)` when the
principal phase of `z e^{mπi}` is `ph z + mπ`. This condition restricts `m` to `{−1, 0, 1}`. -/
theorem struveL_mul_exp_intCast_mul_pi_mul_I (ν z : ℂ) {m : ℤ}
    (harg : arg (z * exp (m * π * I)) = arg z + m * π) :
    struveL ν (z * exp (m * π * I)) = exp ((ν + 1) * (m * π * I)) * struveL ν z := by
  rw [struveL_def, struveL_def, mul_exp_intCast_mul_pi_mul_I_div_two_sq, mul_exp_div_two_cpow harg,
    mul_assoc]

end Complex
