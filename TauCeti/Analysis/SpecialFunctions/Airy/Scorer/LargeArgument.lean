/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.LaplaceTransform.ExpPowKernel
import TauCeti.Analysis.LaplaceTransform.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay

/-!
# The Scorer functions for large argument

For every `n` and `N`, with the sum over `k < N`,

* `Hi⁽ⁿ⁾(-z) = (π z^{n+1})⁻¹ ∑ (3k + n)! / (k! (-3 z³)^k) + O(|z|^{-(3N+n+1)})` as `z → ∞` in
  `|arg z| ≤ 2π / 3 - δ`;
* `Gi⁽ⁿ⁾(z) = (-1)ⁿ (π z^{n+1})⁻¹ ∑ (3k + n)! / (k! (3 z³)^k) + O(|z|^{-(3N+n+1)})` as `z → ∞` in
  `|arg z| ≤ π / 3 - δ`,

for every `δ > 0`. The cases `n = 0` and `n = 1` are DLMF 9.12.25–9.12.28. Both expansions are
proved with an explicit bound for the remainder at every `z ≠ 0` of the sector, which is the size of
the first omitted term up to a power of the cosine of an angle.

The derivative `Hi⁽ⁿ⁾(-z)` is the Laplace integral `π⁻¹ ∫₀^∞ tⁿ exp (-t³/3 - z t) dt`. The ray of
integration may be turned by any angle `θ` with `|θ| < π / 6`
(`TauCeti.eqOn_rayLaplace`), and on the ray with `θ = -(arg z) / 4` the expansion is that of
`TauCeti.norm_integral_cexp_neg_mul_mul_pow_mul_cexp_sub_sum_le`. The expansion of `Gi` follows by
the connection formula DLMF 9.12.12.

## Main results

* `TauCeti.iterate_deriv_scorerHi_eq_integral_ray`: `Hi⁽ⁿ⁾` as an integral along a rotated ray.
* `TauCeti.norm_iterate_deriv_scorerHi_neg_sub_sum_le_of_ray`,
  `TauCeti.norm_iterate_deriv_scorerHi_neg_sub_sum_le`: explicit remainders for `Hi⁽ⁿ⁾(-z)`.
* `TauCeti.iterate_deriv_scorerGi_eq_scorerHi_rotations`: the derivatives of the connection formula
  DLMF 9.12.12.
* `TauCeti.norm_iterate_deriv_scorerGi_sub_sum_le`: explicit remainders for `Gi⁽ⁿ⁾(z)`.
* `TauCeti.isBigO_iterate_deriv_scorerHi_neg_sub_sum`,
  `TauCeti.isBigO_iterate_deriv_scorerGi_sub_sum`: the asymptotic expansions of all derivatives.
* `TauCeti.isBigO_scorerGi_sub_sum`, `TauCeti.isBigO_deriv_scorerGi_add_sum`,
  `TauCeti.isBigO_scorerHi_neg_sub_sum`, `TauCeti.isBigO_deriv_scorerHi_neg_sub_sum`:
  DLMF 9.12.25–9.12.28.

The use of rotated rays for `Hi` and of the connection formula for `Gi` follows B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Scorer/Expansions.lean`
(`scorerHi_asymptotic`, `scorerHiDeriv_asymptotic`, `scorerGi_asymptotic`,
`scorerGiDeriv_asymptotic`), which applies Watson's lemma on two rays instead of bounding the
remainder directly.

## References

* NIST Digital Library of Mathematical Functions, §9.12(viii), <https://dlmf.nist.gov/9.12.viii>.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace TauCeti

/-! ### Rotation of the ray of integration -/

/-- `t ^ n exp (-t ^ 3 / 3 + z t)` is bounded as `t → ∞` in a closed subsector of
`|arg t| < π / 6`. -/
private theorem isBigO_pow_mul_cexp_neg_cube_div_three_add_mul (n : ℕ) (z : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    (fun t : ℂ ↦ t ^ n * cexp (-t ^ 3 / 3 + z * t))
      =O[cobounded ℂ ⊓ 𝓟 {t | -(π / 6) + δ ≤ arg t ∧ arg t ≤ π / 6 - δ}] fun _ ↦ (1 : ℝ) := by
  rcases lt_or_ge (π / 6) δ with h | h
  · have : {t : ℂ | -(π / 6) + δ ≤ arg t ∧ arg t ≤ π / 6 - δ} = ∅ :=
      eq_empty_of_forall_notMem fun t ht ↦ by linarith [ht.1, ht.2]
    rw [this, principal_empty, inf_bot_eq]
    exact IsBigO.of_bound 1 eventually_bot
  have hb : 0 < Real.sin (3 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- The bound `r ^ n exp (‖z‖ r - sin (3 δ) / 3 r ^ 3)` tends to `0`.
  have hlim : (fun t : ℂ ↦ ((‖t‖ : ℝ) : ℂ) ^ ((n : ℝ) : ℂ) *
      cexp ((‖z‖ : ℂ) * (‖t‖ : ℝ) - ((Real.sin (3 * δ) / 3 * ‖t‖ ^ (3 : ℝ) : ℝ) : ℂ)))
        =O[cobounded ℂ] fun _ ↦ (1 : ℝ) :=
    ((tendsto_cpow_mul_cexp_mul_sub_mul_rpow_atTop (p := 3) (q := n) (by norm_num)
      (by positivity) (‖z‖ : ℂ)).comp tendsto_norm_cobounded_atTop).isBigO_one ℝ
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hlim.mono inf_le_left)
  rw [eventually_inf_principal]
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with t ht0 ht
  have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hcos : Real.sin (3 * δ) ≤ Real.cos (3 * arg t) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (3 * arg t)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [ht.1, ht.2]
  have hcube : (t ^ 3).re = ‖t‖ ^ 3 * Real.cos (3 * arg t) := by
    nth_rw 1 [← norm_mul_exp_arg_mul_I t]
    rw [mul_pow, ← ofReal_pow, re_ofReal_mul, ← exp_natCast_mul, ← exp_ofReal_mul_I_re]
    push_cast
    ring_nf
  have hre : (-t ^ 3 / 3 + z * t).re ≤ ‖z‖ * ‖t‖ - Real.sin (3 * δ) / 3 * ‖t‖ ^ 3 := by
    have h₁ : (z * t).re ≤ ‖z‖ * ‖t‖ := (re_le_norm _).trans_eq (norm_mul _ _)
    have h₂ := mul_le_mul_of_nonneg_left hcos (pow_nonneg ht'.le 3)
    rw [← hcube] at h₂
    rw [add_re, div_ofNat_re, neg_re]
    linarith
  rw [norm_cpow_mul_cexp_mul_sub_mul_rpow ht', norm_mul, norm_pow, norm_exp,
    ofReal_re, one_mul, Real.rpow_natCast, Real.rpow_ofNat]
  gcongr

/-- **`Hi` and its derivatives as integrals along a rotated ray.** For `|θ| < π / 6`,
`Hi⁽ⁿ⁾(z) = π⁻¹ ∫ tⁿ exp (-t³/3 + z t) dt` over the ray from `0` to `∞ e^{iθ}`. -/
theorem iterate_deriv_scorerHi_eq_integral_ray {θ : ℝ} (hθ : |θ| < π / 6) (n : ℕ) (z : ℂ) :
    deriv^[n] scorerHi z = (π : ℂ)⁻¹ * (cexp (θ * I) * ∫ r in Ioi (0 : ℝ),
      (r * cexp (θ * I)) ^ n * cexp (-(r * cexp (θ * I)) ^ 3 / 3 + z * (r * cexp (θ * I)))) := by
  have hπ := Real.pi_pos
  rw [abs_lt] at hθ
  -- Both sides are values at `1` of Laplace integrals of `q` along rays.
  set q : ℂ → ℂ := fun t ↦ t ^ n * cexp (-t ^ 3 / 3 + (z + 1) * t) with hq
  have hqd : Differentiable ℂ q := by fun_prop
  have h0 : ∀ δ > 0, q =O[𝓝[{t | t ≠ 0 ∧ -(π / 6) + δ ≤ arg t ∧ arg t ≤ π / 6 - δ}] 0]
      fun t ↦ ‖t‖ ^ ((1 : ℝ) - 1) := fun δ _ ↦ by
    simpa using (hqd.continuous.continuousAt (x := 0)).norm.isBoundedUnder_le.isBigO_one ℝ |>.mono
      nhdsWithin_le_nhds
  have hgrowth : ∀ δ > 0, q =O[cobounded ℂ ⊓ 𝓟 {t | -(π / 6) + δ ≤ arg t ∧ arg t ≤ π / 6 - δ}]
      fun t ↦ Real.exp (0 * ‖t‖) := fun δ hδ ↦ by
    simpa [hq] using isBigO_pow_mul_cexp_neg_cube_div_three_add_mul n (z + 1) hδ
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := eqOn_rayLaplace (by linarith) (by linarith) hqd.differentiableOn one_pos h0 hgrowth
    (θ := 0) (θ' := θ) ⟨by linarith, by linarith⟩ hθ (x := 0)
    ⟨by simp [hπ], mem_rayLaplaceDomain.2 ⟨by simpa [abs_lt] using ⟨by linarith, by linarith⟩, by
      simpa [exp_ofReal_mul_I_re] using hcos⟩⟩
  rw [rayLaplace_zero_angle, rayLaplace_def] at h
  rw [Nat.iterate_deriv_scorerHi]
  congr 1
  simp only [exp_zero, one_mul, zero_add, smul_eq_mul, hq] at h
  -- The factor `exp (-t)` of the Laplace integral cancels the `1` in `z + 1`.
  have hexp (t : ℂ) : cexp (-t) * (t ^ n * cexp (-t ^ 3 / 3 + (z + 1) * t)) =
      t ^ n * cexp (-t ^ 3 / 3 + z * t) := by
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  simpa only [mul_comm (cexp (θ * I)) (Complex.ofReal _), hexp] using h

/-! ### Expansions with an explicit remainder -/

/-- **The expansion of `Hi` and its derivatives with an explicit remainder, along a ray.** If
`|θ| < π / 6` and `0 < Re (z e^{iθ})`, then `Hi⁽ⁿ⁾(-z)` differs from
`(π z^{n+1})⁻¹ ∑_{k < N} (3k + n)! / (k! (-3 z³)^k)` by at most
`(3N + n)! / (π N! 3^N (Re (z e^{iθ}))^{3N+n+1})`. -/
theorem norm_iterate_deriv_scorerHi_neg_sub_sum_le_of_ray {θ : ℝ} (hθ : |θ| < π / 6) {z : ℂ}
    (hz : 0 < (z * cexp (θ * I)).re) (n N : ℕ) :
    ‖deriv^[n] scorerHi (-z) - (π * z ^ (n + 1))⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + n)! : ℂ) / ((k ! : ℂ) * (-(3 * z ^ 3)) ^ k)‖ ≤
      (3 * N + n)! / (π * N ! * 3 ^ N * (z * cexp (θ * I)).re ^ (3 * N + n + 1)) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hcube : 0 ≤ (cexp (θ * I) ^ 3 / 3).re := by
    rw [abs_lt] at hθ
    have : cexp (θ * I) ^ 3 = cexp ((3 * θ : ℝ) * I) := by
      rw [← exp_natCast_mul]
      push_cast
      ring_nf
    rw [div_ofNat_re, this, exp_ofReal_mul_I_re]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) (by norm_num)
  have hnorm : ‖cexp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  have hc0 : cexp (θ * I) ≠ 0 := exp_ne_zero _
  rw [iterate_deriv_scorerHi_eq_integral_ray hθ]
  generalize cexp (θ * I) = c at *
  have h := norm_integral_cexp_neg_mul_mul_pow_mul_cexp_sub_sum_le hcube hz n 3 N
  -- Up to the factor `π⁻¹ c ^ (n + 1)` this is the general expansion at `a = c ^ 3 / 3`, `s = z c`.
  have hint : c * ∫ r in Ioi (0 : ℝ), (r * c) ^ n * cexp (-(r * c) ^ 3 / 3 + -z * (r * c)) =
      c ^ (n + 1) * ∫ t in Ioi (0 : ℝ),
        cexp (-(z * c * t)) * ((t : ℂ) ^ n * cexp (-(c ^ 3 / 3 * (t : ℂ) ^ 3))) := by
    rw [pow_succ', mul_assoc, ← integral_const_mul (c ^ n)]
    congr 2 with t
    rw [mul_left_comm (cexp _), ← exp_add, mul_pow, mul_comm ((t : ℂ) ^ n), mul_assoc]
    congr 3
    ring
  have hsum : (z ^ (n + 1))⁻¹ *
      ∑ k ∈ Finset.range N, ((3 * k + n)! : ℂ) / ((k ! : ℂ) * (-(3 * z ^ 3)) ^ k) =
      c ^ (n + 1) * ∑ k ∈ Finset.range N, (-(c ^ 3 / 3)) ^ k / (k ! : ℂ) *
        (((3 * k + n)! : ℂ) / (z * c) ^ (3 * k + n + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (-(c ^ 3 / 3)) ^ k * (-(3 * z ^ 3)) ^ k = (z * c) ^ (3 * k) := by
      rw [← mul_pow, pow_mul]
      ring
    have h3 : (-(3 * z ^ 3)) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (by simp [hz0]))
    have hzc : (z * c) ^ (3 * k) ≠ 0 := pow_ne_zero _ (mul_ne_zero hz0 hc0)
    rw [add_assoc, pow_add (z * c), ← hk, mul_pow z c (n + 1)]
    rw [← hk] at hzc
    have := left_ne_zero_of_mul hzc
    field_simp
  rw [hint, mul_inv, mul_assoc, hsum, ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_inv,
    norm_pow, hnorm, one_pow, one_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [norm_div, norm_pow, hnorm, RCLike.norm_ofNat, one_pow, div_pow, one_pow]
  field_simp

/-- **The expansion of `Hi` and its derivatives in a sector, with an explicit remainder.** For
`z ≠ 0` with `|arg z| ≤ α < 2π / 3`, `Hi⁽ⁿ⁾(-z)` differs from
`(π z^{n+1})⁻¹ ∑_{k < N} (3k + n)! / (k! (-3 z³)^k)` by at most
`(3N + n)! / (π N! 3^N (|z| cos (3α/4))^{3N+n+1})`. -/
theorem norm_iterate_deriv_scorerHi_neg_sub_sum_le {α : ℝ} (hα : α < 2 * π / 3) {z : ℂ}
    (hz : z ≠ 0) (harg : |arg z| ≤ α) (n N : ℕ) :
    ‖deriv^[n] scorerHi (-z) - (π * z ^ (n + 1))⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + n)! : ℂ) / ((k ! : ℂ) * (-(3 * z ^ 3)) ^ k)‖ ≤
      (3 * N + n)! / (π * N ! * 3 ^ N * (‖z‖ * Real.cos (3 * α / 4)) ^ (3 * N + n + 1)) := by
  -- Turn the ray by a quarter of the argument.
  have hθ : |-(arg z / 4)| < π / 6 := by
    rw [abs_neg, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    linarith
  have hα0 : 0 ≤ α := (abs_nonneg _).trans harg
  have hcos : 0 < Real.cos (3 * α / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hre : ‖z‖ * Real.cos (3 * α / 4) ≤ (z * cexp ((-(arg z / 4) : ℝ) * I)).re := by
    rw [re_mul_exp_ofReal_mul_I_eq_norm_mul_cos, ← Real.cos_abs (arg z + _)]
    refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith) ?_) (norm_nonneg z)
    rw [show arg z + -(arg z / 4) = 3 / 4 * arg z by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hpos : 0 < ‖z‖ * Real.cos (3 * α / 4) := mul_pos (norm_pos_iff.2 hz) hcos
  refine (norm_iterate_deriv_scorerHi_neg_sub_sum_le_of_ray hθ (hpos.trans_le hre) n N).trans ?_
  gcongr

/-- The derivatives of the connection formula DLMF 9.12.12: with `μ = e^{πi/3}`,
`Gi⁽ⁿ⁾(z) = ½ (-1)ⁿ (μ^{n+1} Hi⁽ⁿ⁾(-z μ) + μ^{-(n+1)} Hi⁽ⁿ⁾(-z μ⁻¹))`. -/
theorem iterate_deriv_scorerGi_eq_scorerHi_rotations (n : ℕ) (z : ℂ) :
    deriv^[n] scorerGi z = (-1) ^ n / 2 *
      (cexp (π * I / 3) ^ (n + 1) * deriv^[n] scorerHi (-(z * cexp (π * I / 3))) +
        cexp (-(π * I / 3)) ^ (n + 1) * deriv^[n] scorerHi (-(z * cexp (-(π * I / 3))))) := by
  have h₁ : cexp (-(2 * π * I / 3)) = -cexp (π * I / 3) := by
    rw [show -(2 * π * I / 3) = π * I / 3 - π * I by ring, exp_sub, exp_pi_mul_I, div_neg, div_one]
  have h₂ : cexp (2 * π * I / 3) = -cexp (-(π * I / 3)) := by
    rw [show 2 * π * I / 3 = -(π * I / 3) + π * I by ring, exp_add, exp_pi_mul_I, mul_neg_one]
  have hfun : scorerGi = fun w ↦ 1 / 2 * cexp (π * I / 3) * scorerHi (-cexp (π * I / 3) * w) +
      1 / 2 * cexp (-(π * I / 3)) * scorerHi (-cexp (-(π * I / 3)) * w) := by
    funext w
    rw [scorerGi_eq_scorerHi_rotations, h₁, h₂, mul_comm w, mul_comm w]
  have hc (c : ℂ) : ContDiffAt ℂ n (fun w ↦ scorerHi (c * w)) z :=
    (differentiable_scorerHi.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [← iteratedDeriv_eq_iterate, hfun, iteratedDeriv_fun_add (contDiffAt_const.mul (hc _))
    (contDiffAt_const.mul (hc _)), iteratedDeriv_const_mul _ (hc _),
    iteratedDeriv_const_mul _ (hc _), iteratedDeriv_comp_const_mul differentiable_scorerHi.contDiff,
    iteratedDeriv_comp_const_mul differentiable_scorerHi.contDiff, iteratedDeriv_eq_iterate]
  beta_reduce
  rw [neg_mul, neg_mul, mul_comm _ z, mul_comm _ z, neg_pow, neg_pow (cexp (-(π * I / 3)))]
  ring

/-- One of the two terms of the connection formula: for `μ = e^{±πi/3}` and `|arg z| ≤ α < π / 3`,
the expansion of `Hi⁽ⁿ⁾` at `-z μ`, multiplied by `μ^{n+1}`, is the one of `(-1)ⁿ Gi⁽ⁿ⁾` at `z`. -/
private theorem norm_mul_iterate_deriv_scorerHi_neg_mul_sub_sum_le {α : ℝ} (hα : α < π / 3)
    {z : ℂ} (hz : z ≠ 0) (harg : |arg z| ≤ α) (n N : ℕ) {η : ℝ} (hη : |η| = π / 3) :
    ‖cexp (η * I) ^ (n + 1) * deriv^[n] scorerHi (-(z * cexp (η * I))) - (π * z ^ (n + 1))⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + n)! : ℂ) / ((k ! : ℂ) * (3 * z ^ 3) ^ k)‖ ≤
      (3 * N + n)! / (π * N ! * 3 ^ N *
        (‖z‖ * Real.cos (3 * α / 4 + π / 4)) ^ (3 * N + n + 1)) := by
  have hπ := Real.pi_pos
  have hsum := abs_add_le (arg z) η
  have harg' : arg (z * cexp (η * I)) = arg z + η :=
    (arg_mul_exp_mul_I_eq_add_iff hz).2 ⟨by linarith [neg_abs_le (arg z + η)],
      by linarith [le_abs_self (arg z + η)]⟩
  have hcube : cexp (η * I) ^ 3 = -1 := by
    rw [← exp_natCast_mul]
    rcases (abs_eq (by positivity)).1 hη with rfl | rfl
    · rw [← exp_pi_mul_I]
      push_cast
      ring_nf
    · rw [← exp_neg_pi_mul_I]
      push_cast
      ring_nf
  have hnorm : ‖cexp (η * I)‖ = 1 := norm_exp_ofReal_mul_I η
  have hμ : cexp (η * I) ≠ 0 := exp_ne_zero _
  have h := norm_iterate_deriv_scorerHi_neg_sub_sum_le (α := α + π / 3) (by linarith)
    (mul_ne_zero hz hμ) (by rw [harg']; linarith) n N
  rw [norm_mul, hnorm, mul_one, show 3 * (α + π / 3) / 4 = 3 * α / 4 + π / 4 by ring, mul_pow z _ 3,
    hcube, mul_neg_one, mul_neg, neg_neg] at h
  refine le_of_eq_of_le ?_ h
  rw [← one_mul ‖deriv^[n] scorerHi _ - _‖, ← one_pow (M := ℝ) (n + 1), ← hnorm, ← norm_pow,
    ← norm_mul]
  congr 1
  rw [mul_pow z _ (n + 1)]
  field_simp

/-- **The expansion of `Gi` and its derivatives in a sector, with an explicit remainder.** For
`z ≠ 0` with `|arg z| ≤ α < π / 3`, `Gi⁽ⁿ⁾(z)` differs from
`(-1)ⁿ (π z^{n+1})⁻¹ ∑_{k < N} (3k + n)! / (k! (3 z³)^k)` by at most
`(3N + n)! / (π N! 3^N (|z| cos (3α/4 + π/4))^{3N+n+1})`. -/
theorem norm_iterate_deriv_scorerGi_sub_sum_le {α : ℝ} (hα : α < π / 3) {z : ℂ}
    (hz : z ≠ 0) (harg : |arg z| ≤ α) (n N : ℕ) :
    ‖deriv^[n] scorerGi z - (-1) ^ n * ((π * z ^ (n + 1))⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + n)! : ℂ) / ((k ! : ℂ) * (3 * z ^ 3) ^ k))‖ ≤
      (3 * N + n)! / (π * N ! * 3 ^ N *
        (‖z‖ * Real.cos (3 * α / 4 + π / 4)) ^ (3 * N + n + 1)) := by
  have hη : |π / 3| = π / 3 := abs_of_pos (by positivity)
  have h₁ := norm_mul_iterate_deriv_scorerHi_neg_mul_sub_sum_le hα hz harg n N hη
  have h₂ := norm_mul_iterate_deriv_scorerHi_neg_mul_sub_sum_le hα hz harg n N
    (η := -(π / 3)) (by rw [abs_neg, hη])
  have e₁ : ((π / 3 : ℝ) : ℂ) * I = π * I / 3 := by push_cast; ring
  have e₂ : ((-(π / 3) : ℝ) : ℂ) * I = -(π * I / 3) := by push_cast; ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [iterate_deriv_scorerGi_eq_scorerHi_rotations]
  generalize (π * z ^ (n + 1) : ℂ)⁻¹ * _ = T at *
  -- The error for `Gi` is, up to sign, the mean of the two errors.
  calc _ = ‖(-1 : ℂ) ^ n / 2 *
        ((cexp (π * I / 3) ^ (n + 1) * deriv^[n] scorerHi (-(z * cexp (π * I / 3))) - T) +
          (cexp (-(π * I / 3)) ^ (n + 1) * deriv^[n] scorerHi (-(z * cexp (-(π * I / 3)))) -
            T))‖ := by
        congr 1
        ring
    _ ≤ _ := by
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_ofNat]
        linarith [norm_add_le_of_le h₁ h₂]

/-! ### Asymptotic expansions -/

/-- An explicit bound by a power of `(‖z‖ c)⁻¹` gives an order estimate. -/
private theorem isBigO_zpow_of_norm_le {f : ℂ → ℂ} {θ A B c : ℝ} (m : ℕ)
    (h : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ θ → ‖f z‖ ≤ A / (B * (‖z‖ * c) ^ m)) :
    f =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ θ}] fun z ↦ ‖z‖ ^ (-(m : ℤ)) := by
  refine IsBigO.of_bound (A / (B * c ^ m)) (eventually_inf_principal.2 ?_)
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz harg
  refine (h z hz harg).trans_eq ?_
  rw [norm_zpow, norm_norm, zpow_neg, zpow_natCast, mul_pow, mul_left_comm, div_mul_eq_div_div_swap,
    div_eq_mul_inv _ (‖z‖ ^ m)]

/-- **The asymptotic expansion of `Hi` and its derivatives**: for `δ > 0`, as `z → ∞` in
`|arg z| ≤ 2π / 3 - δ`,
`Hi⁽ⁿ⁾(-z) = (π z^{n+1})⁻¹ ∑_{k < N} (3k + n)! / (k! (-3 z³)^k) + O(|z|^{-(3N+n+1)})`. -/
theorem isBigO_iterate_deriv_scorerHi_neg_sub_sum {δ : ℝ} (hδ : 0 < δ) (n N : ℕ) :
    (fun z ↦ deriv^[n] scorerHi (-z) - (π * z ^ (n + 1))⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + n)! : ℂ) / ((k ! : ℂ) * (-(3 * z ^ 3)) ^ k))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
      fun z ↦ ‖z‖ ^ (-(3 * N + n + 1 : ℤ)) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    isBigO_zpow_of_norm_le (3 * N + n + 1) fun _ hz harg ↦
      norm_iterate_deriv_scorerHi_neg_sub_sum_le (by linarith) hz harg n N

/-- **The asymptotic expansion of `Gi` and its derivatives**: for `δ > 0`, as `z → ∞` in
`|arg z| ≤ π / 3 - δ`,
`Gi⁽ⁿ⁾(z) = (-1)ⁿ (π z^{n+1})⁻¹ ∑_{k < N} (3k + n)! / (k! (3 z³)^k) + O(|z|^{-(3N+n+1)})`. -/
theorem isBigO_iterate_deriv_scorerGi_sub_sum {δ : ℝ} (hδ : 0 < δ) (n N : ℕ) :
    (fun z ↦ deriv^[n] scorerGi z - (-1) ^ n * ((π * z ^ (n + 1))⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + n)! : ℂ) / ((k ! : ℂ) * (3 * z ^ 3) ^ k)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ}]
      fun z ↦ ‖z‖ ^ (-(3 * N + n + 1 : ℤ)) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    isBigO_zpow_of_norm_le (3 * N + n + 1) fun _ hz harg ↦
      norm_iterate_deriv_scorerGi_sub_sum_le (by linarith) hz harg n N

/-- **The expansion of `Hi`** (DLMF 9.12.27, written at `-z`): for `δ > 0`, as `z → ∞` in
`|arg z| ≤ 2π / 3 - δ`,
`Hi(-z) = (π z)⁻¹ ∑_{k < N} (3k)! / (k! (-3 z³)^k) + O(|z|^{-(3N+1)})`. -/
theorem isBigO_scorerHi_neg_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ scorerHi (-z) - (π * z)⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k)! : ℂ) / ((k ! : ℂ) * (-(3 * z ^ 3)) ^ k))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}] fun z ↦ ‖z‖ ^ (-(3 * N + 1 : ℤ)) := by
  simpa using isBigO_iterate_deriv_scorerHi_neg_sub_sum hδ 0 N

/-- **The expansion of `Hi′`** (DLMF 9.12.28, written at `-z`): for `δ > 0`, as `z → ∞` in
`|arg z| ≤ 2π / 3 - δ`,
`Hi′(-z) = (π z²)⁻¹ ∑_{k < N} (3k + 1)! / (k! (-3 z³)^k) + O(|z|^{-(3N+2)})`. -/
theorem isBigO_deriv_scorerHi_neg_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ deriv scorerHi (-z) - (π * z ^ 2)⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + 1)! : ℂ) / ((k ! : ℂ) * (-(3 * z ^ 3)) ^ k))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}] fun z ↦ ‖z‖ ^ (-(3 * N + 2 : ℤ)) := by
  simpa [add_assoc, one_add_one_eq_two] using isBigO_iterate_deriv_scorerHi_neg_sub_sum hδ 1 N

/-- **The expansion of `Gi`** (DLMF 9.12.25): for `δ > 0`, as `z → ∞` in `|arg z| ≤ π / 3 - δ`,
`Gi(z) = (π z)⁻¹ ∑_{k < N} (3k)! / (k! (3 z³)^k) + O(|z|^{-(3N+1)})`. -/
theorem isBigO_scorerGi_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ scorerGi z - (π * z)⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k)! : ℂ) / ((k ! : ℂ) * (3 * z ^ 3) ^ k))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ}] fun z ↦ ‖z‖ ^ (-(3 * N + 1 : ℤ)) := by
  simpa using isBigO_iterate_deriv_scorerGi_sub_sum hδ 0 N

/-- **The expansion of `Gi′`** (DLMF 9.12.26): for `δ > 0`, as `z → ∞` in `|arg z| ≤ π / 3 - δ`,
`Gi′(z) = -(π z²)⁻¹ ∑_{k < N} (3k + 1)! / (k! (3 z³)^k) + O(|z|^{-(3N+2)})`. -/
theorem isBigO_deriv_scorerGi_add_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ deriv scorerGi z + (π * z ^ 2)⁻¹ *
        ∑ k ∈ Finset.range N, ((3 * k + 1)! : ℂ) / ((k ! : ℂ) * (3 * z ^ 3) ^ k))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 3 - δ}] fun z ↦ ‖z‖ ^ (-(3 * N + 2 : ℤ)) := by
  simpa [add_assoc, one_add_one_eq_two] using isBigO_iterate_deriv_scorerGi_sub_sum hδ 1 N

end TauCeti
