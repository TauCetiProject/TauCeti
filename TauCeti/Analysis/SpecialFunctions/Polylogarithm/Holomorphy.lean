/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.DiscSeries
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.RadialIntegrand

/-!
# Holomorphy and the Euler derivative recursion of polylogarithms

Every integer-weight polylogarithm `Liₙ` is complex analytic on the principal cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane} = ℂ ∖ [1, ∞)` and satisfies Euler's differential recursion
`z * deriv (polylog n) z = polylog (n - 1) z` throughout that domain (including at `z = 0`, where
both sides vanish), together with the recursive radial-integral representation
`polylog n z = ∫ t in 0..1, polylog (n - 1) (t * z) / t`.

These results establish the principal holomorphic continuation of `polylog n` from the open unit
disc to the cut plane `ℂ ∖ [1, ∞)` and provide the differential and integral recurrences used to
study conjugation symmetry, closed-disc boundary values, monodromy, and single-valued
polylogarithms. In weight one the domain `{z | 1 - z ∈ Complex.slitPlane}` is sharp for continuity
(and hence analyticity): `continuousAt_polylog_one_iff` shows that `polylog 1` is continuous at
`z : ℂ` if and only if `1 - z ∈ Complex.slitPlane`.

## Main results

* `TauCeti.Polylog.hasDerivAt_polylog_one` and `TauCeti.Polylog.hasDerivAt_polylog_nat_add_two`:
  complex derivatives of weight one and weights `k + 2` on `{z | 1 - z ∈ Complex.slitPlane}`.
* `TauCeti.Polylog.differentiableAt_polylog`, `TauCeti.Polylog.differentiableOn_polylog`,
  `TauCeti.Polylog.analyticAt_polylog`, `TauCeti.Polylog.analyticOnNhd_polylog`, and
  `TauCeti.Polylog.analyticOnNhd_polylog_ball`:
  complex differentiability and analyticity of `polylog n` on `{z | 1 - z ∈ Complex.slitPlane}`
  and on the open unit disc `Metric.ball 0 1` for all `n : ℤ`.
* `TauCeti.Polylog.mul_deriv_polylog`, `TauCeti.Polylog.deriv_polylog`, and
  `TauCeti.Polylog.hasDerivAt_polylog` (along with their shifted forms
  `TauCeti.Polylog.mul_deriv_polylog_add_one`, `TauCeti.Polylog.deriv_polylog_add_one`, and
  `TauCeti.Polylog.hasDerivAt_polylog_add_one`): the Euler differential recursion on the principal
  domain (and its quotient form away from `0`).
* `TauCeti.Polylog.hasDerivAt_polylog_ofReal_re` and
  `TauCeti.Polylog.hasDerivAt_polylog_two_ofReal_re`: on the real line left of the cut and away
  from `0`, `x ↦ Re Liₙ(x)` has derivative `Re Liₙ₋₁(x) / x`, which is `-log (1 - x) / x` in weight
  two.
* `TauCeti.Polylog.mul_deriv_polylog_comp_const_mul_pow`: the Euler recursion composed with a
  monomial `w ↦ c * w ^ m`, which scales by `m`.
* `TauCeti.Polylog.hasDerivAt_polylog_exp_mul`: in the exponential variable,
  `t ↦ polylog n (exp (c * t) * z)` has derivative `c * polylog (n - 1) (exp (c * t) * z)`.
* `TauCeti.Polylog.tendsto_polylog_exp_mul_atTop`: for `c < 0`, `polylog n (exp (c * t) * z)` tends
  to `0` as `t → ∞`.
* `TauCeti.Polylog.exists_norm_polylog_ofReal_mul_le`: `‖polylog n (t * z)‖ ≤ C * t` for
  `t ∈ [0, 1]`, uniformly for `z` in a compact subset of the principal domain.
* `TauCeti.Polylog.exists_norm_polylog_exp_neg_mul_sub_sum_le`: Taylor's formula
  `polylog n (exp (-u) * w) = ∑ l < k, (-u) ^ l / l! * polylog (n - l) w + O(‖u‖ ^ k)`, uniformly
  for paths `t ↦ exp (-t * u) * w` in a compact subset of the principal domain.
* `TauCeti.Polylog.intervalIntegrable_polylog_div`, `TauCeti.Polylog.polylog_eq_integral`, and
  `TauCeti.Polylog.polylog_add_one_eq_integral`: the recursive radial integral on the principal
  domain for all `n : ℤ`.
* `TauCeti.Polylog.continuousAt_polylog_one_iff`: `polylog 1` is continuous at `z : ℂ` if and only
  if `1 - z ∈ Complex.slitPlane`.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §1.1, (2)–(3), p. 50.
* Alexander B. Goncharov, *Geometry of configurations, polylogarithms, and motivic cohomology*,
  Advances in Mathematics 114 (1995), §1.0, (1.1), p. 201.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology Nat

namespace TauCeti.Polylog

/-- On the principal domain `{z | 1 - z ∈ Complex.slitPlane}`, `polylog 1` has complex derivative
`(1 - z)⁻¹`. -/
theorem hasDerivAt_polylog_one {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt (polylog 1) (1 - z)⁻¹ z := by
  have h := ((Complex.hasDerivAt_log hz).comp z
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z))).neg
  convert h using 1
  · ext w
    simp [polylog_one]
  · ring

/-- On the principal domain `{z | 1 - z ∈ Complex.slitPlane}`, `polylog (k + 2)` has complex
derivative `(k !)⁻¹ * ∫ t in 0..1, (-Real.log t) ^ k / (1 - t * z)`. -/
theorem hasDerivAt_polylog_nat_add_two (k : ℕ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt (polylog (k + 2 : ℕ))
      ((Nat.factorial k : ℂ)⁻¹ *
        ∫ t : ℝ in 0..1, ((-Real.log t : ℝ) : ℂ) ^ k / (1 - (t : ℂ) * z)) z := by
  rw [funext (polylog_nat_add_two k)]
  exact (hasDerivAt_integral_radialIntegrand k hz).const_mul (Nat.factorial k : ℂ)⁻¹

/-- Every integer-weight polylogarithm is complex differentiable at each point of the principal
domain `{z | 1 - z ∈ Complex.slitPlane}`. -/
theorem differentiableAt_polylog (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (polylog n) z := by
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
  cases n with
  | ofNat m =>
    rcases m with _ | _ | k
    · simpa using (analyticAt_polylog_neg_nat 0 hz1).differentiableAt
    · exact (hasDerivAt_polylog_one hz).differentiableAt
    · simpa only [Int.ofNat_eq_natCast] using (hasDerivAt_polylog_nat_add_two k hz).differentiableAt
  | negSucc r =>
    have h := (analyticAt_polylog_neg_nat (r + 1) hz1).differentiableAt
    rwa [Nat.cast_add_one, ← Int.negSucc_eq] at h

/-- Every integer-weight polylogarithm is complex differentiable on the principal domain
`{z | 1 - z ∈ Complex.slitPlane}`. -/
theorem differentiableOn_polylog (n : ℤ) :
    DifferentiableOn ℂ (polylog n) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  fun _ hz ↦ (differentiableAt_polylog n hz).differentiableWithinAt

/-- Every integer-weight polylogarithm is complex analytic at each point of the principal domain
`{z | 1 - z ∈ Complex.slitPlane}`. -/
theorem analyticAt_polylog (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (polylog n) z :=
  (differentiableOn_polylog n).analyticAt (Complex.isOpen_setOf_one_sub_mem_slitPlane.mem_nhds hz)

/-- **Holomorphy of integer-weight polylogarithms.** For every integer weight `n : ℤ`, `polylog n`
is complex analytic on the principal domain `{z | 1 - z ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_polylog (n : ℤ) :
    AnalyticOnNhd ℂ (polylog n) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  fun _ hz ↦ analyticAt_polylog n hz

/-- **Holomorphy of integer-weight polylogarithms on the open unit disc.** For every integer
weight `n : ℤ`, `polylog n` is complex analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_polylog_ball (n : ℤ) :
    AnalyticOnNhd ℂ (polylog n) (ball 0 1) :=
  fun z hz ↦ analyticAt_polylog n
    (sub_eq_add_neg (1 : ℂ) z ▸ Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz))

/-- **Euler differential recursion for polylogarithms.** For every integer weight `n : ℤ` and every
`z` in the principal domain `{z | 1 - z ∈ Complex.slitPlane}`, including `z = 0`,
`z * deriv (polylog n) z = polylog (n - 1) z`. -/
theorem mul_deriv_polylog (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    z * deriv (polylog n) z = polylog (n - 1) z := by
  have hf : AnalyticOnNhd ℂ (fun w ↦ w * deriv (polylog n) w)
      {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
    fun _ hw ↦ analyticAt_id.mul (analyticAt_polylog n hw).deriv
  have hfg : (fun w : ℂ ↦ w * deriv (polylog n) w) =ᶠ[𝓝 (0 : ℂ)] polylog (n - 1) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    rw [mem_ball_zero_iff] at hw
    rw [(hasDerivAt_polylog_tsum_of_norm_lt_one n hw).deriv, polylog_eq_tsum (n - 1) hw,
      ← tsum_mul_left]
    congr 1 with k
    rw [← mul_div_assoc, ← pow_succ']
  exact hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_polylog (n - 1))
    Complex.isPreconnected_setOf_one_sub_mem_slitPlane (by simp) hfg hz

/-- Shifted form of Euler's differential recursion: for every integer weight `n : ℤ` and every
`z` in `{z | 1 - z ∈ Complex.slitPlane}`, `z * deriv (polylog (n + 1)) z = polylog n z`. -/
theorem mul_deriv_polylog_add_one (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    z * deriv (polylog (n + 1)) z = polylog n z := by
  simpa only [add_sub_cancel_right] using mul_deriv_polylog (n + 1) hz

/-- Away from `0` in the principal domain `{z | 1 - z ∈ Complex.slitPlane}`,
`deriv (polylog n) z = polylog (n - 1) z / z`. -/
theorem deriv_polylog (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    deriv (polylog n) z = polylog (n - 1) z / z :=
  (eq_div_iff hz0).mpr ((mul_comm _ _).trans (mul_deriv_polylog n hz))

/-- Away from `0` in the principal domain `{z | 1 - z ∈ Complex.slitPlane}`,
`deriv (polylog (n + 1)) z = polylog n z / z`. -/
theorem deriv_polylog_add_one (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    deriv (polylog (n + 1)) z = polylog n z / z := by
  simpa only [add_sub_cancel_right] using deriv_polylog (n + 1) hz hz0

/-- Away from `0` in the principal domain `{z | 1 - z ∈ Complex.slitPlane}`, `polylog n` has
complex derivative `polylog (n - 1) z / z`. -/
theorem hasDerivAt_polylog (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    HasDerivAt (polylog n) (polylog (n - 1) z / z) z :=
  deriv_polylog n hz hz0 ▸ (differentiableAt_polylog n hz).hasDerivAt

/-- Away from `0` in the principal domain `{z | 1 - z ∈ Complex.slitPlane}`, `polylog (n + 1)` has
complex derivative `polylog n z / z`. -/
theorem hasDerivAt_polylog_add_one (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    HasDerivAt (polylog (n + 1)) (polylog n z / z) z := by
  simpa only [add_sub_cancel_right] using hasDerivAt_polylog (n + 1) hz hz0

/-- On the real line left of the cut `[1, ∞)` and away from `0`, the real part of `polylog n` has
real derivative `Re (polylog (n - 1) x) / x`. -/
theorem hasDerivAt_polylog_ofReal_re (n : ℤ) {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (polylog n y).re) ((polylog (n - 1) x).re / x) x := by
  have hslit : 1 - (x : ℂ) ∈ Complex.slitPlane :=
    (Complex.one_sub_mem_slitPlane_iff _).2 ⟨Or.inr (by simpa using hx.le), by exact_mod_cast hx.ne⟩
  simpa using (hasDerivAt_polylog n hslit (by exact_mod_cast hx0)).real_of_complex

/-- **The derivative of the real dilogarithm.** On the real line left of the cut `[1, ∞)` and away
from `0`, `x ↦ Re Li₂(x)` has derivative `-log (1 - x) / x`. -/
theorem hasDerivAt_polylog_two_ofReal_re {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (polylog 2 y).re) (-Real.log (1 - x) / x) x := by
  have hre : (polylog (2 - 1) (x : ℂ)).re = -Real.log (1 - x) := by
    simpa using congrArg (- ·) (Complex.log_ofReal_re (1 - x))
  simpa only [hre] using hasDerivAt_polylog_ofReal_re 2 hx hx0

/-- Under composition with a monomial `w ↦ c * w ^ m` whose value at `z` lies in the principal
domain, the Euler differential operator `z ↦ z * deriv · z` multiplies `polylog n` by `m` and
lowers the weight by one. This holds at `z = 0` as well, where both sides vanish. -/
theorem mul_deriv_polylog_comp_const_mul_pow (n : ℤ) (m : ℕ) (c : ℂ) {z : ℂ}
    (hz : 1 - c * z ^ m ∈ Complex.slitPlane) :
    z * deriv (fun w ↦ polylog n (c * w ^ m)) z = (m : ℂ) * polylog (n - 1) (c * z ^ m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hcomp : deriv (fun w ↦ polylog n (c * w ^ m)) z =
      deriv (polylog n) (c * z ^ m) * (c * ((m : ℂ) * z ^ (m - 1))) :=
    ((differentiableAt_polylog n hz).hasDerivAt.comp z
      ((hasDerivAt_pow m z).const_mul c)).deriv
  rw [hcomp, ← mul_deriv_polylog n hz, ← mul_pow_sub_one hm z]
  ring

/-- **Euler recursion in the exponential variable.** Along `t ↦ exp (c * t) * z` in the principal
domain, differentiation in `t` lowers the weight of the polylogarithm by one and multiplies by
`c`. -/
theorem hasDerivAt_polylog_exp_mul (n : ℤ) {c t : ℝ} {z : ℂ}
    (hz : 1 - (Real.exp (c * t) : ℂ) * z ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℝ ↦ polylog n ((Real.exp (c * s) : ℂ) * z))
      (c * polylog (n - 1) ((Real.exp (c * t) : ℂ) * z)) t := by
  have h := (differentiableAt_polylog n hz).hasDerivAt.comp t
    (((hasDerivAt_id t).const_mul c).exp.ofReal_comp.mul_const z)
  refine h.congr_deriv ?_
  rw [← mul_deriv_polylog n hz]
  simp only [id_eq, mul_one, Complex.ofReal_mul]
  ring

/-- For `c < 0`, every integer-weight polylogarithm tends to `0` along `t ↦ exp (c * t) * z` as
`t → ∞`. -/
theorem tendsto_polylog_exp_mul_atTop (n : ℤ) {c : ℝ} (hc : c < 0) (z : ℂ) :
    Tendsto (fun t : ℝ ↦ polylog n ((Real.exp (c * t) : ℂ) * z)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ (Real.exp (c * t) : ℂ) * z) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp this).mul_const z
  simpa [Function.comp_def] using
    (differentiableAt_polylog n (z := 0) (by simp)).continuousAt.tendsto.comp h

/-- On a compact subset `K` of the principal domain, every integer-weight polylogarithm vanishes
at least linearly along the segments from `0` to the points of `K`, uniformly in `K`. -/
theorem exists_norm_polylog_ofReal_mul_le (n : ℤ) {K : Set ℂ} (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖polylog n ((t : ℂ) * z)‖ ≤ C * t := by
  have hmaps : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, 1 - (p.1 : ℂ) * p.2 ∈ Complex.slitPlane := fun p hp ↦
    Complex.one_sub_ofReal_mul_mem_slitPlane (hKΩ hp.2) hp.1
  have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (polylog n) ((p.1 : ℂ) * p.2) * p.2)
      (Icc (0 : ℝ) 1 ×ˢ K) :=
    ((analyticOnNhd_polylog n).deriv.continuousOn.comp (by fun_prop) hmaps).mul (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hcont
  refine ⟨C, fun z hz t ht ↦ ?_⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (f := fun s : ℝ ↦ polylog n ((s : ℂ) * z)) (C := C)
    (fun s hs ↦ ((differentiableAt_polylog n (hmaps (s, z) ⟨hs, hz⟩)).hasDerivAt.comp s
      (by simpa using (hasDerivAt_id s).ofReal_comp.mul_const z)).hasDerivWithinAt)
    (fun s hs ↦ hC (s, z) ⟨Ico_subset_Icc_self hs, hz⟩) t ht
  simpa using h

/-- **Taylor's formula for polylogarithms along `u ↦ exp (-u) w`.** If the path
`t ↦ exp (-t u) w`, `0 ≤ t ≤ 1`, stays in a compact subset `K` of `ℂ ∖ [1, ∞)`, then
`Li_n(exp (-u) w) = ∑_{l < k} (-u) ^ l / l! Li_{n - l}(w) + O(‖u‖ ^ k)`, where the constant depends
only on `n`, `k` and `K`. -/
theorem exists_norm_polylog_exp_neg_mul_sub_sum_le (n : ℤ) (k : ℕ) {K : Set ℂ}
    (hK : IsCompact K) (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, 0 ≤ C ∧ ∀ u w : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (-(t * u)) * w ∈ K) →
      ‖polylog n (Complex.exp (-u) * w) -
        ∑ l ∈ Finset.range k, (-u) ^ l / l ! * polylog (n - l) w‖ ≤ C * ‖u‖ ^ k := by
  induction k generalizing n with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((analyticOnNhd_polylog n).continuousOn.mono hKΩ)
    refine ⟨|C|, abs_nonneg C, fun u w huw ↦ ?_⟩
    simpa using (hC _ (by simpa using huw 1 (by simp))).trans (le_abs_self C)
  | succ k ih =>
    obtain ⟨C, hC₀, hC⟩ := ih (n - 1)
    refine ⟨C, hC₀, fun u w huw ↦ ?_⟩
    have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ polylog n (Complex.exp (-(t * u)) * w) -
            ∑ l ∈ Finset.range (k + 1), (-(t * u)) ^ l / l ! * polylog (n - l) w)
          (-u * (polylog (n - 1) (Complex.exp (-(t * u)) * w) -
            ∑ l ∈ Finset.range k, (-(t * u)) ^ l / l ! * polylog (n - 1 - l) w)) t := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(t * u)) (-u) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u).fun_neg
      have h1 := (differentiableAt_polylog n (hKΩ (huw t ht))).hasDerivAt.comp t
        (hlin.cexp.mul_const w)
      have h2 (l : ℕ) : HasDerivAt
          (fun t : ℝ ↦ (-(t * u)) ^ (l + 1) / (l + 1)! * polylog (n - (l + 1 : ℕ)) w)
          (-u * ((-(t * u)) ^ l / l ! * polylog (n - 1 - l) w)) t := by
        refine (((hlin.pow (l + 1)).div_const ((l + 1)! : ℂ)).mul_const _).congr_deriv ?_
        have : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast l.succ_ne_zero
        rw [show n - (l + 1 : ℕ) = n - 1 - l by push_cast; ring, Nat.factorial_succ]
        push_cast
        field_simp
      simp only [Finset.sum_range_succ' _ k, pow_zero]
      refine (h1.fun_sub ((HasDerivAt.fun_sum fun l _ ↦ h2 l).add_const _)).congr_deriv ?_
      rw [← mul_deriv_polylog n (hKΩ (huw t ht)), mul_sub, Finset.mul_sum]
      ring
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C * ‖u‖ ^ (k + 1))
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) fun t ht ↦ ?_
    · simpa [Finset.sum_range_succ', sub_eq_zero] using h
    · have ht' := Ico_subset_Icc_self ht
      have hb := hC (t * u) w fun r hr ↦ by
        simpa [mul_assoc] using huw (r * t) (unitInterval.mul_mem hr ht')
      have hu : ‖(t : ℂ) * u‖ ≤ ‖u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
        exact mul_le_of_le_one_left (norm_nonneg u) ht'.2
      rw [norm_mul, norm_neg]
      calc _ ≤ ‖u‖ * (C * ‖u‖ ^ k) := by gcongr; exact hb.trans (by gcongr)
        _ = _ := by ring

private lemma polylog_sub_one_div_eq_mul_deriv_on_Ioc (n : ℤ) {z : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    polylog (n - 1) ((t : ℂ) * z) / (t : ℂ) = z * deriv (polylog n) ((t : ℂ) * z) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have htz : 1 - (t : ℂ) * z ∈ Complex.slitPlane :=
    Complex.one_sub_ofReal_mul_mem_slitPlane hz (Ioc_subset_Icc_self ht)
  rw [← mul_deriv_polylog n htz, mul_assoc, mul_div_cancel_left₀ _ ht0]

/-- For every integer weight `n : ℤ` and every `z` in the principal domain
`{z | 1 - z ∈ Complex.slitPlane}`, the radial quotient `t ↦ polylog n (t * z) / t` is interval
integrable on `[0, 1]`. -/
theorem intervalIntegrable_polylog_div (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t : ℝ ↦ polylog n ((t : ℂ) * z) / (t : ℂ)) volume 0 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv (polylog (n + 1)) ((t : ℂ) * z))
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (((analyticOnNhd_polylog (n + 1)).deriv.continuousOn).comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ Complex.one_sub_ofReal_mul_mem_slitPlane hz ht)
  refine hcont.intervalIntegrable.congr ?_
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  simpa only [add_sub_cancel_right] using
    (polylog_sub_one_div_eq_mul_deriv_on_Ioc (n + 1) hz ht).symm

/-- **Recursive radial-integral representation of polylogarithms.** For every integer weight `n : ℤ`
and every `z` in the principal domain `{z | 1 - z ∈ Complex.slitPlane}`,
`polylog n z = ∫ t in 0..1, polylog (n - 1) (t * z) / t`. -/
theorem polylog_eq_integral (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    polylog n z = ∫ t : ℝ in 0..1, polylog (n - 1) ((t : ℂ) * z) / (t : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ polylog n ((t : ℂ) * z)
  let g' : ℝ → ℂ := fun t ↦ z * deriv (polylog n) ((t : ℂ) * z)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htz : 1 - (t : ℂ) * z ∈ Complex.slitPlane :=
      Complex.one_sub_ofReal_mul_mem_slitPlane hz ht
    have hin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    simpa only [g, g', Function.comp_def, smul_eq_mul] using
      ((differentiableAt_polylog n htz).hasDerivAt).scomp t hin
  have hint_g' : IntervalIntegrable g' volume 0 1 := by
    refine (intervalIntegrable_polylog_div (n - 1) hz).congr ?_
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact polylog_sub_one_div_eq_mul_deriv_on_Ioc n hz ht
  have hcongr : (∫ t : ℝ in 0..1, polylog (n - 1) ((t : ℂ) * z) / (t : ℂ)) =
      ∫ t : ℝ in 0..1, g' t := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    exact polylog_sub_one_div_eq_mul_deriv_on_Ioc n hz ht
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g']
  simp [g]

/-- Shifted form of the recursive radial-integral representation: for every integer weight `n : ℤ`
and every `z` in `{z | 1 - z ∈ Complex.slitPlane}`,
`polylog (n + 1) z = ∫ t in 0..1, polylog n (t * z) / t`. -/
theorem polylog_add_one_eq_integral (n : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    polylog (n + 1) z = ∫ t : ℝ in 0..1, polylog n ((t : ℂ) * z) / (t : ℂ) := by
  simpa only [add_sub_cancel_right] using polylog_eq_integral (n + 1) hz

/-- `polylog 1` is continuous at `z : ℂ` if and only if `1 - z ∈ Complex.slitPlane`, characterizing
its maximal domain of continuity across `ℂ` (failing at the logarithmic pole `z = 1` and along the
open branch cut `(1, ∞)`). -/
theorem continuousAt_polylog_one_iff {z : ℂ} :
    ContinuousAt (polylog 1) z ↔ 1 - z ∈ Complex.slitPlane := by
  refine ⟨fun hc ↦ ?_, fun hz ↦ (hasDerivAt_polylog_one hz).continuousAt⟩
  apply Complex.continuousAt_log_iff.mp
  have h : ContinuousAt (fun w : ℂ ↦ -polylog 1 (1 - w)) (1 - z) :=
    (hc.comp_of_eq (continuousAt_const.sub continuousAt_id) (by simp)).neg
  simpa only [polylog_one, sub_sub_cancel, neg_neg] using h

end TauCeti.Polylog
