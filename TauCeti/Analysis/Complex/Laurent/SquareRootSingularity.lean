/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Complex.Laurent.Darboux
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.SlitPlane.Disc
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.Sqrt.Deriv

/-!
# Darboux's method for inverse square root singularities

Let `f(z) = ∑ aₙ zⁿ` near `0`, let `f` be analytic on the closed disc `|z| ≤ r` except at finitely
many points `w` of the circle `|z| = r`, and suppose that near each of them, inside the disc,
`f(z) = H_w(√(1 - z / w)) / √(1 - z / w)` with `H_w` analytic at `0`. Then

  `aₙ = (1/2)ₙ / n! ∑_w w⁻ⁿ H_w(0) + o(r⁻ⁿ / n)`,

where `(1/2)ₙ / n!`, written `Ring.multichoose (1 / 2) n`, is the coefficient of `zⁿ` in
`(1 - z)^{-1/2}`.

## Main results

* `TauCeti.tendsto_mul_pow_smul_sub_sum_multichoose_smul`: the asymptotic formula.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 8.
* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/2.10.iv>.

The argument follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/OrthogonalPolynomials/JacobiDarbouxAsymptotic.lean`, where it is carried out for the
generating function of the Jacobi polynomials.
-/

public section

open Asymptotics Complex Filter Metric Set
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative of `h(√(1 - z / w))` is `O(|z - w|^{-1/2})` as `z → w` inside the disc
`|z| < |w|` when `h` is continuously differentiable at `0`. -/
private theorem isBigO_deriv_comp_sqrt_one_sub_div {h : ℂ → E} (hh : ContDiffAt ℂ 1 h 0) (w : ℂ) :
    deriv (fun z ↦ h (sqrt (1 - z / w))) =O[𝓝[ball 0 ‖w‖] w] fun z ↦ ‖z - w‖ ^ (-1 / 2 : ℝ) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have ht : Tendsto (fun z ↦ 1 - z / w) (𝓝[ball 0 ‖w‖] w) (𝓝[slitPlane] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun z ↦ 1 - z / w) w := by fun_prop
      simpa [ContinuousAt, div_self hw] using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mem_ball_zero_iff] at hz
      exact .inl <| re_one_sub_div_pos hz.le fun h ↦ hz.ne (h ▸ rfl)
  refine ((hh.isBigO_deriv_comp_sqrt.comp_tendsto ht).const_smul_left (-w⁻¹)).congr'
    ?_ ?_ |>.trans (isBigO_const_mul_self (‖w‖⁻¹ ^ (-1 / 2 : ℝ)) _ _)
  · refine .of_forall fun z ↦ ?_
    have := deriv_comp_mul_left w⁻¹ (fun u ↦ h (sqrt (1 - u))) z
    rw [deriv_comp_const_sub (fun u ↦ h (sqrt u))] at this
    simpa only [div_eq_inv_mul, Function.comp_apply, Pi.smul_apply, neg_smul, smul_neg]
      using this.symm
  · refine .of_forall fun z ↦ ?_
    have h1 : 1 - z / w = -(z - w) * w⁻¹ := by field_simp; ring
    simp only [Function.comp_apply]
    rw [h1, norm_mul, norm_neg, norm_inv, Real.mul_rpow (norm_nonneg _) (by positivity), mul_comm]

variable {r : ℝ}

/-- The comparison function `∑_{w ∈ S} C_w / √(1 - z / w)`. -/
private noncomputable def invSqrtSum (S : Finset (sphere (0 : ℂ) r)) (C : sphere (0 : ℂ) r → E)
    (z : ℂ) : E :=
  ∑ w ∈ S, (sqrt (1 - z / w))⁻¹ • C w

/-- The comparison function is analytic on the closed disc off the points of `S`. -/
private theorem contDiffAt_invSqrtSum {S : Finset (sphere (0 : ℂ) r)} (C : sphere (0 : ℂ) r → E)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hzS : ∀ w ∈ S, z ≠ w) : ContDiffAt ℂ ω (invSqrtSum S C) z := by
  refine ContDiffAt.sum fun w hw ↦ ContDiffAt.smul ?_ contDiffAt_const
  have hs := re_one_sub_div_pos (hz.trans_eq (norm_eq_of_mem_sphere w).symm) (hzS w hw)
  exact ((AnalyticAt.csqrt (f := fun z ↦ 1 - z / (w : ℂ)) (by fun_prop) (.inl hs)).inv
    (sqrt_ne_zero_of_re_pos hs)).contDiffAt

/-- The Taylor series of the comparison function. -/
private theorem hasSum_invSqrtSum (S : Finset (sphere (0 : ℂ) r)) (C : sphere (0 : ℂ) r → E) {z : ℂ}
    (hz : ‖z‖ < r) :
    HasSum (fun n ↦ z ^ n • Ring.multichoose (1 / 2 : ℂ) n • ∑ w ∈ S, (w : ℂ)⁻¹ ^ n • C w)
      (invSqrtSum S C z) := by
  simp only [invSqrtSum, Finset.smul_sum]
  refine hasSum_sum fun w _ ↦ ?_
  have hzw : ‖z / w‖ < 1 := by
    rwa [norm_div, norm_eq_of_mem_sphere, div_lt_one ((norm_nonneg z).trans_lt hz)]
  have h := (hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := 1 / 2) hzw).smul_const (C w)
  rw [cpow_neg, one_div, ← sqrt] at h
  rw [one_div]
  refine h.congr_fun fun n ↦ ?_
  rw [smul_smul, smul_smul, div_eq_mul_inv, mul_pow]
  congr 1
  ring

/-- If `f(z) = h(√(1 - z / w)) / √(1 - z / w)` near `w ∈ S` inside the disc, then subtracting the
comparison function leaves a function whose derivative is `O(|z - w|^{-1/2})`. -/
private theorem isBigO_deriv_sub_invSqrtSum {S : Finset (sphere (0 : ℂ) r)} {f h : ℂ → E}
    (C : sphere (0 : ℂ) r → E) {w : sphere (0 : ℂ) r} (hw : w ∈ S)
    (hh : ContDiffAt ℂ 1 (dslope h 0) 0) (hhC : h 0 = C w)
    (hfh : f =ᶠ[𝓝[ball 0 r] (w : ℂ)] fun z ↦ (sqrt (1 - z / w))⁻¹ • h (sqrt (1 - z / w))) :
    deriv (f - invSqrtSum S C) =O[𝓝[ball 0 r] (w : ℂ)] fun z ↦ ‖z - w‖ ^ (-1 / 2 : ℝ) := by
  have hwr : ‖(w : ℂ)‖ = r := norm_eq_of_mem_sphere w
  have hre {u : ℂ} (hu : u ∈ ball 0 r) : 0 < (1 - u / w).re :=
    re_one_sub_div_pos ((mem_ball_zero_iff.1 hu).trans_eq hwr.symm).le
      fun h ↦ (mem_ball_zero_iff.1 (h ▸ hu)).ne hwr
  -- Near `w` the difference is `q(√(1 - z / w))`, with `q` the slope of `h` at `0`, minus the terms
  -- of the other points of `S`, which are analytic at `w`.
  have hq := isBigO_deriv_comp_sqrt_one_sub_div hh w
  rw [hwr] at hq
  have hk : ContDiffAt ℂ 1 (invSqrtSum (S.erase w) C) w :=
    (contDiffAt_invSqrtSum C hwr.le fun v hv h ↦
      Finset.ne_of_mem_erase hv (Subtype.ext h.symm)).of_le le_top
  have hone : (fun _ ↦ (1 : ℝ)) =O[𝓝[ball 0 r] (w : ℂ)] fun z ↦ ‖z - w‖ ^ (-1 / 2 : ℝ) := by
    refine .of_bound' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ one_pos)] with z hzr hz
    have hzw : z ≠ w := fun h ↦ (mem_ball_zero_iff.1 (h ▸ hzr)).ne hwr
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity)]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.2 (sub_ne_zero.2 hzw))
      (mem_ball_iff_norm.1 hz).le (by norm_num)
  have hroot : Tendsto (fun z ↦ sqrt (1 - z / w)) (𝓝[ball 0 r] (w : ℂ)) (𝓝 0) := by
    rcases eq_or_ne (w : ℂ) 0 with h0 | h0
    · simp [← hwr, h0]
    have h : ContinuousAt (fun z ↦ sqrt (1 - z / w)) w :=
      .comp (continuousAt_sqrt (by simp [h0])) (by fun_prop)
    simpa [ContinuousAt, h0] using h.tendsto.mono_left nhdsWithin_le_nhds
  refine (hq.sub (((hk.continuousAt_deriv one_ne_zero).tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
    |>.trans hone)).congr' ?_ .rfl
  filter_upwards [eventually_eventually_nhdsWithin.2 hfh, self_mem_nhdsWithin,
    (hk.eventually_differentiableAt le_rfl).filter_mono nhdsWithin_le_nhds,
    hroot.eventually (hh.eventually_differentiableAt le_rfl)] with z hz hzr hkz hqz
  rw [isOpen_ball.nhdsWithin_eq hzr] at hz
  have hfz : f - invSqrtSum S C =ᶠ[𝓝 z]
      (fun z ↦ dslope h 0 (sqrt (1 - z / w))) - invSqrtSum (S.erase w) C := by
    filter_upwards [hz, isOpen_ball.mem_nhds hzr] with u hu hur
    simp only [Pi.sub_apply, hu, invSqrtSum, ← Finset.add_sum_erase S _ hw,
      dslope_of_ne _ (sqrt_ne_zero_of_re_pos (hre hur)), slope_def_module, sub_zero, smul_sub, hhC]
    abel
  have hsz : DifferentiableAt ℂ (fun z ↦ sqrt (1 - z / w)) z :=
    (AnalyticAt.csqrt (f := fun z ↦ 1 - z / (w : ℂ)) (by fun_prop)
      (.inl (hre hzr))).differentiableAt
  rw [hfz.deriv_eq, deriv_sub (DifferentiableAt.fun_comp' z hqz hsz) hkz]

/-- The complete case of `tendsto_mul_pow_smul_sub_sum_multichoose_smul`. -/
private theorem tendsto_mul_pow_smul_sub_of_completeSpace [CompleteSpace E] {f : ℂ → E} {a : ℕ → E}
    (hr : 0 < r) {S : Finset (sphere (0 : ℂ) r)}
    (ha : ∀ᶠ z in 𝓝 0, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hf : ∀ z : ℂ, ‖z‖ ≤ r → (∀ w ∈ S, z ≠ w) → AnalyticAt ℂ f z) {H : sphere (0 : ℂ) r → ℂ → E}
    (hH : ∀ w ∈ S, AnalyticAt ℂ (H w) 0)
    (hfH : ∀ w ∈ S, f =ᶠ[𝓝[ball 0 r] (w : ℂ)]
      fun z ↦ (sqrt (1 - z / w))⁻¹ • H w (sqrt (1 - z / w))) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * r ^ n) •
      (a n - Ring.multichoose (1 / 2 : ℂ) n • ∑ w ∈ S, (w : ℂ)⁻¹ ^ n • H w 0)) atTop (𝓝 0) := by
  let g := invSqrtSum S fun w ↦ H w 0
  have hg (z : ℂ) (hz : ‖z‖ ≤ r) (hzS : ∀ w ∈ S, z ≠ w) : AnalyticAt ℂ g z :=
    (contDiffAt_invSqrtSum _ hz hzS).analyticAt
  have hball {z : ℂ} (hz : z ∈ ball 0 r) : ‖z‖ ≤ r ∧ ∀ w ∈ S, z ≠ w := by
    rw [mem_ball_zero_iff] at hz
    exact ⟨hz.le, fun w _ h ↦ hz.ne (h ▸ norm_eq_of_mem_sphere w)⟩
  -- Both families of coefficients are read off on a small circle, of radius `ρ`.
  obtain ⟨ε, hε, hε'⟩ := eventually_nhds_iff_ball.1 ha
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min hε hr)
  rw [lt_min_iff] at hρ'
  have hfa (n : ℕ) : circleLaurentCoeff f 0 ρ n = a n := by
    simpa using circleLaurentCoeff_eq_of_hasSum (R := ENNReal.ofReal ε)
      (fun z hz ↦ by simpa using hε' z (by rwa [eball_ofReal] at hz)) hρ
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 hρ'.1) n
  have hga (n : ℕ) : circleLaurentCoeff g 0 ρ n =
      Ring.multichoose (1 / 2 : ℂ) n • ∑ w ∈ S, (w : ℂ)⁻¹ ^ n • H w 0 := by
    refine (circleLaurentCoeff_eq_of_hasSum (R := ENNReal.ofReal r)
      (fun z hz ↦ by
        rw [eball_ofReal, mem_ball_zero_iff] at hz
        simpa only [sub_zero] using hasSum_invSqrtSum S (fun w ↦ H w 0) hz) hρ
      ((ENNReal.ofReal_lt_ofReal_iff hr).2 hρ'.2) n).trans (by simp)
  have hD := tendsto_pow_mul_zpow_smul_circleLaurentCoeff_sub_of_iteratedDeriv_of_isBigO_rpow
    (f := f) (g := g) (h := deriv (f - g)) (c := 0) (S := (↑) '' (S : Set (sphere (0 : ℂ) r)))
    1 le_rfl hρ hρ'.2
    (fun z hz ↦ ((hball hz.1).elim (hf z)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ((hball hz.1).elim (hg z)).differentiableAt.differentiableWithinAt)
    (S.finite_toSet.image _) (Subtype.coe_image_subset _ _)
    (fun z hz ↦ by
      have hz' : ∀ w ∈ S, z ≠ w := fun w hw h ↦ hz.2 ⟨w, hw, h.symm⟩
      have hzr := mem_closedBall_zero_iff.1 hz.1.1
      exact ((hf z hzr hz').sub (hg z hzr hz')).deriv.continuousAt.continuousWithinAt)
    (forall_mem_image.2 fun w hw ↦ ⟨1 / 2, by norm_num, by
      rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
      exact isBigO_deriv_sub_invSqrtSum _ hw ((hH w hw).dslope 0).contDiffAt rfl (hfH w hw)⟩)
    (fun z hz ↦ by
      simpa only [iteratedDeriv_one, Pi.sub_apply] using
        (deriv_sub ((hball hz.1).elim (hf z)).differentiableAt
          ((hball hz.1).elim (hg z)).differentiableAt).symm)
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ Nat.cast_injective.tendsto_cofinite
  refine (hD.comp hcast).congr fun n ↦ ?_
  simp [hfa, hga]

/-- **Darboux's method for inverse square root singularities**: let `f(z) = ∑ zⁿ aₙ` near `0`, let
`f` be analytic on the closed disc `|z| ≤ r` off a finite subset `S` of the circle `|z| = r`, and
for `w ∈ S` let `f(z) = H_w(√(1 - z / w)) / √(1 - z / w)` for `z` near `w` with `|z| < r`, where
`H_w` is analytic at `0`. Then `n rⁿ (aₙ - (1/2)ₙ / n! ∑_{w ∈ S} w⁻ⁿ H_w(0)) → 0`. -/
theorem tendsto_mul_pow_smul_sub_sum_multichoose_smul {f : ℂ → E} {a : ℕ → E}
    (hr : 0 ≤ r) {S : Finset (sphere (0 : ℂ) r)}
    (ha : ∀ᶠ z in 𝓝 0, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hf : ∀ z : ℂ, ‖z‖ ≤ r → (∀ w ∈ S, z ≠ w) → AnalyticAt ℂ f z) {H : sphere (0 : ℂ) r → ℂ → E}
    (hH : ∀ w ∈ S, AnalyticAt ℂ (H w) 0)
    (hfH : ∀ w ∈ S, f =ᶠ[𝓝[ball 0 r] (w : ℂ)]
      fun z ↦ (sqrt (1 - z / w))⁻¹ • H w (sqrt (1 - z / w))) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * r ^ n) •
      (a n - Ring.multichoose (1 / 2 : ℂ) n • ∑ w ∈ S, (w : ℂ)⁻¹ ^ n • H w 0)) atTop (𝓝 0) := by
  rcases hr.eq_or_lt with rfl | hr
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  -- Pass to the completion of `E`, which changes no norm.
  let ι : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have h := tendsto_mul_pow_smul_sub_of_completeSpace (f := ι ∘ f) (a := ι ∘ a)
    (H := fun w ↦ ι ∘ H w) hr
    (ha.mono fun z hz ↦ by simpa only [Function.comp_def, map_smul] using ι.hasSum hz)
    (fun z hz hzS ↦ (ι.analyticAt _).comp (hf z hz hzS))
    (fun w hw ↦ (ι.analyticAt _).comp (hH w hw))
    (fun w hw ↦ (hfH w hw).mono fun z hz ↦ by simp only [Function.comp_apply, hz, map_smul])
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, ← map_sum, ← map_smul, ← map_sub, norm_smul]
  exact congrArg _ (UniformSpace.Completion.norm_coe _)

end TauCeti
