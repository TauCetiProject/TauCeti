/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra
import TauCeti.Analysis.Polynomial.Fourier
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.Entropy.Resolvent

/-!
# Entropy contraction under dilations of the unit disc

Let `h` be a positive harmonic function on the unit disc, the real part of a function `g` that is
holomorphic on the open disc and continuous on its closure. For `‖c‖ ≤ 1` the dilation
`z ↦ h (c z)` has the same mean `h 0` over the unit circle as `h`, and its entropy is smaller by
the factor `‖c‖ ^ 2`:

`⨍ h (c z) log h (c z) - h 0 log h 0 ≤ ‖c‖ ^ 2 * (⨍ h log h - h 0 log h 0)`

(`DiffContOnCl.circleAverage_mul_log_re_comp_mul_le`). The factor is the square of the norm of the
dilation on the functions of mean zero in `L²`, so the entropy contracts at the same rate as the
variance.

The proof transfers the `L²` estimate
(`DiffContOnCl.circleAverage_norm_sq_comp_mul_le`) to the entropy in two steps. The function
`ω = (g - g 0) / (g + conj (g 0))` maps the disc to itself and vanishes at `0`, and

`h 0 / h = ‖1 - ω‖ ^ 2 / (1 - ‖ω‖ ^ 2) = ∑ k, ‖ω ^ k * (1 - ω)‖ ^ 2`.

The `L²` estimate for the holomorphic functions `ω ^ k * (1 - ω)` therefore gives the contraction
for the mean of `1 / h` (`DiffContOnCl.circleAverage_inv_re_comp_mul_le`). Applied to `h + t` for
all `t > 0`, it gives the contraction for the mean of `h log h`, by
`TauCeti.integral_mul_log_le_integral_mul_log_of_forall_integral_inv_add_le`.

## Main results

* `DiffContOnCl.circleAverage_norm_sq_comp_mul_le`: the contraction in `L²`.
* `DiffContOnCl.circleAverage_inv_re_comp_mul_le`: the contraction for the mean of `1 / re g`.
* `DiffContOnCl.circleAverage_mul_log_re_comp_mul_le`: the contraction for the entropy of `re g`.
-/

public section

open MeasureTheory Metric Set Real
open scoped ComplexConjugate

namespace TauCeti

/-- A dilation of a function that is continuous on the closed unit disc is integrable over the unit
circle. -/
private theorem circleIntegrable_comp_mul {E : Type*} [NormedAddCommGroup E] {φ : ℂ → E}
    (hφ : ContinuousOn φ (closedBall 0 1)) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    CircleIntegrable (fun z ↦ φ (c * z)) 0 1 := by
  refine (hφ.comp (by fun_prop) fun z hz ↦ ?_).circleIntegrable'
  exact balanced_closedBall_zero.smul_mem hc (sphere_subset_closedBall (by simpa using hz))

/-- The mean square of a dilation is a continuous function on the disc algebra. -/
private theorem continuous_circleAverage_norm_sq_extend_mul {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Continuous fun f : discAlgebra (0 : ℂ) 1 ↦
      circleAverage (fun z ↦ ‖DiscAlgebra.extend f (c * z)‖ ^ 2) 0 1 := by
  have hmem (θ : ℝ) : c * circleMap 0 1 θ ∈ closedBall (0 : ℂ) 1 :=
    balanced_closedBall_zero.smul_mem hc
      (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))
  have hext (f : discAlgebra (0 : ℂ) 1) (θ : ℝ) : DiscAlgebra.extend f (c * circleMap 0 1 θ) =
      (f : C(closedBall (0 : ℂ) 1, ℂ)) ⟨c * circleMap 0 1 θ, hmem θ⟩ :=
    DiscAlgebra.extend_apply f ⟨_, hmem θ⟩
  have hj : Continuous fun p : discAlgebra (0 : ℂ) 1 × ℝ ↦
      ‖DiscAlgebra.extend p.1 (c * circleMap 0 1 p.2)‖ ^ 2 := by
    simp only [hext]
    exact ((continuous_subtypeVal.comp continuous_fst).eval
      (Continuous.subtype_mk (by fun_prop) _)).norm.pow 2
  simp only [circleAverage_def, smul_eq_mul]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (f : discAlgebra (0 : ℂ) 1) θ ↦
        ‖DiscAlgebra.extend f (c * circleMap 0 1 θ)‖ ^ 2) hj _ _)

/-- **Contraction of the mean square under a dilation.** Let `ψ` be holomorphic on the open unit
disc and continuous on its closure. For `‖c‖ ≤ 1` the mean of `‖ψ (c z)‖ ^ 2` over the unit circle
is at most the convex combination, with weight `‖c‖ ^ 2`, of `‖ψ 0‖ ^ 2` and the mean of
`‖ψ z‖ ^ 2`. -/
theorem _root_.DiffContOnCl.circleAverage_norm_sq_comp_mul_le {ψ : ℂ → ℂ}
    (hψ : DiffContOnCl ℂ ψ (ball 0 1)) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    circleAverage (fun z ↦ ‖ψ (c * z)‖ ^ 2) 0 1 ≤
      (1 - ‖c‖ ^ 2) * ‖ψ 0‖ ^ 2 + ‖c‖ ^ 2 * circleAverage (fun z ↦ ‖ψ z‖ ^ 2) 0 1 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hmem1 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |1|) : z ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (by simpa using hz)
  have hmem {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |1|) : c * z ∈ closedBall (0 : ℂ) 1 :=
    balanced_closedBall_zero.smul_mem hc (hmem1 hz)
  -- Both sides are continuous in `ψ` on the disc algebra, in which polynomials are dense.
  have hcont0 := continuous_circleAverage_norm_sq_extend_mul (c := 0) (by simp)
  have hcont1 := continuous_circleAverage_norm_sq_extend_mul (c := 1) (by simp)
  simp only [zero_mul, circleAverage_const] at hcont0
  simp only [one_mul] at hcont1
  have key (f : discAlgebra (0 : ℂ) 1) :
      circleAverage (fun z ↦ ‖DiscAlgebra.extend f (c * z)‖ ^ 2) 0 1 ≤
        (1 - ‖c‖ ^ 2) * ‖DiscAlgebra.extend f 0‖ ^ 2 +
          ‖c‖ ^ 2 * circleAverage (fun z ↦ ‖DiscAlgebra.extend f z‖ ^ 2) 0 1 := by
    refine (DiscAlgebra.denseRange_aeval_coord 0 1).induction_on f
      (isClosed_le (continuous_circleAverage_norm_sq_extend_mul hc)
        ((hcont0.const_mul _).add (hcont1.const_mul _))) fun P ↦ ?_
    convert P.circleAverage_norm_sq_eval_mul_le hc using 1
    · exact circleAverage_congr_sphere fun z hz ↦ by
        simp only [DiscAlgebra.extend_aeval_coord P (hmem hz)]
    · rw [DiscAlgebra.extend_aeval_coord P h0]
      congr 2
      exact circleAverage_congr_sphere fun z hz ↦ by
        simp only [DiscAlgebra.extend_aeval_coord P (hmem1 hz)]
  have hf := key (DiscAlgebra.of 0 1 ψ hψ.continuousOn_ball hψ.differentiableOn)
  rw [DiscAlgebra.extend_of _ _ _ h0] at hf
  convert hf using 1
  · exact circleAverage_congr_sphere fun z hz ↦ by
      simp only [DiscAlgebra.extend_of _ _ _ (hmem hz)]
  · congr 2
    exact circleAverage_congr_sphere fun z hz ↦ by
      simp only [DiscAlgebra.extend_of _ _ _ (hmem1 hz)]

/-- For `w` and `a` in the right half-plane, `ω = (w - a) / (w + conj a)` lies in the unit disc and
`‖1 - ω‖ ^ 2 * re w = re a * (1 - ‖ω‖ ^ 2)`. -/
private theorem norm_sub_div_add_conj {w a : ℂ} (hw : 0 < w.re) (ha : 0 < a.re) :
    ‖(w - a) / (w + conj a)‖ < 1 ∧
      ‖1 - (w - a) / (w + conj a)‖ ^ 2 * w.re = a.re * (1 - ‖(w - a) / (w + conj a)‖ ^ 2) := by
  have hne : w + conj a ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
    linarith
  have hdiff : ‖w + conj a‖ ^ 2 - ‖w - a‖ ^ 2 = 4 * w.re * a.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have hone : 1 - (w - a) / (w + conj a) = (2 * a.re : ℝ) / (w + conj a) := by
    rw [eq_div_iff hne, sub_mul, one_mul, div_mul_cancel₀ _ hne, ← Complex.add_conj]
    ring
  constructor
  · rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    nlinarith [mul_pos hw ha]
  · rw [hone, norm_div, norm_div, Complex.norm_real, norm_eq_abs, div_pow, div_pow, sq_abs,
      show ‖w - a‖ ^ 2 = ‖w + conj a‖ ^ 2 - 4 * w.re * a.re by linarith]
    field_simp
    ring

/-- For `g` with positive real part on the closed disc, `ω = (g - g 0) / (g + conj (g 0))` is
holomorphic with values in the open disc, and the functions `ω ^ k * (1 - ω)` are a decomposition of
`re (g 0) / re g` into squares: the first `K` terms have the sum
`re (g 0) / re g * (1 - ‖ω‖ ^ (2 K))`. -/
private theorem exists_sum_norm_sq_eq_mul_inv_re {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (g z).re) :
    ∃ ω : ℂ → ℂ, DiffContOnCl ℂ ω (ball 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ‖ω z‖ < 1) ∧
      ∀ K : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, ∑ k ∈ Finset.range K, ‖ω z ^ k * (1 - ω z)‖ ^ 2 =
        (g 0).re * (g z).re⁻¹ * (1 - (‖ω z‖ ^ 2) ^ K) := by
  have ha := hpos 0 (mem_closedBall_self zero_le_one)
  refine ⟨fun z ↦ (g z - g 0) / (g z + conj (g 0)), ?_,
    fun z hz ↦ (norm_sub_div_add_conj (hpos z hz) ha).1, fun K z hz ↦ ?_⟩
  · have hne (z : ℂ) (hz : z ∈ closure (ball (0 : ℂ) 1)) : g z + conj (g 0) ≠ 0 := fun h ↦ by
      rw [closure_ball _ one_ne_zero] at hz
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
      linarith [hpos z hz]
    simpa only [div_eq_mul_inv, smul_eq_mul, Pi.inv_apply] using
      (hg.sub_const (g 0)).smul ((hg.add_const (conj (g 0))).inv hne)
  · have h := (norm_sub_div_add_conj (hpos z hz) ha).2
    set w := (g z - g 0) / (g z + conj (g 0))
    have hgeom : ∑ k ∈ Finset.range K, ‖w ^ k * (1 - w)‖ ^ 2 =
        ‖1 - w‖ ^ 2 * ∑ k ∈ Finset.range K, (‖w‖ ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, mul_comm]
    rw [hgeom, ← mul_neg_geom_sum (‖w‖ ^ 2) K, eq_div_of_mul_eq (hpos z hz).ne' h]
    ring

/-- The contraction of the mean of `1 / re g`, for the first `K` terms of the decomposition into
squares. -/
private theorem mul_circleAverage_inv_re_comp_mul_le {g ω : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (g z).re)
    (hω : DiffContOnCl ℂ ω (ball 0 1)) {K : ℕ}
    (hsum : ∀ z ∈ closedBall (0 : ℂ) 1, ∑ k ∈ Finset.range K, ‖ω z ^ k * (1 - ω z)‖ ^ 2 =
      (g 0).re * (g z).re⁻¹ * (1 - (‖ω z‖ ^ 2) ^ K)) {η : ℝ}
    (hη : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ω z‖ ^ 2 ≤ η) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    (g 0).re * (1 - η ^ K) * circleAverage (fun z ↦ (g (c * z)).re⁻¹) 0 1 ≤
      (1 - ‖c‖ ^ 2) + ‖c‖ ^ 2 * ((g 0).re * circleAverage (fun z ↦ (g z).re⁻¹) 0 1) := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have ha := hpos 0 h0
  have hgc : ContinuousOn (fun z ↦ (g z).re⁻¹) (closedBall 0 1) :=
    (Complex.continuous_re.comp_continuousOn hg.continuousOn_ball).inv₀ fun z hz ↦ (hpos z hz).ne'
  have hy (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ (g 0).re * (g z).re⁻¹ :=
    mul_nonneg ha.le (inv_nonneg.2 (hpos z hz).le)
  have hψ (k : ℕ) : DiffContOnCl ℂ (fun z ↦ ω z ^ k * (1 - ω z)) (ball 0 1) :=
    (show Differentiable ℂ fun w : ℂ ↦ w ^ k * (1 - w) by fun_prop).comp_diffContOnCl hω
  have hmem1 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |1|) : z ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (by simpa using hz)
  have hint {b : ℂ} (hb : ‖b‖ ≤ 1) (k : ℕ) :
      CircleIntegrable (fun z ↦ ‖ω (b * z) ^ k * (1 - ω (b * z))‖ ^ 2) 0 1 :=
    circleIntegrable_comp_mul (φ := fun z ↦ ‖ω z ^ k * (1 - ω z)‖ ^ 2)
      ((hψ k).continuousOn_ball.norm.pow 2) hb
  have hint1 (k : ℕ) := hint (b := 1) (by simp) k
  have hgint1 := circleIntegrable_comp_mul hgc (c := 1) (by simp)
  simp only [one_mul] at hint1 hgint1
  have hconst (b : ℝ) (u : ℂ → ℝ) :
      b * circleAverage u 0 1 = circleAverage (fun z ↦ b * u z) 0 1 := by
    simpa only [smul_eq_mul] using (circleAverage_fun_smul (a := b) (f := u)).symm
  have hmul (b : ℝ) {u : ℂ → ℝ} (hu : CircleIntegrable u 0 1) :
      CircleIntegrable (fun z ↦ b * u z) 0 1 := by
    simpa only [smul_eq_mul] using hu.const_fun_smul (a := b)
  have hc2 : 0 ≤ 1 - ‖c‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg c) hc)
  calc _ = circleAverage (fun z ↦ (g 0).re * (1 - η ^ K) * (g (c * z)).re⁻¹) 0 1 := hconst _ _
    _ ≤ circleAverage
        (fun z ↦ ∑ k ∈ Finset.range K, ‖ω (c * z) ^ k * (1 - ω (c * z))‖ ^ 2) 0 1 := by
      refine circleAverage_mono (hmul _ (circleIntegrable_comp_mul hgc hc))
        (.fun_sum _ fun k _ ↦ hint hc k) fun z hz ↦ ?_
      have hcz : c * z ∈ closedBall (0 : ℂ) 1 :=
        balanced_closedBall_zero.smul_mem hc (hmem1 hz)
      rw [hsum _ hcz, mul_right_comm]
      gcongr
      · exact hy _ hcz
      · exact hη _ hcz
    _ ≤ (1 - ‖c‖ ^ 2) * ∑ k ∈ Finset.range K, ‖ω 0 ^ k * (1 - ω 0)‖ ^ 2 + ‖c‖ ^ 2 *
        circleAverage (fun z ↦ ∑ k ∈ Finset.range K, ‖ω z ^ k * (1 - ω z)‖ ^ 2) 0 1 := by
      rw [circleAverage_fun_sum fun k _ ↦ hint hc k, circleAverage_fun_sum fun k _ ↦ hint1 k,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ (hψ k).circleAverage_norm_sq_comp_mul_le hc
    _ ≤ _ := by
      rw [hsum 0 h0, mul_inv_cancel₀ ha.ne', one_mul, hconst (g 0).re]
      refine add_le_add (mul_le_of_le_one_right hc2 (sub_le_self 1 (by positivity)))
        (mul_le_mul_of_nonneg_left (circleAverage_mono (.fun_sum _ fun k _ ↦ hint1 k)
          (hmul _ hgint1) fun z hz ↦ ?_) (by positivity))
      rw [hsum z (hmem1 hz)]
      exact mul_le_of_le_one_right (hy z (hmem1 hz)) (sub_le_self 1 (by positivity))

/-- **Contraction of the mean of `1 / re g` under a dilation.** Let `g` be holomorphic on the open
unit disc and continuous on its closure, with positive real part on the closed disc. For `‖c‖ ≤ 1`
the mean of `1 / re g (c z)` over the unit circle is at most the convex combination, with weight
`‖c‖ ^ 2`, of `1 / re g 0` and the mean of `1 / re g z`. -/
theorem _root_.DiffContOnCl.circleAverage_inv_re_comp_mul_le {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (g z).re) {c : ℂ}
    (hc : ‖c‖ ≤ 1) :
    circleAverage (fun z ↦ (g (c * z)).re⁻¹) 0 1 ≤
      (1 - ‖c‖ ^ 2) * (g 0).re⁻¹ + ‖c‖ ^ 2 * circleAverage (fun z ↦ (g z).re⁻¹) 0 1 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have ha := hpos 0 h0
  obtain ⟨ω, hω, hω1, hsum⟩ := exists_sum_norm_sq_eq_mul_inv_re hg hpos
  -- The factor `1 - ‖ω‖ ^ (2 K)` tends to `1` uniformly on the closed disc.
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, h0⟩ (hω.continuousOn_ball.norm.pow 2)
  have hη : ‖ω z₀‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (hω1 z₀ hz₀) two_ne_zero
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hη).const_sub 1).const_mul
    (g 0).re).mul_const (circleAverage (fun z ↦ (g (c * z)).re⁻¹) 0 1)
  have hfin := le_of_tendsto' hlim fun K ↦
    mul_circleAverage_inv_re_comp_mul_le hg hpos hω (hsum K) (fun z hz ↦ hmax hz) hc
  rw [sub_zero, mul_one, ← le_div_iff₀' ha] at hfin
  refine hfin.trans_eq ?_
  field_simp

/-- The distribution, under normalized arc length on the unit circle, of a positive continuous
function `u`. -/
private theorem exists_measure_integral_eq_circleAverage {u : ℂ → ℝ}
    (hu : ContinuousOn u (sphere 0 1)) (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < u z) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Ioi 0) →
        Integrable φ μ ∧ ∫ x, φ x ∂μ = circleAverage (fun z ↦ φ (u z)) 0 1 := by
  have hmem (t : UnitAddCircle) : (AddCircle.toCircle t : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hv : Continuous fun t : UnitAddCircle ↦ u (AddCircle.toCircle t) :=
    hu.comp_continuous (by fun_prop) hmem
  have hμ : ∀ᵐ x ∂AddCircle.haarAddCircle.map fun t : UnitAddCircle ↦ u (AddCircle.toCircle t),
      x ∈ Ioi (0 : ℝ) :=
    (ae_map_iff hv.aemeasurable measurableSet_Ioi).2 (.of_forall fun t ↦ hpos _ (hmem t))
  refine ⟨_, (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance,
    hμ.mono fun _ hx ↦ le_of_lt hx, fun φ hφ ↦ ?_⟩
  have hφm := hφ.aestronglyMeasurable (μ := AddCircle.haarAddCircle.map fun t : UnitAddCircle ↦
    u (AddCircle.toCircle t)) measurableSet_Ioi
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at hφm
  refine ⟨(integrable_map_measure hφm hv.aemeasurable).2
    ((hφ.comp_continuous hv fun t ↦ hpos _ (hmem t)).integrable_of_hasCompactSupport
      (.of_compactSpace _)), ?_⟩
  rw [integral_map hv.aemeasurable hφm]
  simpa using AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun z ↦ φ (u z)) 0 1

/-- The mixture, with weights `1 - w` and `w`, of the point mass at `a > 0` and the distribution of
a positive continuous function `u` under normalized arc length on the unit circle. -/
private theorem exists_measure_integral_eq_add_circleAverage {u : ℂ → ℝ}
    (hu : ContinuousOn u (sphere 0 1)) (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < u z) {a w : ℝ}
    (ha : 0 < a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Ioi 0) → Integrable φ ν ∧
        ∫ x, φ x ∂ν = (1 - w) * φ a + w * circleAverage (fun z ↦ φ (u z)) 0 1 := by
  obtain ⟨ν, _, hν0, hν⟩ := exists_measure_integral_eq_circleAverage hu hpos
  have hw1' : 0 ≤ 1 - w := sub_nonneg.2 hw1
  refine ⟨ENNReal.ofReal (1 - w) • Measure.dirac a + ENNReal.ofReal w • ν, ⟨?_⟩,
    ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (by simpa using ha.le) _,
      Measure.ae_smul_measure hν0 _⟩, fun φ hφ ↦ ?_⟩
  · simp [← ENNReal.ofReal_add hw1' hw0]
  have h₁ : Integrable φ (ENNReal.ofReal (1 - w) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h₂ := (hν φ hφ).1.smul_measure (c := ENNReal.ofReal w) ENNReal.ofReal_ne_top
  refine ⟨h₁.add_measure h₂, ?_⟩
  rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure, integral_dirac,
    (hν φ hφ).2, ENNReal.toReal_ofReal hw1', ENNReal.toReal_ofReal hw0, smul_eq_mul, smul_eq_mul]

/-- The mean of the real part of a dilated holomorphic function is its value at the centre. -/
private theorem circleAverage_re_comp_mul {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1)) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : circleAverage (fun z ↦ (g (c * z)).re) 0 1 = (g 0).re := by
  have hgc : DiffContOnCl ℂ (fun z ↦ g (c * z)) (ball 0 1) :=
    hg.comp (Differentiable.diffContOnCl (by fun_prop)) fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt hz
  have h := Complex.reCLM.circleAverage_comp_comm
    (circleIntegrable_comp_mul hg.continuousOn_ball hc)
  rw [DiffContOnCl.circleAverage (by simpa using hgc)] at h
  simpa [Function.comp_def] using h

/-- **Entropy contraction under a dilation.** Let `g` be holomorphic on the open unit disc and
continuous on its closure, with positive real part on the closed disc. For `‖c‖ ≤ 1` the mean of
`re g (c z) * log (re g (c z))` over the unit circle is at most the convex combination, with weight
`‖c‖ ^ 2`, of `re g 0 * log (re g 0)` and the mean of `re g z * log (re g z)`. Since `re g` and its
dilation have the same mean `re g 0`, the dilation multiplies the entropy of `re g` by at most
`‖c‖ ^ 2`. -/
theorem _root_.DiffContOnCl.circleAverage_mul_log_re_comp_mul_le {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (g z).re) {c : ℂ}
    (hc : ‖c‖ ≤ 1) :
    circleAverage (fun z ↦ (g (c * z)).re * log (g (c * z)).re) 0 1 ≤
      (1 - ‖c‖ ^ 2) * ((g 0).re * log (g 0).re) +
        ‖c‖ ^ 2 * circleAverage (fun z ↦ (g z).re * log (g z).re) 0 1 := by
  have hmem {b : ℂ} (hb : ‖b‖ ≤ 1) : MapsTo (b * ·) (sphere (0 : ℂ) 1) (closedBall 0 1) :=
    fun z hz ↦ balanced_closedBall_zero.smul_mem hb (sphere_subset_closedBall hz)
  have hgc : ContinuousOn (fun z ↦ (g z).re) (closedBall 0 1) :=
    Complex.continuous_re.comp_continuousOn hg.continuousOn_ball
  -- Compare the distribution of `re g (c z)` with a mixture of a point mass and that of `re g`.
  obtain ⟨μ, _, hμ0, hμ⟩ := exists_measure_integral_eq_circleAverage
    (u := fun z ↦ (g (c * z)).re) (hgc.comp (by fun_prop) (hmem hc)) fun z hz ↦ hpos _ (hmem hc hz)
  obtain ⟨ν, _, hν0, hν⟩ := exists_measure_integral_eq_add_circleAverage
    (hgc.mono sphere_subset_closedBall) (fun z hz ↦ hpos z (sphere_subset_closedBall hz))
    (hpos 0 (mem_closedBall_self zero_le_one)) (sq_nonneg ‖c‖) (pow_le_one₀ (norm_nonneg c) hc)
  have hsq : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Ioi 0) := by fun_prop
  have hlog : ContinuousOn (fun x : ℝ ↦ x * log x) (Ioi 0) := continuous_mul_log.continuousOn
  have key := integral_mul_log_le_integral_mul_log_of_forall_integral_inv_add_le hμ0 hν0
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 (hμ _ hsq).1)
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 (hν _ hsq).1) (by simp) ?_ fun t ht ↦ ?_
  · rwa [(hμ _ hlog).2, (hν _ hlog).2] at key
  · have hone := circleAverage_re_comp_mul hg (c := 1) (by simp)
    simp only [one_mul] at hone
    rw [(hμ (fun x ↦ x) continuousOn_id).2, (hν (fun x ↦ x) continuousOn_id).2,
      circleAverage_re_comp_mul hg hc, hone]
    ring
  · have hinv : ContinuousOn (fun x : ℝ ↦ (x + t)⁻¹) (Ioi 0) :=
      ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ (add_pos (mem_Ioi.1 hx) ht).ne'
    have hgt : DiffContOnCl ℂ (fun z ↦ g z + (t : ℂ)) (ball 0 1) := hg.add_const _
    have hpt (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : 0 < (g z + (t : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      exact add_pos (hpos z hz) ht
    have h := hgt.circleAverage_inv_re_comp_mul_le hpt hc
    simp only [Complex.add_re, Complex.ofReal_re] at h
    rw [(hμ _ hinv).2, (hν _ hinv).2]
    exact h

end TauCeti
