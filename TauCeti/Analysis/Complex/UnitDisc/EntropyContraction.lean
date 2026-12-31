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
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Calculus.DiffContOnCl
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra
import TauCeti.Analysis.Complex.MeanValue
import TauCeti.Analysis.Polynomial.Fourier
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.Entropy.Resolvent
import TauCeti.MeasureTheory.Measure.AtomMixture

/-!
# Entropy contraction under dilations of the unit disc

Let `h` be a nonnegative harmonic function on the unit disc, the real part of a function `g` that is
holomorphic on the open disc and continuous on its closure. For `‖c‖ ≤ 1` the dilation
`z ↦ h (c z)` has the same mean `h 0` over the unit circle as `h`, and its entropy is smaller by
the factor `‖c‖ ^ 2`:

`⨍ h (c z) log h (c z) - h 0 log h 0 ≤ ‖c‖ ^ 2 * (⨍ h log h - h 0 log h 0)`

(`DiffContOnCl.circleAverage_mul_log_re_comp_mul_le`). The factor is the square of the norm of the
dilation on the functions of mean zero in `L²`, so the entropy contracts at the same rate as the
variance.

The proof transfers the `L²` estimate
(`DiffContOnCl.circleAverage_norm_sq_comp_mul_le`) to the entropy in two steps. For strictly
positive `h`, the function `ω = (g - g 0) / (g + conj (g 0))` maps the disc to itself
and vanishes at `0`, and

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
  have hne (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : g z + conj (g 0) ≠ 0 :=
    add_conj_ne_zero_of_re_nonneg (hpos z hz).le ha
  refine ⟨fun z ↦ (g z - g 0) / (g z + conj (g 0)), ?_,
    fun z hz ↦ norm_sub_div_add_conj_lt_one (hpos z hz) ha, fun K z hz ↦ ?_⟩
  · simpa only [div_eq_mul_inv, smul_eq_mul, Pi.inv_apply] using
      (hg.sub_const (g 0)).smul ((hg.add_const (conj (g 0))).inv
        fun z hz ↦ hne z (closure_ball_subset_closedBall hz))
  · have h := sq_norm_one_sub_sub_div_add_conj_mul_re (hne z hz)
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
    ContinuousOn.circleIntegrable_comp_mul (f := fun z ↦ ‖ω z ^ k * (1 - ω z)‖ ^ 2)
      (by rw [abs_one]; exact (hψ k).continuousOn_ball.norm.pow 2) hb
  have hint1 (k : ℕ) := hint (b := 1) (by simp) k
  have hgint {b : ℂ} (hb : ‖b‖ ≤ 1) : CircleIntegrable (fun z ↦ (g (b * z)).re⁻¹) 0 1 :=
    ContinuousOn.circleIntegrable_comp_mul (f := fun z ↦ (g z).re⁻¹) (by rwa [abs_one]) hb
  have hgint1 := hgint (b := 1) (by simp)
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
      refine circleAverage_mono (hmul _ (hgint hc))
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

/-- The contraction of the mean of `1 / (re g + t)` for `re g ≥ 0` and `t > 0`. -/
private theorem circleAverage_inv_re_add_comp_mul_le {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (g z).re) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    circleAverage (fun z ↦ ((g (c * z)).re + t)⁻¹) 0 1 ≤ (1 - ‖c‖ ^ 2) * ((g 0).re + t)⁻¹ +
      ‖c‖ ^ 2 * circleAverage (fun z ↦ ((g z).re + t)⁻¹) 0 1 := by
  have hgt : DiffContOnCl ℂ (fun z ↦ g z + (t : ℂ)) (ball 0 1) := hg.add_const _
  simpa only [Complex.add_re, Complex.ofReal_re] using hgt.circleAverage_inv_re_comp_mul_le
    (fun z hz ↦ by simpa using add_pos_of_nonneg_of_pos (hpos z hz) ht) hc

/-- The distribution `μ` of `re g (b z)`, for `re g ≥ 0`, under normalized arc length on the unit
circle: it is a probability measure on `[0, ∞)`, and it integrates continuous functions on
`[0, ∞)` to circle averages. -/
private theorem integral_map_re_comp_mul_toCircle {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (g z).re) {b : ℂ} (hb : ‖b‖ ≤ 1) {μ : Measure ℝ}
    (hμ : μ = AddCircle.haarAddCircle.map fun t : UnitAddCircle ↦
      (g (b * ((1 : ℝ) * AddCircle.toCircle t + 0))).re) :
    IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧ ∀ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) →
      Integrable φ μ ∧ ∫ x, φ x ∂μ = circleAverage (fun z ↦ φ (g (b * z)).re) 0 1 := by
  subst hμ
  have hmem {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |1|) : b * z ∈ closedBall (0 : ℂ) 1 :=
    balanced_closedBall_zero.smul_mem hb (sphere_subset_closedBall (by simpa using hz))
  have hu : ContinuousOn (fun z ↦ (g (b * z)).re) (sphere 0 |1|) :=
    Complex.continuous_re.comp_continuousOn (hg.continuousOn_ball.comp (by fun_prop) fun _ ↦ hmem)
  have hv : AEMeasurable (fun t : UnitAddCircle ↦
      (g (b * ((1 : ℝ) * AddCircle.toCircle t + 0))).re) AddCircle.haarAddCircle :=
    (hu.comp_continuous (by fun_prop) fun t ↦ by simp).aemeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hv).2 inferInstance,
    (ae_map_iff hv measurableSet_Ici).2 (.of_forall fun t ↦ hpos _ (hmem (by simp))),
    fun φ hφ ↦ ?_⟩
  have hint := AddCircle.integrable_map_haarAddCircle_comp_toCircle_of_continuousOn (T := 1) hu
    (hφ.mono (image_subset_iff.2 fun z hz ↦ hpos _ (hmem hz)))
  exact ⟨hint, AddCircle.integral_map_haarAddCircle_comp_toCircle
    (u := fun z ↦ (g (b * z)).re) hv hint.aestronglyMeasurable⟩

/-- **Entropy contraction under a dilation.** Let `g` be holomorphic on the open unit disc and
continuous on its closure, with nonnegative real part on the closed disc. For `‖c‖ ≤ 1` the mean of
`re g (c z) * log (re g (c z))` over the unit circle is at most the convex combination, with weight
`‖c‖ ^ 2`, of `re g 0 * log (re g 0)` and the mean of `re g z * log (re g z)`. Since `re g` and its
dilation have the same mean `re g 0` by `DiffContOnCl.circleAverage_re_comp_mul`, the dilation
multiplies the entropy of `re g` by at most `‖c‖ ^ 2`. -/
theorem _root_.DiffContOnCl.circleAverage_mul_log_re_comp_mul_le {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (g z).re) {c : ℂ}
    (hc : ‖c‖ ≤ 1) :
    circleAverage (fun z ↦ (g (c * z)).re * log (g (c * z)).re) 0 1 ≤
      (1 - ‖c‖ ^ 2) * ((g 0).re * log (g 0).re) +
        ‖c‖ ^ 2 * circleAverage (fun z ↦ (g z).re * log (g z).re) 0 1 := by
  -- Compare the distribution `μ` of `re g (c z)` with the mixture `ν` of the point mass at `re g 0`
  -- and the distribution of `re g`.
  obtain ⟨_, hμ0, hμ⟩ := integral_map_re_comp_mul_toCircle hg hpos hc rfl
  obtain ⟨_, hρ0, hρ⟩ := integral_map_re_comp_mul_toCircle hg hpos (b := 1) (by simp) rfl
  set μ := AddCircle.haarAddCircle.map fun t : UnitAddCircle ↦
    (g (c * ((1 : ℝ) * AddCircle.toCircle t + 0))).re
  set ρ := AddCircle.haarAddCircle.map fun t : UnitAddCircle ↦
    (g (1 * ((1 : ℝ) * AddCircle.toCircle t + 0))).re
  let ν := ρ.atomMixture (g 0).re ⟨1 - ‖c‖ ^ 2, sub_nonneg.2 (pow_le_one₀ (norm_nonneg c) hc),
    sub_le_self 1 (sq_nonneg _)⟩
  have hν0 : ∀ᵐ x ∂ν, 0 ≤ x := by
    simp only [ν, Measure.atomMixture_def]
    exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure
      (by simpa using hpos 0 (mem_closedBall_self zero_le_one)) _, Measure.ae_smul_measure hρ0 _⟩
  have hν {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) : ∫ x, φ x ∂ν =
      (1 - ‖c‖ ^ 2) * φ (g 0).re + ‖c‖ ^ 2 * circleAverage (fun z ↦ φ (g z).re) 0 1 := by
    rw [Measure.integral_atomMixture _ _ _ _ (hρ φ hφ).1, (hρ φ hφ).2]
    simp only [sub_sub_cancel, smul_eq_mul, one_mul]
  have hlog : ContinuousOn (fun x : ℝ ↦ x * log x) (Ici 0) := continuous_mul_log.continuousOn
  have key := integral_mul_log_le_integral_mul_log_of_forall_integral_inv_add_le hμ0 hν0
    (hμ _ hlog).1 (Integrable.atomMixture (hρ _ hlog).1 _ _) (by simp) ?_ fun t ht ↦ ?_
  · rwa [(hμ _ hlog).2, hν hlog] at key
  · have hg' : DiffContOnCl ℂ g (ball 0 |(1 : ℝ)|) := by simpa using hg
    have hone := hg'.circleAverage_re_comp_mul (c := 1) (by simp)
    simp only [one_mul] at hone
    rw [(hμ (fun x ↦ x) continuousOn_id).2, hν (φ := fun x ↦ x) continuousOn_id,
      hg'.circleAverage_re_comp_mul hc, hone]
    ring
  · have hinv : ContinuousOn (fun x : ℝ ↦ (x + t)⁻¹) (Ici 0) :=
      ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ (add_pos_of_nonneg_of_pos (mem_Ici.1 hx) ht).ne'
    rw [(hμ _ hinv).2, hν hinv]
    exact circleAverage_inv_re_add_comp_mul_le hg hpos hc ht

end TauCeti
