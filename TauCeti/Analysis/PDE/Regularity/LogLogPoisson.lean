/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Sobolev.Local.LogLogExample
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# An unbounded solution of Poisson's equation with datum in `L^{d/2}`

On the unit ball `B ⊆ ℝᵈ`, `d ≥ 3`, the function

`u(x) = log log (4 / ‖x‖) - log log 4`

vanishes on the unit sphere and tends to `∞` at the origin. Writing `r = ‖x‖` and
`L = log (4 / r) > 1`, its gradient is `∇u(x) = -x / (r² L)`, of size `1 / (r L)`, and away from the
origin

`-Δu = ((d - 2) L + 1) / (r² L²)`.

This datum `f` is positive and at most `(d - 1) / (r² L)`, so `f ^ (d / 2)` is at most a multiple of
`r⁻ᵈ L^{-d/2}`, whose radial profile `1 / (r L ^ (d / 2))` is integrable at `0` because
`d / 2 > 1`. Hence `f ∈ L^{d/2}(B)`, and so `f ∈ Lᵠ(B)` for every `q ≤ d / 2`.

The gradient field `-x / (r² L)` has its classical derivative, of size `O(r⁻²)`, as weak derivative
across the origin, because `r⁻²` is integrable in dimension `d ≥ 3` and the field is small there in
mean (`TauCeti.HasWeakFDerivOn.of_diff_singleton`); and `u` lies in `H¹(B)` with this gradient
(`TauCeti.hasWeakFDerivOn_logLogInterior`). So `u` is a weak solution of `-Δu = f`. It lies in
`H¹₀(B)` although it is unbounded, because its superlevel sets `{u ≥ k}`, `k > 0`, are closed balls
inside `B` (`TauCeti.W1p.mem_w1p0Submodule_of_forall_exists_isCompact`). Since
`d / 2 > 2d / (d + 2)`, the datum acts continuously on `H¹₀(B)` and the weak equation holds against
all of `H¹₀(B)`.

The global Hölder estimate for the Dirichlet problem with a datum in `Lᵠ`,
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`, assumes `q > d / 2`, and its
Hölder exponent is below `2 - d / q`, which tends to `0` as `q ↓ d / 2`. The example shows that the
assumption cannot be weakened to `q ≤ d / 2`: the solution is not essentially bounded near the
origin
(`TauCeti.PDE.exists_forall_memLp_and_mem_w1p0Submodule_forall_energyFormH1_eq_and_not_memLp_top`),
while a Hölder continuous function on the bounded set `B` is bounded. The pure power data
`‖x‖ ^ (-γ)`, `γ < 2`, which show that the exponent `2 - d / q` cannot be raised
(`TauCeti.PDE.exists_memLp_and_mem_w1p0Submodule_forall_energyFormH1_eq_and_not_holderOnWith`),
do not reach this case: their solutions are Hölder continuous.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.15 (global boundedness of weak solutions for data in `Lᵠ`, `q > d / 2`) and
  Theorem 8.29 (the global Hölder estimate).
* L. C. Evans, *Partial Differential Equations*, §5.6.3 (the example `log log (1 / |x|)` of an
  unbounded `W^{1,d}` function).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι]

/-! ### The gradient field and its derivative -/

/-- For `0 < r ≤ 1`, the inner logarithm `log (4 / r)` exceeds `1`. -/
private theorem one_lt_log_four_div {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 < Real.log (4 / r) := by
  rw [Real.log_div four_ne_zero hr0.ne', Real.log_four_eq]
  linarith [Real.log_nonpos hr0.le hr1, Real.log_two_gt_d9]

/-- The power `‖x‖ ^ (-2)` is `(‖x‖ ^ 2)⁻¹`. -/
private theorem norm_rpow_neg_two (x : EuclideanSpace ℝ ι) : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two]

/-- The gradient `-(log (4 / ‖x‖))⁻¹ ‖x‖⁻² x` of `log log (4 / ‖x‖)`. -/
private def logLogGradient (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (-(Real.log (4 / ‖x‖))⁻¹) • (‖x‖ ^ (-2 : ℝ) • x)

/-- The classical derivative of `TauCeti.PDE.logLogGradient` away from the origin. -/
private def logLogHessian (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (-(Real.log (4 / ‖x‖))⁻¹) • (‖x‖ ^ (-2 : ℝ) • ContinuousLinearMap.id ℝ _ +
      ((-2 * ‖x‖ ^ ((-2 : ℝ) - 2)) • innerSL ℝ x).smulRight x) +
    ((-(Real.log (4 / ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹) • innerSL ℝ x).smulRight (‖x‖ ^ (-2 : ℝ) • x)

/-- The datum `((d - 2) log (4 / ‖x‖) + 1) / (‖x‖² log (4 / ‖x‖)²)` of the example. -/
private def logLogDatum (x : EuclideanSpace ℝ ι) : ℝ :=
  ((Fintype.card ι - 2) * Real.log (4 / ‖x‖) + 1) / (‖x‖ ^ 2 * Real.log (4 / ‖x‖) ^ 2)

private theorem measurable_logLogGradient : Measurable (logLogGradient (ι := ι)) := by
  unfold logLogGradient
  fun_prop

private theorem measurable_logLogDatum : Measurable (logLogDatum (ι := ι)) := by
  unfold logLogDatum
  fun_prop

/-- On the closed unit ball, `‖∇u(x)‖ ≤ ‖x‖⁻¹`. -/
private theorem norm_logLogGradient_le {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ 1) :
    ‖logLogGradient x‖ ≤ ‖x‖ ^ (-1 : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [logLogGradient]
  have h0 := norm_pos_iff.2 hx0
  have hL := one_lt_log_four_div h0 hx
  have h : ‖x‖ ^ (-2 : ℝ) * ‖x‖ = ‖x‖ ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one h0.ne']
    norm_num
  rw [logLogGradient, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (-2 : ℝ)), norm_neg, norm_inv,
    Real.norm_of_nonneg (by linarith), h]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hL.le)

/-- Away from the origin, the classical derivative of `log log (4 / ‖x‖)` is `⟪∇u(x), ·⟫`. -/
private theorem fderiv_logLogInterior_eq {x : EuclideanSpace ℝ ι} (hx0 : x ≠ 0) (hx : ‖x‖ < 4) :
    fderiv ℝ logLogInterior x = innerSL ℝ (logLogGradient x) := by
  rw [(hasFDerivAt_logLogInterior (mem_ball_zero_iff.2 hx) hx0).fderiv,
    (hasFDerivAt_norm_of_ne hx0).fderiv]
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, logLogGradient,
    inner_smul_left, RCLike.conj_to_real, norm_rpow_neg_two]
  field_simp

/-- Away from the origin, `log (4 / ‖y‖)` has derivative `-‖x‖⁻² ⟪x, ·⟫`. -/
private theorem hasFDerivAt_log_four_div_norm {x : EuclideanSpace ℝ ι} (hx0 : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ Real.log (4 / ‖y‖))
      (0 - (‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
  refine ((hasFDerivAt_const (Real.log 4) x).sub (hasFDerivAt_log_norm_of_ne hx0))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
  simp [Real.log_div four_ne_zero (norm_ne_zero_iff.2 hy)]

/-- Away from the origin, the gradient field has derivative `TauCeti.PDE.logLogHessian`. -/
private theorem hasFDerivAt_logLogGradient {x : EuclideanSpace ℝ ι} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 4) : HasFDerivAt logLogGradient (logLogHessian x) x := by
  have hL : Real.log (4 / ‖x‖) ≠ 0 :=
    (Real.log_div_pos (norm_pos_iff.2 hx0) hx).ne'
  have hs := ((hasDerivAt_inv hL).comp_hasFDerivAt x (hasFDerivAt_log_four_div_norm hx0)).neg
  refine (hs.smul (hasFDerivAt_norm_rpow_smul_self_of_ne (-2) hx0)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [logLogHessian, Function.comp_apply, Pi.neg_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    smul_smul, zero_sub]
  congr 2
  ring

/-- Away from the origin, the divergence of the gradient field is `-f`. -/
private theorem trace_logLogHessian {x : EuclideanSpace ℝ ι} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 4) : LinearMap.trace ℝ (EuclideanSpace ℝ ι) (logLogHessian x) = -logLogDatum x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  have hL : Real.log (4 / ‖x‖) ≠ 0 := (Real.log_div_pos (norm_pos_iff.2 hx0) hx).ne'
  rw [logLogHessian, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_smul, map_smul, trace_rpow_smul_id_add_smulRight]
  simp only [LinearMap.trace_smulRight, ContinuousLinearMap.coe_smulRight, smul_eq_mul,
    ContinuousLinearMap.coe_coe, smul_apply, innerSL_apply_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_rpow_neg_two, finrank_euclideanSpace, logLogDatum]
  field_simp
  ring

/-- On the closed unit ball away from the origin, `‖D∇u(x)‖ ≤ 4 ‖x‖⁻²`. -/
private theorem norm_logLogHessian_le {x : EuclideanSpace ℝ ι} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1) :
    ‖logLogHessian x‖ ≤ 4 * ‖x‖ ^ (-2 : ℝ) := by
  have h0 := norm_pos_iff.2 hx0
  have hL := one_lt_log_four_div h0 hx
  have hL1 : (Real.log (4 / ‖x‖))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL.le
  have hL2 : (Real.log (4 / ‖x‖) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)
  have hD := norm_rpow_smul_id_add_smulRight_le (-2) x
  have hW : ‖‖x‖ ^ (-2 : ℝ) • x‖ = ‖x‖ ^ (-2 : ℝ) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hσ : ‖((-(Real.log (4 / ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹) • innerSL ℝ x)‖ =
      (Real.log (4 / ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ * ‖x‖ := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
  calc ‖logLogHessian x‖
      ≤ (Real.log (4 / ‖x‖))⁻¹ * ((1 + |(-2 : ℝ)|) * ‖x‖ ^ (-2 : ℝ)) +
          (Real.log (4 / ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ * ‖x‖ * (‖x‖ ^ (-2 : ℝ) * ‖x‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left hD (by positivity)
        · rw [ContinuousLinearMap.norm_smulRight_apply, hσ, hW]
    _ = (Real.log (4 / ‖x‖))⁻¹ * 3 * ‖x‖ ^ (-2 : ℝ) +
          (Real.log (4 / ‖x‖) ^ 2)⁻¹ * ‖x‖ ^ (-2 : ℝ) := by
        rw [norm_rpow_neg_two]
        norm_num
        field_simp
    _ ≤ 1 * 3 * ‖x‖ ^ (-2 : ℝ) + 1 * ‖x‖ ^ (-2 : ℝ) := by gcongr
    _ = 4 * ‖x‖ ^ (-2 : ℝ) := by ring

/-! ### Weak derivatives across the origin -/

/-- In dimension `d ≥ 3`, on the unit ball the gradient field has its classical derivative as weak
derivative, across the origin. -/
private theorem hasWeakFDerivOn_logLogGradient (hd : 3 ≤ Fintype.card ι) :
    HasWeakFDerivOn volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι))
      logLogGradient logLogHessian := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hd' : -(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < -2 := by
    rw [finrank_euclideanSpace]
    have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
    linarith
  have hd1 : -(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < -1 := by linarith
  have hderiv : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) 1 \ {0},
      HasFDerivAt logLogGradient (logLogHessian x) x := fun x hx ↦
    hasFDerivAt_logLogGradient hx.2 ((mem_ball_zero_iff.1 hx.1).trans (by norm_num))
  -- The derivative is measurable, as it agrees with `fderiv` off the origin, and `O(‖x‖⁻²)`.
  have hmeas : AEStronglyMeasurable (logLogHessian (ι := ι))
      (volume.restrict (ball (0 : EuclideanSpace ℝ ι) 1)) := by
    refine (measurable_fderiv ℝ (logLogGradient (ι := ι))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ ι))] with x hx hx0
    exact (hderiv x ⟨hx, hx0⟩).fderiv
  have hD : IntegrableOn (logLogHessian (ι := ι)) (ball 0 1) := by
    refine ((integrableOn_norm_rpow_ball hd').const_mul 4).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ ι))] with x hx hx0
    exact norm_logLogHessian_le hx0 (mem_ball_zero_iff.1 hx).le
  have hV : IntegrableOn (logLogGradient (ι := ι)) (ball 0 1) := by
    refine (integrableOn_norm_rpow_ball hd1).mono' measurable_logLogGradient.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact norm_logLogGradient_le (mem_ball_zero_iff.1 hx).le
  -- Off the origin the field is differentiable, and the origin is removable.
  have hpunct := hasWeakFDerivOn_of_hasFDerivAt_off_countable (μ := volume)
    (Ω := ⟨ball (0 : EuclideanSpace ℝ ι) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩)
    countable_empty (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (hD.mono_set sdiff_subset |>.locallyIntegrableOn) fun x hx ↦ hderiv x hx.1
  exact hpunct.of_diff_singleton subset_rfl hV.locallyIntegrableOn hD.locallyIntegrableOn
    (tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_mul_norm_sub_rpow (C := 1) (s := -1)
      (by linarith) 0 one_pos (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
        rw [one_mul, zero_sub, norm_neg]
        exact norm_logLogGradient_le (mem_ball_zero_iff.1 hx).le))

/-! ### The datum -/

/-- In dimension `d ≥ 3` the function `(‖x‖² log (4 / ‖x‖))⁻¹` lies in `L^{d/2}` of the unit ball:
the radial profile of its `d / 2`-th power is `(r log (4 / r) ^ (d / 2))⁻¹`. -/
private theorem memLp_inv_norm_sq_mul_log_four_div (hd : 3 ≤ Fintype.card ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ (‖x‖ ^ 2 * Real.log (4 / ‖x‖))⁻¹)
      (Fintype.card ι / 2 : ℝ≥0) (volume.restrict (ball (0 : EuclideanSpace ℝ ι) 1)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd3 : (3 : ℝ) ≤ d := by
    simp only [d]
    exact_mod_cast hd
  set p : ℝ := d / 2
  have hp1 : 1 < p := by
    simp only [p]
    linarith
  have hpr : ((Fintype.card ι / 2 : ℝ≥0) : ℝ≥0∞).toReal = p := by
    simp only [p, d, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hd0 : (Fintype.card ι / 2 : ℝ≥0) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (by omega : Fintype.card ι ≠ 0)) two_ne_zero
  rw [← integrable_norm_rpow_iff (by fun_prop) (ENNReal.coe_ne_zero.2 hd0) ENNReal.coe_ne_top, hpr]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ (EuclideanSpace ℝ ι) = m + 1 :=
    ⟨Fintype.card ι - 1, by rw [finrank_euclideanSpace]; omega⟩
  refine (integrableOn_fun_norm_addHaar volume
    (f := fun r ↦ ‖(r ^ 2 * Real.log (4 / r))⁻¹‖ ^ p)).2 ?_
  refine (integrableOn_inv_mul_log_const_div_rpow (c := 4) (by norm_num : (1 : ℝ) < 4) hp1)
    |>.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hr0 := hr.1
  have hL := one_lt_log_four_div hr0 hr.2.le
  have hdm : d = (m : ℝ) + 1 := by
    simp only [d]
    rw [← finrank_euclideanSpace (𝕜 := ℝ), hm]
    push_cast
    ring
  have hpow : (r ^ 2) ^ p = r ^ m * r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast,
      ← Real.rpow_add_one hr0.ne']
    congr 1
    simp only [p, hdm]
    push_cast
    ring
  simp only [hm, Nat.add_sub_cancel, smul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity), Real.inv_rpow (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hpow]
  field_simp

/-- In dimension `d ≥ 3` the datum lies in `L^{d/2}` of the unit ball. -/
private theorem memLp_logLogDatum (hd : 3 ≤ Fintype.card ι) :
    MemLp (logLogDatum (ι := ι)) (Fintype.card ι / 2 : ℝ≥0)
      (volume.restrict (ball (0 : EuclideanSpace ℝ ι) 1)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd3 : (3 : ℝ) ≤ d := by
    simp only [d]
    exact_mod_cast hd
  set g : EuclideanSpace ℝ ι → ℝ := fun x ↦ (‖x‖ ^ 2 * Real.log (4 / ‖x‖))⁻¹
  have hg : MemLp g (Fintype.card ι / 2 : ℝ≥0) (volume.restrict (ball 0 1)) :=
    memLp_inv_norm_sq_mul_log_four_div hd
  -- `0 ≤ f ≤ (d - 1) g` on the punctured ball.
  refine hg.of_le_mul (c := d - 1) measurable_logLogDatum.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ ι))] with x hx hx0
  have h0 := norm_pos_iff.2 hx0
  have hL := one_lt_log_four_div h0 (mem_ball_zero_iff.1 hx).le
  have hf0 : 0 ≤ logLogDatum x := by
    unfold logLogDatum
    have : 0 ≤ (d - 2) * Real.log (4 / ‖x‖) := mul_nonneg (by linarith) (by linarith)
    positivity
  rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg (by positivity)]
  unfold logLogDatum
  simp only [g]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

/-! ### The Dirichlet problem -/

/-- The superlevel sets of `log log (4 / ‖x‖) - log log 4` on the unit ball are closed balls inside
it. -/
private theorem exists_isCompact_logLogInterior_sub {k : ℝ} (hk : 0 < k) :
    ∃ K, IsCompact K ∧ K ⊆ ball (0 : EuclideanSpace ℝ ι) 1 ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) 1,
        k ≤ |logLogInterior x - Real.log (Real.log 4)| → x ∈ K := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set ρ : ℝ := 4 / Real.exp (Real.exp (k + Real.log (Real.log 4)))
  have hρ : ρ < 1 := by
    rw [div_lt_one (Real.exp_pos _), ← Real.log_lt_iff_lt_exp (by norm_num), Real.exp_add,
      Real.exp_log h4]
    exact lt_mul_left h4 (Real.one_lt_exp_iff.2 hk)
  refine ⟨closedBall 0 ρ, isCompact_closedBall 0 ρ, closedBall_subset_ball hρ, fun x hx hkx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact mem_closedBall_self (by positivity)
  have h0 := norm_pos_iff.2 hx0
  have hx1 := (mem_ball_zero_iff.1 hx).le
  have hL := one_lt_log_four_div h0 hx1
  -- On the ball `log log (4 / ‖x‖) ≥ log log 4`, so the absolute value can be dropped.
  have hmono : Real.log (Real.log 4) ≤ logLogInterior x := by
    rw [logLogInterior_def]
    refine Real.log_le_log h4 (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ h0]
    linarith
  rw [abs_of_nonneg (by linarith), le_sub_iff_add_le, logLogInterior_def,
    Real.le_log_iff_exp_le (by linarith), Real.le_log_iff_exp_le (by positivity)] at hkx
  rw [mem_closedBall_zero_iff, le_div_iff₀ (Real.exp_pos _)]
  rw [le_div_iff₀ h0] at hkx
  linarith

/-- **The weak equation.** In dimension `d ≥ 3`, an element of `H¹(B)` equal to
`log log (4 / ‖x‖)` on the unit ball `B` is a weak solution of `-Δu = f` against test functions. -/
private theorem energyFormH1_ofTestFunctionₗ_eq_of_value_ae_eq_logLogInterior [DecidableEq ι]
    (hd : 3 ≤ Fintype.card ι)
    {u : W1p volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2}
    (hu : W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ ι) 1)] logLogInterior)
    (φ : 𝓓((⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)), ℝ)) :
    energyFormH1 (fun _ ↦ 1) 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) =
      ∫ x in ball 0 1, logLogDatum x * φ x := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hd2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]
    omega
  -- The weak gradient of `log log (4 / ‖x‖)` is `∇u`, whose weak divergence is `-f`.
  have hw : HasWeakFDerivOn volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι))
      logLogInterior fun x ↦ innerSL ℝ (logLogGradient x) := by
    refine ((hasWeakFDerivOn_logLogInterior hd2).mono fun x hx ↦
      ball_subset_ball (by norm_num) hx).congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ ι))] with x hx hx0
    exact fderiv_logLogInterior_eq hx0 ((mem_ball_zero_iff.1 hx).trans (by norm_num))
  rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul hu,
    hw.integral_laplacian_smul_eq_integral_smul_trace (hasWeakFDerivOn_logLogGradient hd) φ,
    ← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [φ.zero_on_compl hx]]
  refine setIntegral_congr_ae measurableSet_ball ?_
  filter_upwards [volume.ae_ne (0 : EuclideanSpace ℝ ι)] with x hx0 hx
  rw [smul_eq_mul, trace_logLogHessian hx0 ((mem_ball_zero_iff.1 hx).trans (by norm_num))]
  ring

/-- **The critical exponent `q = d / 2` of the global Hölder estimate.** Let `B` be the unit ball of
`ℝᵈ`, `d ≥ 3`. There are a datum `f` lying in `Lᵠ(B)` for every `q ≤ d / 2` and a weak solution
`u ∈ H¹₀(B)` of the Dirichlet problem `-Δu = f` in `B`, `u = 0` on `∂B`, that is
`∫_B ∇v · ∇u = ∫_B f v` for every `v ∈ H¹₀(B)`, which is not essentially bounded on any
neighbourhood of the origin.

For `q > d / 2` the global Hölder estimate on bounded Lipschitz domains
(`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`) gives every such weak
solution a Hölder continuous, hence bounded, representative; this theorem shows that the condition
`q > d / 2` cannot be dropped, even for the Laplacian on a ball. The example is
`u(x) = log log (4 / ‖x‖) - log log 4` with
`f(x) = ((d - 2) log (4 / ‖x‖) + 1) / (‖x‖² log (4 / ‖x‖)²)`. -/
theorem exists_forall_memLp_and_mem_w1p0Submodule_forall_energyFormH1_eq_and_not_memLp_top
    [DecidableEq ι] (hd : 3 ≤ Fintype.card ι) :
    ∃ f : EuclideanSpace ℝ ι → ℝ, (∀ q : ℝ≥0∞, q ≤ Fintype.card ι / 2 →
        MemLp f q (volume.restrict (ball 0 1))) ∧
      ∃ u : W1p volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2,
        u ∈ w1p0Submodule volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2 ∧
        (∀ v : W1p0 volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2,
          energyFormH1 (fun _ ↦ 1) 0 0 u
              (v : W1p volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2) =
            ∫ x in ball 0 1, f x *
              W1p.value (v : W1p volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2)
                x) ∧
        ∀ s ∈ 𝓝 (0 : EuclideanSpace ℝ ι), ¬ MemLp (W1p.value u) ∞ (volume.restrict s) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set Ω : Opens (EuclideanSpace ℝ ι) := ⟨ball 0 1, isOpen_ball⟩
  have hd2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]
    omega
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hf := memLp_logLogDatum hd
  have hcoe : ((Fintype.card ι / 2 : ℝ≥0) : ℝ≥0∞) = Fintype.card ι / 2 := by
    rw [ENNReal.coe_div two_ne_zero]
    simp
  refine ⟨logLogDatum, fun q hq ↦ hf.mono_exponent (hcoe ▸ hq), ?_⟩
  -- `log log (4 / ‖x‖)` is the value of an element of `H¹(B)`.
  obtain ⟨u₀, hu₀, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (Omega := Ω) (p := 2)
    (memLp_logLogInterior (μ := volume) (by norm_num : (1 : ℝ) < 4) ENNReal.ofNat_ne_top)
    (memLp_fderiv_logLogInterior (by norm_num) hd2 (by exact_mod_cast hd2))
    ((hasWeakFDerivOn_logLogInterior hd2).mono fun x hx ↦ ball_subset_ball (by norm_num) hx)
  set c : ℝ := Real.log (Real.log 4)
  set g : EuclideanSpace ℝ ι → ℝ := fun x ↦ logLogInterior x - c
  have hu : W1p.value (u₀ + W1p.const (-c)) =ᵐ[volume.restrict Ω] g := by
    filter_upwards [W1p.value_add_const_ae u₀ (-c), hu₀] with x h₁ h₂
    rw [h₁, h₂, ← sub_eq_add_neg]
  refine ⟨u₀ + W1p.const (-c), W1p.mem_w1p0Submodule_of_forall_exists_isCompact
    ENNReal.ofNat_ne_top measure_ball_lt_top.ne (fun k hk ↦ exists_isCompact_logLogInterior_sub hk)
    hu, ?_, fun s hs hmem ↦ ?_⟩
  · -- The weak equation against test functions extends to `H¹₀(B)`, the datum being in
    -- `L^{d/2}(B)` with `d / 2 > 2d / (d + 2)`.
    have hd3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
    refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction_of_memLp
      (memLp_energyIntegrand_const_zero_zero 1) measure_ball_lt_top.ne (r := Fintype.card ι / 2)
      ?_ ?_ hf _).2 fun φ ↦ ?_
    · rw [← NNReal.coe_lt_coe]
      push_cast
      linarith
    · push_cast
      nlinarith
    rw [energyFormH1_add_const_left]
    exact energyFormH1_ofTestFunctionₗ_eq_of_value_ae_eq_logLogInterior hd hu₀ φ
  -- Near the origin the value of `u` is `log log (4 / ‖x‖) - log log 4`, which tends to `∞`.
  have hs' : s ∩ ball 0 1 ∈ 𝓝 (0 : EuclideanSpace ℝ ι) := inter_mem hs (ball_mem_nhds 0 one_pos)
  have htend : Tendsto (fun x ↦ ‖g x‖) (𝓝[≠] (0 : EuclideanSpace ℝ ι)) atTop :=
    tendsto_norm_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-c) tendsto_logLogInterior)
  exact not_memLp_top_of_tendsto_norm_nhdsNE_atTop hs' htend
    ((hmem.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).ae_eq
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hu))

end PDE

end TauCeti
