/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kato.Operator
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Davies–Gaffney off-diagonal estimates for complex divergence-form operators

This file proves the Davies–Gaffney off-diagonal exponential decay estimates for the scaled
resolvent `(1 + t² L)⁻¹`, its gradient `t ∇(1 + t² L)⁻¹`, the divergence resolvent
`(1 + t² L)⁻¹ (t div)`, its gradient `t ∇(1 + t² L)⁻¹ (t div)`, and the Kato reduction
operator `θ_t = -(1 + t² L)⁻¹ (t div A)`.

For measurable sets `E, F ⊆ ℝ^ι` separated by distance `d ≥ 0`, `t > 0`, and
`c = √λ / (4 Λ)`:

* `TauCeti.PDE.setIntegral_norm_sq_scaledResolvent_le`:
  `∫_E ‖(1 + t² L)⁻¹ f‖² ≤ 2 exp(-2 c d / t) ∫_F ‖f‖²` for `f` supported a.e. in `F`.
* `TauCeti.PDE.setIntegral_norm_sq_gradient_scaledResolventW12_le`:
  `t² ∫_E ‖∇(1 + t² L)⁻¹ f‖² ≤ (2 / λ) exp(-2 c d / t) ∫_F ‖f‖²`.
* `TauCeti.PDE.setIntegral_norm_sq_divResolvent_le`:
  `∫_E ‖(1 + t² L)⁻¹ (t div G)‖² ≤ (4 / λ) exp(-2 c d / t) ∫_F ‖G‖²` for `G` supported a.e.
  in `F`.
* `TauCeti.PDE.setIntegral_norm_sq_gradient_divResolventW12_le`:
  `t² ∫_E ‖∇(1 + t² L)⁻¹ (t div G)‖² ≤ (4 / λ²) exp(-2 c d / t) ∫_F ‖G‖²`.
* `TauCeti.PDE.setIntegral_norm_sq_thetaOp_le`:
  `∫_E ‖θ_t G‖² ≤ (4 Λ² / λ) exp(-2 c d / t) ∫_F ‖G‖²`.

The proof follows Davies' exponential conjugation method: approximate the bounded `1`-Lipschitz
distance function `min(dist(·, F), d)` by a smooth mollification `φ_ε` with
`‖_root_.gradient φ_ε‖ ≤ 1`
(using `LipschitzWith.norm_fderiv_normed_convolution_apply_le`), test the variational equation
against `e^{2 α φ_ε} u` via `ComplexW12.contDiffSMulL`, optimize `α = √λ / (4 Λ t)`, and let
`ε → 0⁺`.

## References

* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato
  square root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. 156 (2002),
  633–654.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ENNReal InnerProductSpace Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

/-- The Davies–Gaffney exponential decay rate `c = √λ / (4 Λ)`. -/
def daviesGaffneyRate (lam Lam : ℝ) : ℝ :=
  Real.sqrt lam / (4 * Lam)

/-- Definitional formula for `daviesGaffneyRate`. -/
theorem daviesGaffneyRate_def (lam Lam : ℝ) :
    daviesGaffneyRate lam Lam = Real.sqrt lam / (4 * Lam) :=
  (rfl)

/-- Positivity of the Davies–Gaffney decay rate `c = √λ / (4 Λ)`. -/
theorem daviesGaffneyRate_pos {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) :
    0 < daviesGaffneyRate lam Lam :=
  div_pos (Real.sqrt_pos.mpr hlam) (by positivity)

/-! ### Smooth approximation of the truncated distance function -/

section SmoothCutoff

/-- The truncated distance function `x ↦ min(infDist x F, d)` is `1`-Lipschitz. -/
private theorem lipschitzWith_min_infDist (F : Set (EuclideanSpace ℝ ι)) (d : ℝ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ ι => min (Metric.infDist x F) d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |Metric.infDist x F - Metric.infDist y F| ≤ dist x y := by
    simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F).dist_le_mul x y
  have h2 : |min (Metric.infDist x F) d - min (Metric.infDist y F) d| ≤
      |Metric.infDist x F - Metric.infDist y F| := by
    rcases le_total (Metric.infDist x F) d with hx | hx <;>
      rcases le_total (Metric.infDist y F) d with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy, sub_self, abs_zero, abs_nonneg, le_rfl]
    all_goals rw [abs_le]; constructor <;>
      linarith [le_abs_self (Metric.infDist x F - Metric.infDist y F),
        neg_le_abs (Metric.infDist x F - Metric.infDist y F)]
  exact h2.trans h1

/-- Pointwise deviation of a bump mollification of a `1`-Lipschitz function is at most `rOut`. -/
private theorem abs_normed_convolution_sub_le {φ₀ : EuclideanSpace ℝ ι → ℝ}
    (hlip : LipschitzWith 1 φ₀) (ρ : ContDiffBump (0 : EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    |(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₀) x - φ₀ x| ≤ ρ.rOut := by
  have hcont : Continuous (fun t => ρ.normed volume t * (φ₀ (x - t) - φ₀ x)) :=
    ρ.continuous_normed.mul ((hlip.continuous.comp (continuous_const.sub continuous_id)).sub
      continuous_const)
  have hint : Integrable (fun t => ρ.normed volume t * (φ₀ (x - t) - φ₀ x)) volume :=
    hcont.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_right
  have heq : (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₀) x - φ₀ x =
      ∫ t, ρ.normed volume t * (φ₀ (x - t) - φ₀ x) := by
    have hmul : Integrable (fun t => ρ.normed volume t * φ₀ (x - t)) volume :=
      (ρ.continuous_normed.mul (hlip.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ρ.hasCompactSupport_normed.mul_right
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hφx : φ₀ x = ∫ t, ρ.normed volume t * φ₀ x := by
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    nth_rw 1 [hφx]
    rw [← integral_sub hmul (ρ.integrable_normed.mul_const (φ₀ x))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    ring
  rw [heq]
  calc |∫ t, ρ.normed volume t * (φ₀ (x - t) - φ₀ x)|
      ≤ ∫ t, |ρ.normed volume t * (φ₀ (x - t) - φ₀ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, ρ.normed volume t * ρ.rOut := by
        refine integral_mono hint.abs (ρ.integrable_normed.mul_const ρ.rOut) fun t => ?_
        rw [abs_mul, abs_of_nonneg (ρ.nonneg_normed t)]
        by_cases ht : ρ.normed volume t = 0
        · simp [ht]
        · have hmem : t ∈ ball (0 : EuclideanSpace ℝ ι) ρ.rOut :=
            ρ.support_normed_eq.subset (Function.mem_support.mpr ht)
          have hnorm_t : ‖t‖ < ρ.rOut := by simpa [mem_ball_zero_iff] using hmem
          have hdiff : |φ₀ (x - t) - φ₀ x| ≤ ‖t‖ := by
            have h := hlip.dist_le_mul (x - t) x
            have hd : dist (x - t) x = ‖t‖ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            simpa [Real.dist_eq, hd] using h
          exact mul_le_mul_of_nonneg_left (hdiff.trans hnorm_t.le) (ρ.nonneg_normed t)
    _ = (∫ t, ρ.normed volume t) * ρ.rOut := integral_mul_const _ _
    _ = ρ.rOut := by rw [ρ.integral_normed, one_mul]

/-- Smooth `1`-Lipschitz approximation of `min(dist(·, F), d)`: for any `E, F ⊆ ℝ^ι` with
`F` nonempty, `∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y`, and `ε > 0`, there is a smooth function `φ`
satisfying `0 ≤ φ ≤ d`, `‖_root_.gradient φ‖ ≤ 1`, `φ ≤ ε` on `F`, and `d - ε ≤ φ` on `E`. -/
private theorem exists_smooth_dist_cutoff {E F : Set (EuclideanSpace ℝ ι)} (hF : F.Nonempty)
    {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y) :
    ∃ φ : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x ≤ d) ∧
      (∀ x, ‖_root_.gradient φ x‖ ≤ 1) ∧
      (∀ x ∈ F, φ x ≤ ε) ∧
      (∀ x ∈ E, d - ε ≤ φ x) := by
  let φ₀ : EuclideanSpace ℝ ι → ℝ := fun x => min (Metric.infDist x F) d
  have hlip : LipschitzWith 1 φ₀ := lipschitzWith_min_infDist F d
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let φ : EuclideanSpace ℝ ι → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₀
  have hloc : LocallyIntegrable φ₀ volume := hlip.continuous.locallyIntegrable
  have hint_mul : ∀ x, Integrable (fun t => ρ.normed volume t * φ₀ (x - t)) volume := fun x =>
    (ρ.continuous_normed.mul (hlip.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ρ.hasCompactSupport_normed.mul_right
  refine ⟨φ, HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ρ.hasCompactSupport_normed ρ.contDiff_normed hloc, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [φ, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact integral_nonneg fun t => mul_nonneg (ρ.nonneg_normed t) (le_min Metric.infDist_nonneg hd)
  · intro x
    simp only [φ, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    calc ∫ t, ρ.normed volume t * φ₀ (x - t)
        ≤ ∫ t, ρ.normed volume t * d :=
          integral_mono (hint_mul x) (ρ.integrable_normed.mul_const d) fun t =>
            mul_le_mul_of_nonneg_left (min_le_right _ _) (ρ.nonneg_normed t)
      _ = d := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  · intro x
    rw [gradient, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa [φ] using hlip.norm_fderiv_normed_convolution_apply_le ρ x v
  · intro x hxF
    have h0 : φ₀ x = 0 := by simp [φ₀, Metric.infDist_zero_of_mem hxF, hd]
    have hdev := abs_normed_convolution_sub_le hlip ρ x
    rw [h0, sub_zero] at hdev
    exact (le_abs_self _).trans hdev
  · intro x hxE
    have hd' : φ₀ x = d := min_eq_right ((Metric.le_infDist hF).mpr fun y hy => hdist x hxE y hy)
    have hdev := abs_normed_convolution_sub_le hlip ρ x
    rw [hd'] at hdev
    linarith [(abs_le.mp hdev).1]

end SmoothCutoff

/-! ### Exponentially weighted energy inequalities -/

section WeightedEnergy

variable [DecidableEq ι] {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

omit [DecidableEq ι] in
/-- Smoothness and bounds for `ψ x = exp(2 α φ x)` when `φ` is smooth, bounded, with
`‖_root_.gradient φ‖ ≤ 1`. -/
private theorem exp_two_mul_smooth_bounds {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {M α : ℝ} (hα : 0 ≤ α) (hφ_le : ∀ x, φ x ≤ M) (hgradφ : ∀ x, ‖_root_.gradient φ x‖ ≤ 1) :
    let ψ : EuclideanSpace ℝ ι → ℝ := fun x => Real.exp (2 * α * φ x)
    let B : ℝ := max 1 (2 * α) * Real.exp (2 * α * M)
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ 0 ≤ B ∧
      (∀ x, |ψ x| ≤ B) ∧ (∀ x, ‖_root_.gradient ψ x‖ ≤ B) ∧
      (∀ x, _root_.gradient ψ x = (2 * α * ψ x) • _root_.gradient φ x) := by
  intro ψ B
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_const.mul hφ).exp
  have hB : 0 ≤ B := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.exp_nonneg _)
  have hgrad : ∀ x, _root_.gradient ψ x = (2 * α * ψ x) • _root_.gradient φ x := by
    intro x
    have hdiff : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    have hfd : HasFDerivAt ψ ((2 * α * ψ x) • fderiv ℝ φ x) x := by
      have h1 : HasFDerivAt (fun y => 2 * α * φ y) ((2 * α) • fderiv ℝ φ x) x :=
        hdiff.hasFDerivAt.const_mul (2 * α)
      simpa [ψ, smul_smul, mul_comm, mul_left_comm, mul_assoc] using h1.exp
    rw [gradient, hfd.fderiv, map_smul, gradient]
  refine ⟨hψ, hB, ?_, ?_, hgrad⟩
  · intro x
    rw [abs_of_pos (Real.exp_pos _)]
    calc Real.exp (2 * α * φ x)
        ≤ Real.exp (2 * α * M) := Real.exp_le_exp.mpr (by nlinarith [hφ_le x])
      _ = 1 * Real.exp (2 * α * M) := (one_mul _).symm
      _ ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · intro x
    rw [hgrad x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc 2 * α * Real.exp (2 * α * φ x) * ‖_root_.gradient φ x‖
        ≤ 2 * α * Real.exp (2 * α * φ x) * 1 :=
          mul_le_mul_of_nonneg_left (hgradφ x) (by positivity)
      _ = 2 * α * Real.exp (2 * α * φ x) := mul_one _
      _ ≤ 2 * α * Real.exp (2 * α * M) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hφ_le x])) (by positivity)
      _ ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

omit [DecidableEq ι] in
/-- Integrability of `exp(2 α φ x) * ‖g x‖²` for `g ∈ L²` and bounded continuous `φ`. -/
private theorem integrable_exp_mul_norm_sq {F : Type*} [NormedAddCommGroup F]
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Continuous φ) {M α : ℝ} (hα : 0 ≤ α)
    (hφ_le : ∀ x, φ x ≤ M) (g : Lp F 2 (wholeSpaceMeasure ι)) :
    Integrable (fun x => Real.exp (2 * α * φ x) * ‖g x‖ ^ 2) (wholeSpaceMeasure ι) := by
  refine (((Lp.memLp g).norm.integrable_sq).const_mul (Real.exp (2 * α * M))).mono'
    (((Real.continuous_exp.comp (continuous_const.mul hφ)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable g).norm.pow 2)))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hφ_le x])) (sq_nonneg _)

/-- Real part of `scaledForm hA t u v` written as a single integral. -/
private theorem re_scaledForm_eq_integral (hA : IsUniformlyEllipticComplex A lam Lam) (t : ℝ)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    (scaledForm hA t u v).re =
      ∫ x, (t ^ 2 *
          (⟪hA.mulLpL (ComplexW12.gradient u) x, ComplexW12.gradient v x⟫_ℂ).re +
        (⟪ComplexW12.value u x, ComplexW12.value v x⟫_ℂ).re) ∂wholeSpaceMeasure ι := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (ComplexW12.value u) (ComplexW12.value v)
  have h2 := L2.integrable_inner (𝕜 := ℂ) (hA.mulLpL
      (ComplexW12.gradient u)) (ComplexW12.gradient v)
  have hsq : ((t ^ 2 : ℂ) * katoForm hA u v).re = t ^ 2 * (katoForm hA u v).re := by
    have ht : (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [ht, Complex.re_ofReal_mul]
  rw [scaledForm_apply, Complex.add_re, hsq, katoForm_apply, L2.inner_def, L2.inner_def,
    ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h2,
    ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h1,
    ← integral_const_mul, ← integral_add ((Complex.reCLM.integrable_comp h2).const_mul _)
      (Complex.reCLM.integrable_comp h1)]
  rfl

omit [DecidableEq ι] in
/-- Norm bound on the weight-gradient perturbation `ux • ofRealEuclideanCLM ((2 α ψ) • g)`
when `‖g‖ ≤ 1`. -/
private theorem norm_smul_ofRealEuclideanCLM_le {α ψ : ℝ} (hα : 0 ≤ α) (hψ : 0 < ψ)
    {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1) (ux : ℂ) :
    ‖ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)‖ ≤ 2 * α * ψ * ‖ux‖ := by
  have hofR : ‖ofRealEuclideanCLM ι g‖ ≤ 1 := by
    have hsq : ‖ofRealEuclideanCLM ι g‖ ^ 2 = ‖g‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, ofRealEuclideanCLM_apply]
    have heq : ‖ofRealEuclideanCLM ι g‖ = ‖g‖ := by
      nlinarith [norm_nonneg (ofRealEuclideanCLM ι g), norm_nonneg g]
    rw [heq]; exact hg
  rw [norm_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖ux‖ * (2 * α * ψ * ‖ofRealEuclideanCLM ι g‖)
      ≤ ‖ux‖ * (2 * α * ψ * 1) := by gcongr
    _ = 2 * α * ψ * ‖ux‖ := by ring

/-- Pointwise lower bound on `Re ⟪A gu, ψ gu + ux • (2 α ψ ∇φ)⟫`. -/
private theorem pointwise_weighted_kato_bound {M : Matrix ι ι ℂ} {lam Lam α ψ : ℝ}
    (hψ : 0 < ψ) (hα : 0 ≤ α) (hLam : 0 < Lam)
    (hacc : ∀ ξ : EuclideanSpace ℂ ι, lam * ‖ξ‖ ^ 2 ≤ (⟪Matrix.toEuclideanLin M ξ, ξ⟫_ℂ).re)
    (hbdd : ∀ ξ ζ : EuclideanSpace ℂ ι, ‖⟪Matrix.toEuclideanLin M ξ, ζ⟫_ℂ‖ ≤ Lam * ‖ξ‖ * ‖ζ‖)
    {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1) (gu : EuclideanSpace ℂ ι) (ux : ℂ) :
    lam * ψ * ‖gu‖ ^ 2 - 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
      (⟪Matrix.toEuclideanLin M gu,
        (ψ : ℂ) • gu + ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)⟫_ℂ).re := by
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hterm1 : lam * ψ * ‖gu‖ ^ 2 ≤ ψ * (⟪Matrix.toEuclideanLin M gu, gu⟫_ℂ).re := by
    have := mul_le_mul_of_nonneg_left (hacc gu) hψ.le
    linarith
  have hnorm_vec := norm_smul_ofRealEuclideanCLM_le hα hψ hg ux
  have hterm2 : -(2 * α * Lam * ψ * ‖gu‖ * ‖ux‖) ≤
      (⟪Matrix.toEuclideanLin M gu, ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)⟫_ℂ).re := by
    have hb := hbdd gu (ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g))
    have hle : ‖⟪Matrix.toEuclideanLin M gu,
        ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)⟫_ℂ‖ ≤ 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ := by
      calc _ ≤ Lam * ‖gu‖ * ‖ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)‖ := hb
        _ ≤ Lam * ‖gu‖ * (2 * α * ψ * ‖ux‖) := by gcongr
        _ = 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ := by ring
    linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hle)).1]
  linarith

/-- AM-GM bound for the cross term with `α * t = √λ / (4 Λ)`:
`2 α Λ t² ‖gu‖ ‖ux‖ ≤ (λ / 4) t² ‖gu‖² + (1 / 4) ‖ux‖²`. -/
private theorem cross_term_am_gm {lam Lam t a b : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (ht : 0 < t) :
    2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b ≤
      (lam / 4) * t ^ 2 * a ^ 2 + (1 / 4) * b ^ 2 := by
  have hmul : 2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b =
      (Real.sqrt lam / 2) * t * a * b := by
    simp only [daviesGaffneyRate]
    field_simp [hLam.ne', ht.ne']
    ring
  rw [hmul]
  have hsq : 0 ≤ ((Real.sqrt lam / 2) * t * a - (1 / 2) * b) ^ 2 := sq_nonneg _
  have hexp : ((Real.sqrt lam / 2) * t * a - (1 / 2) * b) ^ 2 =
      (lam / 4) * t ^ 2 * a ^ 2 + (1 / 4) * b ^ 2 - (Real.sqrt lam / 2) * t * a * b := by
    ring_nf
    rw [Real.sq_sqrt hlam.le]
    ring
  linarith

/-- Weighted coercivity lower bound on `Re (scaledForm hA t u (e^{2 α φ} u))` for any
`u ∈ W^{1,2}(ℝ^ι; ℂ)` and smooth bounded-above `1`-Lipschitz weight `φ`. -/
private theorem weighted_scaledForm_lower_bound (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {M : ℝ}
    (hφ_le : ∀ x, φ x ≤ M) (hgradφ : ∀ x, ‖_root_.gradient φ x‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x)))
    (hψb : ∀ x, |Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x)| ≤ B)
    (hgradψb : ∀ x, ‖_root_.gradient
      (fun y => Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x‖ ≤ B)
    (hgradψ : ∀ x, _root_.gradient
      (fun y => Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x =
      (2 * (daviesGaffneyRate lam Lam / t) *
        Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x)) • _root_.gradient φ x) :
    let α := daviesGaffneyRate lam Lam / t
    let ψ : EuclideanSpace ℝ ι → ℝ := fun x => Real.exp (2 * α * φ x)
    let v := ComplexW12.contDiffSMulL ψ hψ hB (fun x _ => hψb x) (fun x _ => hgradψb x) u
    (3 / 4) * ∫ x, ψ x * ‖ComplexW12.value u x‖ ^ 2 ∂wholeSpaceMeasure ι +
      (3 * lam / 4) * t ^ 2 *
        ∫ x, ψ x * ‖ComplexW12.gradient u x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      (scaledForm hA t u v).re := by
  intro α ψ v
  have hα : 0 ≤ α := (div_pos (daviesGaffneyRate_pos hA.lam_pos hA.Lam_pos) ht).le
  have h1 := L2.integrable_inner (𝕜 := ℂ) (ComplexW12.value u) (ComplexW12.value v)
  have h2 := L2.integrable_inner (𝕜 := ℂ) (hA.mulLpL
      (ComplexW12.gradient u)) (ComplexW12.gradient v)
  -- Pointwise lower bound from ellipticity and cross-term AM-GM.
  have hpt : ∀ᵐ x ∂wholeSpaceMeasure ι,
      (3 / 4) * (ψ x * ‖ComplexW12.value u x‖ ^ 2) +
        (3 * lam / 4) * t ^ 2 * (ψ x * ‖ComplexW12.gradient u x‖ ^ 2) ≤
      t ^ 2 * (⟪hA.mulLpL (ComplexW12.gradient u) x, ComplexW12.gradient v x⟫_ℂ).re +
        (⟪ComplexW12.value u x, ComplexW12.value v x⟫_ℂ).re := by
    filter_upwards [by rw [wholeSpaceMeasure_eq_volume]; exact hA.accretive,
      by rw [wholeSpaceMeasure_eq_volume]; exact hA.bounded,
      hA.mulLpL_apply_ae (ComplexW12.gradient u),
      ComplexW12.value_contDiffSMulL_ae ψ hψ hB (fun x _ => hψb x) (fun x _ => hgradψb x) u,
      ComplexW12.gradient_contDiffSMulL_ae ψ hψ hB
        (fun x _ => hψb x) (fun x _ => hgradψb x) u]
      with x hxacc hxbdd hmul hvalv hgradv
    rw [hmul, hvalv, hgradv, hgradψ x]
    have hψpos : 0 < ψ x := Real.exp_pos _
    have hinner_u : (⟪ComplexW12.value u x, (ψ x : ℂ) * ComplexW12.value u x⟫_ℂ).re =
        ψ x * ‖ComplexW12.value u x‖ ^ 2 := by
      rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
      -- Coerce RCLike.ofReal to Complex.ofReal to extract the real part.
      change ((ψ x : ℂ) * (‖ComplexW12.value u x‖ : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hg := pointwise_weighted_kato_bound hψpos hα hA.Lam_pos hxacc hxbdd (hgradφ x)
      (ComplexW12.gradient u x) (ComplexW12.value u x)
    have hcross := cross_term_am_gm hA.lam_pos hA.Lam_pos ht
      (a := ‖ComplexW12.gradient u x‖) (b := ‖ComplexW12.value u x‖)
    have hcross' := mul_le_mul_of_nonneg_left hcross hψpos.le
    have hg' := mul_le_mul_of_nonneg_left hg (sq_nonneg t)
    linarith
  -- Integrate the pointwise lower bound and match `Re (scaledForm hA t u v)`.
  have hint_u := integrable_exp_mul_norm_sq hφ.continuous hα hφ_le (ComplexW12.value u)
  have hint_gu := integrable_exp_mul_norm_sq hφ.continuous hα hφ_le (ComplexW12.gradient u)
  have hint_le := integral_mono_ae
    (Integrable.add (hint_u.const_mul (3 / 4)) (hint_gu.const_mul ((3 * lam / 4) * t ^ 2)))
    (Integrable.add ((Complex.reCLM.integrable_comp h2).const_mul (t ^ 2))
      (Complex.reCLM.integrable_comp h1)) hpt
  simp only [Pi.add_apply, Complex.reCLM_apply] at hint_le
  rw [integral_add (hint_u.const_mul _) (hint_gu.const_mul _),
    integral_const_mul, integral_const_mul, ← re_scaledForm_eq_integral] at hint_le
  exact hint_le

/-- Exponentially weighted energy estimate for `u = (1 + t² L)⁻¹ f`. -/
private theorem weighted_energy_scaledResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 (wholeSpaceMeasure ι))
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {M : ℝ}
    (hφ_le : ∀ x, φ x ≤ M) (hgradφ : ∀ x, ‖_root_.gradient φ x‖ ≤ 1) :
    let α := daviesGaffneyRate lam Lam / t
    let u := scaledResolventW12 hA ht f
    (1 / 2) * ∫ x, Real.exp (2 * α * φ x) * ‖ComplexW12.value u x‖ ^ 2 ∂wholeSpaceMeasure ι +
      (lam / 2) * t ^ 2 *
        ∫ x, Real.exp (2 * α * φ x) * ‖ComplexW12.gradient u x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      ∫ x, Real.exp (2 * α * φ x) * ‖f x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  intro α u
  have hα : 0 ≤ α := (div_pos (daviesGaffneyRate_pos hA.lam_pos hA.Lam_pos) ht).le
  obtain ⟨hψ, hB, hψb, hgradψb, hgradψ⟩ := exp_two_mul_smooth_bounds hφ hα hφ_le hgradφ
  set ψ : EuclideanSpace ℝ ι → ℝ := fun x => Real.exp (2 * α * φ x)
  set v := ComplexW12.contDiffSMulL ψ hψ hB (fun x _ => hψb x) (fun x _ => hgradψb x) u
  have hlhs := weighted_scaledForm_lower_bound hA ht u hφ hφ_le hgradφ hB hψ hψb hgradψb hgradψ
  have hre : (scaledForm hA t u v).re = (⟪f, ComplexW12.value v⟫_ℂ).re :=
    congrArg Complex.re (scaledForm_scaledResolventW12 hA ht f v)
  have h3 := L2.integrable_inner (𝕜 := ℂ) f (ComplexW12.value v)
  have hrhs_eq : (⟪f, ComplexW12.value v⟫_ℂ).re =
      ∫ x, (⟪f x, ComplexW12.value v x⟫_ℂ).re ∂wholeSpaceMeasure ι := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h3]; rfl
  -- Upper bound the forcing term via Cauchy–Schwarz and AM-GM.
  have hpt : ∀ᵐ x ∂wholeSpaceMeasure ι,
      (⟪f x, ComplexW12.value v x⟫_ℂ).re ≤
      ψ x * ‖f x‖ ^ 2 + (1 / 4) * (ψ x * ‖ComplexW12.value u x‖ ^ 2) := by
    filter_upwards [ComplexW12.value_contDiffSMulL_ae ψ hψ hB
        (fun x _ => hψb x) (fun x _ => hgradψb x) u] with x hvalv
    rw [hvalv, ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul]
    have hcs := (Complex.re_le_norm ⟪f x, ComplexW12.value u x⟫_ℂ).trans
      (norm_inner_le_norm (f x) (ComplexW12.value u x))
    have hcs' := mul_le_mul_of_nonneg_left hcs (Real.exp_pos (2 * α * φ x)).le
    have hsq := mul_nonneg (Real.exp_pos (2 * α * φ x)).le
      (sq_nonneg (‖f x‖ - (1 / 2) * ‖ComplexW12.value u x‖))
    linarith
  have hint_u := integrable_exp_mul_norm_sq hφ.continuous hα hφ_le (ComplexW12.value u)
  have hint_f := integrable_exp_mul_norm_sq hφ.continuous hα hφ_le f
  have hrhs_le := integral_mono_ae (Complex.reCLM.integrable_comp h3)
    (hint_f.add (hint_u.const_mul _)) hpt
  dsimp only at hlhs
  simp only [Pi.add_apply, Complex.reCLM_apply] at hrhs_le
  rw [integral_add hint_f (hint_u.const_mul _), integral_const_mul] at hrhs_le
  have hgu_nonneg : 0 ≤ ∫ x, Real.exp (2 * α * φ x) * ‖ComplexW12.gradient u x‖ ^ 2
      ∂wholeSpaceMeasure ι :=
    integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hgu_term : 0 ≤ (lam / 4) * t ^ 2 *
      ∫ x, Real.exp (2 * α * φ x) * ‖ComplexW12.gradient u x‖ ^ 2 ∂wholeSpaceMeasure ι :=
    mul_nonneg (mul_nonneg (div_nonneg hA.lam_pos.le (by norm_num)) (sq_nonneg t)) hgu_nonneg
  linarith

omit [DecidableEq ι] in
/-- Pointwise bound on the divergence forcing term `-t Re ⟪Gx, ψ gu + ux • (2 α ψ ∇φ)⟫`. -/
private theorem pointwise_div_forcing_bound {lam Lam t ψ : ℝ} (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (ht : 0 < t) (hψ : 0 < ψ) {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1)
    (Gx gu : EuclideanSpace ℂ ι) (ux : ℂ) :
    let α := daviesGaffneyRate lam Lam / t;
    -t * (⟪Gx, (ψ : ℂ) • gu + ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)⟫_ℂ).re ≤
      (lam / 4) * t ^ 2 * (ψ * ‖gu‖ ^ 2) + (1 / 4) * (ψ * ‖ux‖ ^ 2) +
        (2 / lam) * (ψ * ‖Gx‖ ^ 2) := by
  intro α
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hα : 0 ≤ α := (div_pos (daviesGaffneyRate_pos hlam hLam) ht).le
  have hnorm_vec := norm_smul_ofRealEuclideanCLM_le hα hψ hg ux
  -- Split the forcing inner product into the `ψ gu` and `2 α ψ ux ∇φ` parts.
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hG1 : -t * (ψ * (⟪Gx, gu⟫_ℂ).re) ≤ t * ψ * ‖Gx‖ * ‖gu‖ := by
    have hle := (Complex.abs_re_le_norm ⟪Gx, gu⟫_ℂ).trans (norm_inner_le_norm Gx gu)
    nlinarith [(abs_le.mp hle).1, mul_nonneg ht.le hψ.le]
  have hG2 : -t * (⟪Gx, ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)⟫_ℂ).re ≤
      2 * α * t * ψ * ‖Gx‖ * ‖ux‖ := by
    have hle : |(⟪Gx, ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)⟫_ℂ).re| ≤
        2 * α * ψ * ‖Gx‖ * ‖ux‖ := by
      calc _ ≤ ‖Gx‖ * ‖ux • ofRealEuclideanCLM ι ((2 * α * ψ) • g)‖ :=
            (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖Gx‖ * (2 * α * ψ * ‖ux‖) := by gcongr
        _ = 2 * α * ψ * ‖Gx‖ * ‖ux‖ := by ring
    nlinarith [(abs_le.mp hle).1, ht.le]
  -- Apply AM-GM to each term using `2 α t = √λ / (2 Λ) ≤ 1 / (2 √λ)`.
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hlam_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hc2 : t * ‖Gx‖ * ‖gu‖ ≤ (lam / 4) * t ^ 2 * ‖gu‖ ^ 2 + (1 / lam) * ‖Gx‖ ^ 2 := by
    have hsq : 0 ≤ ((Real.sqrt lam / 2) * t * ‖gu‖ - (1 / Real.sqrt lam) * ‖Gx‖) ^ 2 := sq_nonneg _
    have hexp : ((Real.sqrt lam / 2) * t * ‖gu‖ - (1 / Real.sqrt lam) * ‖Gx‖) ^ 2 =
        (lam / 4) * t ^ 2 * ‖gu‖ ^ 2 + (1 / lam) * ‖Gx‖ ^ 2 - t * ‖Gx‖ * ‖gu‖ := by
      field_simp [hsqrt_pos.ne']; rw [hlam_sq]; ring
    linarith
  have hc3 : 2 * α * t * ‖Gx‖ * ‖ux‖ ≤ (1 / 4) * ‖ux‖ ^ 2 + (1 / lam) * ‖Gx‖ ^ 2 := by
    have hαt : 2 * α * t ≤ 1 / (2 * Real.sqrt lam) := by
      have h1 : 2 * α * t = Real.sqrt lam / (2 * Lam) := by
        simp only [α, daviesGaffneyRate]; field_simp [hLam.ne', ht.ne']; norm_num
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hlamLam, Real.mul_self_sqrt hlam.le]
    have hle3 : 2 * α * t * ‖Gx‖ * ‖ux‖ ≤ (1 / (2 * Real.sqrt lam)) * ‖Gx‖ * ‖ux‖ := by
      linarith [mul_le_mul_of_nonneg_right hαt (mul_nonneg (norm_nonneg Gx) (norm_nonneg ux))]
    have hsq : 0 ≤ ((1 / 2) * ‖ux‖ - (1 / (2 * Real.sqrt lam)) * ‖Gx‖) ^ 2 := sq_nonneg _
    have hi : (1 / (2 * Real.sqrt lam)) ^ 2 = 1 / (4 * lam) := by
      rw [div_pow, one_pow, mul_pow, hlam_sq]; ring
    have h4lam : 1 / (4 * lam) ≤ 1 / lam := by rw [div_le_div_iff₀ (by positivity) hlam]; linarith
    nlinarith [hsq, hi, h4lam, hle3, sq_nonneg ‖Gx‖]
  have h1 := mul_le_mul_of_nonneg_left hc2 hψ.le
  have h2 := mul_le_mul_of_nonneg_left hc3 hψ.le
  linarith [show (2 / lam) * (ψ * ‖Gx‖ ^ 2) =
    ψ * ((1 / lam) * ‖Gx‖ ^ 2) + ψ * ((1 / lam) * ‖Gx‖ ^ 2) by ring]

/-- Exponentially weighted energy estimate for `u = (1 + t² L)⁻¹ (t div G)`. -/
private theorem weighted_energy_divResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι))
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {M : ℝ}
    (hφ_le : ∀ x, φ x ≤ M) (hgradφ : ∀ x, ‖_root_.gradient φ x‖ ≤ 1) :
    let α := daviesGaffneyRate lam Lam / t
    let u := divResolventW12 hA ht G
    (1 / 2) * ∫ x, Real.exp (2 * α * φ x) * ‖ComplexW12.value u x‖ ^ 2 ∂wholeSpaceMeasure ι +
      (lam / 2) * t ^ 2 *
        ∫ x, Real.exp (2 * α * φ x) * ‖ComplexW12.gradient u x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      (2 / lam) * ∫ x, Real.exp (2 * α * φ x) * ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  intro α u
  have hα : 0 ≤ α := (div_pos (daviesGaffneyRate_pos hA.lam_pos hA.Lam_pos) ht).le
  obtain ⟨hψ, hB, hψb, hgradψb, hgradψ⟩ := exp_two_mul_smooth_bounds hφ hα hφ_le hgradφ
  set ψ : EuclideanSpace ℝ ι → ℝ := fun x => Real.exp (2 * α * φ x)
  set v := ComplexW12.contDiffSMulL ψ hψ hB (fun x _ => hψb x) (fun x _ => hgradψb x) u
  have hlhs := weighted_scaledForm_lower_bound hA ht u hφ hφ_le hgradφ hB hψ hψb hgradψb hgradψ
  have hre : (scaledForm hA t u v).re = (-(t : ℂ) * ⟪G, ComplexW12.gradient v⟫_ℂ).re :=
    congrArg Complex.re (scaledForm_divResolventW12 hA ht G v)
  have h3 := L2.integrable_inner (𝕜 := ℂ) G (ComplexW12.gradient v)
  have hrhs_eq : (-(t : ℂ) * ⟪G, ComplexW12.gradient v⟫_ℂ).re =
      ∫ x, (-t * (⟪G x, ComplexW12.gradient v x⟫_ℂ).re) ∂wholeSpaceMeasure ι := by
    have ht' : (-(t : ℂ)) = ((-t : ℝ) : ℂ) := by push_cast; rfl
    rw [ht', Complex.re_ofReal_mul, L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h3, ← integral_const_mul]; rfl
  -- Upper bound the divergence forcing term via `pointwise_div_forcing_bound`.
  have hpt : ∀ᵐ x ∂wholeSpaceMeasure ι,
      -t * (⟪G x, ComplexW12.gradient v x⟫_ℂ).re ≤
      (lam / 4) * t ^ 2 * (ψ x * ‖ComplexW12.gradient u x‖ ^ 2) +
        (1 / 4) * (ψ x * ‖ComplexW12.value u x‖ ^ 2) + (2 / lam) * (ψ x * ‖G x‖ ^ 2) := by
    filter_upwards [ComplexW12.gradient_contDiffSMulL_ae ψ hψ hB
        (fun x _ => hψb x) (fun x _ => hgradψb x) u] with x hgradv
    rw [hgradv, hgradψ x]
    exact pointwise_div_forcing_bound hA.lam_pos hA.lam_le_Lam ht (Real.exp_pos _) (hgradφ x)
      (G x) (ComplexW12.gradient u x) (ComplexW12.value u x)
  have hint_u := integrable_exp_mul_norm_sq hφ.continuous hα hφ_le (ComplexW12.value u)
  have hint_gu := integrable_exp_mul_norm_sq hφ.continuous hα hφ_le (ComplexW12.gradient u)
  have hint_G := integrable_exp_mul_norm_sq hφ.continuous hα hφ_le G
  have hrhs_le := integral_mono_ae ((Complex.reCLM.integrable_comp h3).const_mul (-t))
    (((hint_gu.const_mul ((lam / 4) * t ^ 2)).add (hint_u.const_mul (1 / 4))).add
      (hint_G.const_mul (2 / lam))) hpt
  have hsum1 : Integrable (fun x =>
      (lam / 4) * t ^ 2 * (Real.exp (2 * α * φ x) * ‖ComplexW12.gradient u x‖ ^ 2) +
        (1 / 4) * (Real.exp (2 * α * φ x) * ‖ComplexW12.value u x‖ ^ 2)) (wholeSpaceMeasure ι) :=
    (hint_gu.const_mul _).add (hint_u.const_mul _)
  dsimp only at hlhs
  simp only [Pi.add_apply, Complex.reCLM_apply] at hrhs_le
  rw [integral_add hsum1 (hint_G.const_mul _),
    integral_add (hint_gu.const_mul _) (hint_u.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hrhs_le
  rw [integral_const_mul] at hrhs_eq
  linarith

end WeightedEnergy

/-! ### Main Davies–Gaffney off-diagonal estimates -/

section OffDiagonal

variable [DecidableEq ι] {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- Pass from the `ε`-family bound `e^{2 α (d - ε)} lhs ≤ e^{2 α ε} rhs` to
`lhs ≤ e^{-2 α d} rhs`. -/
private theorem le_exp_neg_mul_of_forall_pos {α d lhs rhs : ℝ}
    (h : ∀ ε > 0, Real.exp (2 * α * (d - ε)) * lhs ≤ Real.exp (2 * α * ε) * rhs) :
    lhs ≤ Real.exp (-(2 * α * d)) * rhs := by
  have h' : ∀ ε > 0, lhs ≤ Real.exp (-(2 * α * d) + 4 * α * ε) * rhs := by
    intro ε hε
    have h2 : lhs ≤ Real.exp (-(2 * α * (d - ε))) * (Real.exp (2 * α * ε) * rhs) := by
      have := mul_le_mul_of_nonneg_left (h ε hε) (Real.exp_pos (-(2 * α * (d - ε)))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    have hexp : -(2 * α * (d - ε)) + 2 * α * ε = -(2 * α * d) + 4 * α * ε := by ring
    rwa [← mul_assoc, ← Real.exp_add, hexp] at h2
  have htend : Tendsto (fun ε : ℝ => Real.exp (-(2 * α * d) + 4 * α * ε) * rhs)
      (𝓝[>] 0) (𝓝 (Real.exp (-(2 * α * d)) * rhs)) := by
    have hcont : Continuous (fun ε : ℝ => Real.exp (-(2 * α * d) + 4 * α * ε) * rhs) := by
      fun_prop
    simpa only [mul_zero, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => h' ε hε)

omit [DecidableEq ι] in
/-- Lower bound of an exponentially weighted full-space `L²` integral by a set integral on `E`
where `d - ε ≤ φ`. -/
private theorem exp_mul_setIntegral_le_integral {F : Type*} [NormedAddCommGroup F]
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Continuous φ) {α d ε : ℝ} (hα : 0 ≤ α)
    (hφ_le : ∀ x, φ x ≤ d) {E : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E)
    (hφE : ∀ x ∈ E, d - ε ≤ φ x) (g : Lp F 2 (wholeSpaceMeasure ι)) :
    Real.exp (2 * α * (d - ε)) * ∫ x in E, ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      ∫ x, Real.exp (2 * α * φ x) * ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  have hint := integrable_exp_mul_norm_sq hφ hα hφ_le g
  rw [← integral_const_mul]
  calc ∫ x in E, Real.exp (2 * α * (d - ε)) * ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι
      ≤ ∫ x in E, Real.exp (2 * α * φ x) * ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι := by
        refine setIntegral_mono_on (((Lp.memLp g).norm.integrable_sq).integrableOn.const_mul _)
          hint.integrableOn hE fun x hxE => ?_
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hφE x hxE])) (sq_nonneg _)
    _ ≤ ∫ x, Real.exp (2 * α * φ x) * ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ =>
          mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))

omit [DecidableEq ι] in
/-- Upper bound of an exponentially weighted `L²` integral for `g` supported a.e. in `F`
where `φ ≤ ε`. -/
private theorem integral_exp_le_exp_mul_setIntegral {G : Type*} [NormedAddCommGroup G]
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Continuous φ) {α d ε : ℝ} (hα : 0 ≤ α)
    (hφ_le : ∀ x, φ x ≤ d) {F : Set (EuclideanSpace ℝ ι)} (hF : MeasurableSet F)
    (hφF : ∀ x ∈ F, φ x ≤ ε) {g : Lp G 2 (wholeSpaceMeasure ι)}
    (hg : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → g x = 0) :
    ∫ x, Real.exp (2 * α * φ x) * ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      Real.exp (2 * α * ε) * ∫ x in F, ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  have hint := integrable_exp_mul_norm_sq hφ hα hφ_le g
  have heqF : ∫ x, Real.exp (2 * α * φ x) * ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι =
      ∫ x in F, Real.exp (2 * α * φ x) * ‖g x‖ ^ 2 ∂wholeSpaceMeasure ι := by
    rw [← integral_indicator hF]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    by_cases hxF : x ∈ F
    · simp [hxF]
    · simp [hxF, hx hxF]
  rw [heqF, ← integral_const_mul]
  refine setIntegral_mono_on hint.integrableOn
    (((Lp.memLp g).norm.integrable_sq).integrableOn.const_mul _) hF fun x hxF => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [hφF x hxF])) (sq_nonneg _)

/-- **Davies–Gaffney off-diagonal estimate for `(1 + t² L)⁻¹` and `t ∇(1 + t² L)⁻¹`:**
for measurable `E, F ⊆ ℝ^ι` at distance at least `d ≥ 0`, `t > 0`, and `f ∈ L²` supported
a.e. in `F`,
`(1 / 2) ∫_E ‖(1 + t² L)⁻¹ f‖² + (λ / 2) t² ∫_E ‖∇(1 + t² L)⁻¹ f‖² ≤ exp(-2 c d / t) ∫_F ‖f‖²`
with `c = √λ / (4 Λ)`. -/
theorem setIntegral_norm_sq_scaledResolvent_add_gradient_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {E F : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    {f : Lp ℂ 2 (wholeSpaceMeasure ι)} (hf : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → f x = 0) :
    (1 / 2) * ∫ x in E, ‖scaledResolvent hA ht f x‖ ^ 2 ∂wholeSpaceMeasure ι +
      (lam / 2) * t ^ 2 *
        ∫ x in E, ‖ComplexW12.gradient (scaledResolventW12 hA ht f) x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖f x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  set α := daviesGaffneyRate lam Lam / t
  set u := scaledResolventW12 hA ht f
  have hα : 0 ≤ α := (div_pos (daviesGaffneyRate_pos hA.lam_pos hA.Lam_pos) ht).le
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [hf,
        Lp.coeFn_zero ℂ 2 (wholeSpaceMeasure ι)] with x hx h0
      rw [hx (Set.notMem_empty x), h0, Pi.zero_apply]
    have h0_val : ∫ x in E, ‖scaledResolvent hA ht f x‖ ^ 2 ∂wholeSpaceMeasure ι = 0 := by
      rw [hf0, map_zero]
      have hcongr : ∫ x in E, ‖(0 : Lp ℂ 2 (wholeSpaceMeasure ι)) x‖ ^ 2 ∂wholeSpaceMeasure ι =
          ∫ _ in E, (0 : ℝ) ∂wholeSpaceMeasure ι := by
        refine setIntegral_congr_ae hE ?_
        filter_upwards [Lp.coeFn_zero ℂ 2 (wholeSpaceMeasure ι)] with x hx _
        rw [hx]; simp
      rw [hcongr, integral_zero]
    have h0_grad : ∫ x in E, ‖ComplexW12.gradient (scaledResolventW12 hA ht f) x‖ ^ 2
        ∂wholeSpaceMeasure ι = 0 := by
      rw [hf0, map_zero, map_zero]
      have hcongr : ∫ x in E, ‖(0 : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) x‖ ^ 2
          ∂wholeSpaceMeasure ι = ∫ _ in E, (0 : ℝ) ∂wholeSpaceMeasure ι := by
        refine setIntegral_congr_ae hE ?_
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)] with x hx _
        rw [hx]; simp
      rw [hcongr, integral_zero]
    rw [h0_val, h0_grad, setIntegral_empty]
    simp
  · have hexp : -(2 * daviesGaffneyRate lam Lam * d / t) = -(2 * α * d) := by simp [α]; ring
    rw [hexp]
    refine le_exp_neg_mul_of_forall_pos fun ε hε => ?_
    obtain ⟨φ, hφ, _, hφd, hgradφ, hφF, hφE⟩ := exists_smooth_dist_cutoff hFne hd hε hdist
    have hwe := weighted_energy_scaledResolventW12 hA ht f hφ hφd hgradφ
    have hE1 := exp_mul_setIntegral_le_integral hφ.continuous hα hφd hE hφE (ComplexW12.value u)
    have hE2 := exp_mul_setIntegral_le_integral hφ.continuous hα hφd hE hφE (ComplexW12.gradient u)
    have hFr := integral_exp_le_exp_mul_setIntegral hφ.continuous hα hφd hF hφF hf
    rw [scaledResolvent_apply]
    have h1 := mul_le_mul_of_nonneg_left hE1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := mul_le_mul_of_nonneg_left hE2
      (mul_nonneg (div_nonneg hA.lam_pos.le zero_le_two) (sq_nonneg t))
    linarith

/-- **Davies–Gaffney off-diagonal estimate for `(1 + t² L)⁻¹`:**
`∫_E ‖(1 + t² L)⁻¹ f‖² ≤ 2 exp(-2 c d / t) ∫_F ‖f‖²`. -/
theorem setIntegral_norm_sq_scaledResolvent_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {E F : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    {f : Lp ℂ 2 (wholeSpaceMeasure ι)} (hf : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → f x = 0) :
    ∫ x in E, ‖scaledResolvent hA ht f x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      2 * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖f x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  have h := setIntegral_norm_sq_scaledResolvent_add_gradient_le hA ht hd hE hF hdist hf
  have h2 : 0 ≤ (lam / 2) * t ^ 2 *
      ∫ x in E, ‖ComplexW12.gradient (scaledResolventW12 hA ht f) x‖ ^ 2 ∂wholeSpaceMeasure ι :=
    mul_nonneg (mul_nonneg (div_nonneg hA.lam_pos.le zero_le_two) (sq_nonneg t))
      (setIntegral_nonneg hE fun _ _ => sq_nonneg _)
  linarith

/-- **Davies–Gaffney off-diagonal estimate for `t ∇(1 + t² L)⁻¹`:**
`t² ∫_E ‖∇(1 + t² L)⁻¹ f‖² ≤ (2 / λ) exp(-2 c d / t) ∫_F ‖f‖²`. -/
theorem setIntegral_norm_sq_gradient_scaledResolventW12_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {E F : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    {f : Lp ℂ 2 (wholeSpaceMeasure ι)} (hf : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → f x = 0) :
    t ^ 2 *
      ∫ x in E, ‖ComplexW12.gradient (scaledResolventW12 hA ht f) x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      (2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖f x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  have h := setIntegral_norm_sq_scaledResolvent_add_gradient_le hA ht hd hE hF hdist hf
  have h1 : 0 ≤ (1 / 2) * ∫ x in E, ‖scaledResolvent hA ht f x‖ ^ 2 ∂wholeSpaceMeasure ι :=
    mul_nonneg (by norm_num) (setIntegral_nonneg hE fun _ _ => sq_nonneg _)
  have hle : (lam / 2) * (t ^ 2 *
      ∫ x in E, ‖ComplexW12.gradient (scaledResolventW12 hA ht f) x‖ ^ 2 ∂wholeSpaceMeasure ι) ≤
      Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖f x‖ ^ 2 ∂wholeSpaceMeasure ι := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle
    (div_nonneg (by positivity : (0 : ℝ) ≤ 2) hA.lam_pos.le)
  have hcancel : (2 / lam) * (lam / 2) = 1 := by field_simp [hA.lam_pos.ne']
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc] at hmul
  exact hmul

/-- **Davies–Gaffney off-diagonal estimate for `(1 + t² L)⁻¹ (t div)` and
`t ∇(1 + t² L)⁻¹ (t div)`:**
for measurable `E, F ⊆ ℝ^ι` at distance at least `d ≥ 0`, `t > 0`, and `G ∈ L²(ℂ^ι)`
supported a.e. in `F`,
`(1 / 2) ∫_E ‖(1 + t² L)⁻¹ (t div G)‖² + (λ / 2) t² ∫_E ‖∇(1 + t² L)⁻¹ (t div G)‖² ≤
  (2 / λ) exp(-2 c d / t) ∫_F ‖G‖²`. -/
theorem setIntegral_norm_sq_divResolvent_add_gradient_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {E F : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    {G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)}
    (hG : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → G x = 0) :
    (1 / 2) * ∫ x in E, ‖divResolvent hA ht G x‖ ^ 2 ∂wholeSpaceMeasure ι +
      (lam / 2) * t ^ 2 *
        ∫ x in E, ‖ComplexW12.gradient (divResolventW12 hA ht G) x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      (2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  set α := daviesGaffneyRate lam Lam / t
  set u := divResolventW12 hA ht G
  have hα : 0 ≤ α := (div_pos (daviesGaffneyRate_pos hA.lam_pos hA.Lam_pos) ht).le
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have hG0 : G = 0 := Lp.ext <| by
      filter_upwards [hG,
        Lp.coeFn_zero (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)] with x hx h0
      rw [hx (Set.notMem_empty x), h0, Pi.zero_apply]
    have h0_val : ∫ x in E, ‖divResolvent hA ht G x‖ ^ 2 ∂wholeSpaceMeasure ι = 0 := by
      rw [hG0, map_zero]
      have hcongr : ∫ x in E, ‖(0 : Lp ℂ 2 (wholeSpaceMeasure ι)) x‖ ^ 2 ∂wholeSpaceMeasure ι =
          ∫ _ in E, (0 : ℝ) ∂wholeSpaceMeasure ι := by
        refine setIntegral_congr_ae hE ?_
        filter_upwards [Lp.coeFn_zero ℂ 2 (wholeSpaceMeasure ι)] with x hx _
        rw [hx]; simp
      rw [hcongr, integral_zero]
    have h0_grad : ∫ x in E, ‖ComplexW12.gradient (divResolventW12 hA ht G) x‖ ^ 2
        ∂wholeSpaceMeasure ι = 0 := by
      rw [hG0, map_zero, map_zero]
      have hcongr : ∫ x in E, ‖(0 : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) x‖ ^ 2
          ∂wholeSpaceMeasure ι = ∫ _ in E, (0 : ℝ) ∂wholeSpaceMeasure ι := by
        refine setIntegral_congr_ae hE ?_
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)] with x hx _
        rw [hx]; simp
      rw [hcongr, integral_zero]
    rw [h0_val, h0_grad, setIntegral_empty]
    simp
  · have hexp : (2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι =
        Real.exp (-(2 * α * d)) * ((2 / lam) * ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι) := by
      simp [α]; ring
    rw [hexp]
    refine le_exp_neg_mul_of_forall_pos fun ε hε => ?_
    obtain ⟨φ, hφ, _, hφd, hgradφ, hφF, hφE⟩ := exists_smooth_dist_cutoff hFne hd hε hdist
    have hwe := weighted_energy_divResolventW12 hA ht G hφ hφd hgradφ
    have hE1 := exp_mul_setIntegral_le_integral hφ.continuous hα hφd hE hφE (ComplexW12.value u)
    have hE2 := exp_mul_setIntegral_le_integral hφ.continuous hα hφd hE hφE (ComplexW12.gradient u)
    have hFr := mul_le_mul_of_nonneg_left
      (integral_exp_le_exp_mul_setIntegral hφ.continuous hα hφd hF hφF hG)
      (div_nonneg (by positivity : (0 : ℝ) ≤ 2) hA.lam_pos.le)
    rw [divResolvent_apply]
    have h1 := mul_le_mul_of_nonneg_left hE1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := mul_le_mul_of_nonneg_left hE2
      (mul_nonneg (div_nonneg hA.lam_pos.le zero_le_two) (sq_nonneg t))
    linarith

/-- **Davies–Gaffney off-diagonal estimate for `(1 + t² L)⁻¹ (t div)`:**
`∫_E ‖(1 + t² L)⁻¹ (t div G)‖² ≤ (4 / λ) exp(-2 c d / t) ∫_F ‖G‖²`. -/
theorem setIntegral_norm_sq_divResolvent_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {E F : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    {G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)}
    (hG : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → G x = 0) :
    ∫ x in E, ‖divResolvent hA ht G x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      (4 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  have h := setIntegral_norm_sq_divResolvent_add_gradient_le hA ht hd hE hF hdist hG
  have h2 : 0 ≤ (lam / 2) * t ^ 2 *
      ∫ x in E, ‖ComplexW12.gradient (divResolventW12 hA ht G) x‖ ^ 2 ∂wholeSpaceMeasure ι :=
    mul_nonneg (mul_nonneg (div_nonneg hA.lam_pos.le zero_le_two) (sq_nonneg t))
      (setIntegral_nonneg hE fun _ _ => sq_nonneg _)
  have h4 : 2 * ((2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
      ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι) =
      (4 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by ring
  linarith

/-- **Davies–Gaffney off-diagonal estimate for `t ∇(1 + t² L)⁻¹ (t div)`:**
`t² ∫_E ‖∇(1 + t² L)⁻¹ (t div G)‖² ≤ (4 / λ²) exp(-2 c d / t) ∫_F ‖G‖²`. -/
theorem setIntegral_norm_sq_gradient_divResolventW12_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {E F : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    {G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)}
    (hG : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → G x = 0) :
    t ^ 2 *
      ∫ x in E, ‖ComplexW12.gradient (divResolventW12 hA ht G) x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      (4 / lam ^ 2) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  have h := setIntegral_norm_sq_divResolvent_add_gradient_le hA ht hd hE hF hdist hG
  have h1 : 0 ≤ (1 / 2) * ∫ x in E, ‖divResolvent hA ht G x‖ ^ 2 ∂wholeSpaceMeasure ι :=
    mul_nonneg (by norm_num) (setIntegral_nonneg hE fun _ _ => sq_nonneg _)
  have hle : (lam / 2) * (t ^ 2 *
      ∫ x in E, ‖ComplexW12.gradient (divResolventW12 hA ht G) x‖ ^ 2 ∂wholeSpaceMeasure ι) ≤
      (2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle
    (div_nonneg (by positivity : (0 : ℝ) ≤ 2) hA.lam_pos.le)
  have hcancel : (2 / lam) * (lam / 2) = 1 := by field_simp [hA.lam_pos.ne']
  have hconst : (2 / lam) * (2 / lam) = 4 / lam ^ 2 := by ring
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, ← mul_assoc, hconst] at hmul
  exact hmul

/-- **Davies–Gaffney off-diagonal estimate for `θ_t = -(1 + t² L)⁻¹ (t div A)`:**
`∫_E ‖θ_t G‖² ≤ (4 Λ² / λ) exp(-2 c d / t) ∫_F ‖G‖²`. -/
theorem setIntegral_norm_sq_thetaOp_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {E F : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdist : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    {G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)}
    (hG : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → G x = 0) :
    ∫ x in E, ‖thetaOp hA ht G x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      (4 * Lam ^ 2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by
  have hAG_supp : ∀ᵐ x ∂wholeSpaceMeasure ι, x ∉ F → hA.mulLpL G x = 0 := by
    filter_upwards [hG, hA.mulLpL_apply_ae G] with x hx hmul hxF
    rw [hmul, hx hxF, map_zero]
  have hdiv := setIntegral_norm_sq_divResolvent_le hA ht hd hE hF hdist hAG_supp
  have hlhs_eq : ∫ x in E, ‖thetaOp hA ht G x‖ ^ 2 ∂wholeSpaceMeasure ι =
      ∫ x in E, ‖divResolvent hA ht (hA.mulLpL G) x‖ ^ 2 ∂wholeSpaceMeasure ι := by
    refine setIntegral_congr_ae hE ?_
    filter_upwards [Lp.coeFn_neg (divResolvent hA ht (hA.mulLpL G))] with x hx _
    rw [thetaOp_apply, hx, Pi.neg_apply, norm_neg]
  have hrhs_le : ∫ x in F, ‖hA.mulLpL G x‖ ^ 2 ∂wholeSpaceMeasure ι ≤
      Lam ^ 2 * ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict ((Lp.memLp _).norm.integrable_sq).integrableOn
      (((Lp.memLp G).norm.integrable_sq).integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae (hA.mulLpL_apply_ae G),
      ae_restrict_of_ae (by rw [wholeSpaceMeasure_eq_volume]; exact hA.norm_toEuclideanLin_ae)]
      with x hmul hbx
    rw [hmul]
    have hneg : -(Lam * ‖G x‖) ≤ ‖Matrix.toEuclideanLin (A x) (G x)‖ := by
      linarith [norm_nonneg (Matrix.toEuclideanLin (A x) (G x)),
        mul_nonneg hA.Lam_pos.le (norm_nonneg (G x))]
    have h2 : ‖Matrix.toEuclideanLin (A x) (G x)‖ ^ 2 ≤ (Lam * ‖G x‖) ^ 2 :=
      sq_le_sq' hneg (hbx (G x))
    linarith [mul_pow Lam ‖G x‖ 2]
  rw [hlhs_eq]
  calc ∫ x in E, ‖divResolvent hA ht (hA.mulLpL G) x‖ ^ 2 ∂wholeSpaceMeasure ι
      ≤ (4 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
          ∫ x in F, ‖hA.mulLpL G x‖ ^ 2 ∂wholeSpaceMeasure ι := hdiv
    _ ≤ (4 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
          (Lam ^ 2 * ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι) :=
        mul_le_mul_of_nonneg_left hrhs_le
          (mul_nonneg (div_nonneg (by norm_num) hA.lam_pos.le) (Real.exp_nonneg _))
    _ = (4 * Lam ^ 2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
          ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by ring
    _ = (4 * Lam ^ 2 / lam) * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
          ∫ x in F, ‖G x‖ ^ 2 ∂wholeSpaceMeasure ι := by ring

end OffDiagonal

end TauCeti.PDE
