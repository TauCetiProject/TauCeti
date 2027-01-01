/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity
public import TauCeti.Probability.ScoreBasedDiffusion.NoisingPath
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# The Fokker–Planck equation of a Gaussian noising path

For an arbitrary finite data measure, the Gaussian smoothed density solves the pointwise
Fokker–Planck equation along differentiable signal and noise paths. No moment hypothesis on
the data measure is needed. All time derivatives require nonzero noise. The noise derivative and the
heat equation along a noise path hold for every signal level, including zero. The joint derivative
and the signal derivative require nonzero signal.

The equation along a general path specialises to the three named paths: the heat equation
`∂ₜp = σ σ′ Δp` along a noise path with fixed signal level, which for signal level `1` is the
variance-exploding path; the variance-preserving equation `∂ₜp = (β / 2) (∇·(y p) + Δp)`; and
the sub-variance-preserving equation, whose diffusion coefficient is `β (1 - exp (-2 ∫₀ᵗ β))`.

## Main results

* `TauCeti.Probability.hasDerivAt_smoothedDensity_noise` and
  `TauCeti.Probability.hasDerivAt_smoothedDensity_signal`: the derivatives in the noise and in the
  signal level.
* `TauCeti.Probability.hasDerivAt_smoothedDensity_path`: the Fokker–Planck equation along a
  differentiable path of levels.
* `TauCeti.Probability.hasDerivAt_smoothedDensity_path_neg_trace`: the same equation in
  continuity form with the probability-flow velocity.
* `TauCeti.Probability.hasDerivAt_smoothedDensity_noisePath`: the heat equation along a noise
  path with fixed signal level, which for signal level `1` is the equation of the
  variance-exploding path.
* `TauCeti.Probability.hasDerivAt_smoothedDensity_vp` and
  `TauCeti.Probability.hasDerivAt_smoothedDensity_subVP`: the equations of the
  variance-preserving and sub-variance-preserving paths.

The forward equation is the one in Song, Sohl-Dickstein, Kingma, Kumar, Ermon and Poole,
*Score-Based Generative Modeling through Stochastic Differential Equations* (2021),
Appendix D.1, equation (35), and the three named paths are its equations (9), (11) and (12).
The pointwise identities for arbitrary finite measures are proved here by dominated
differentiation of the Gaussian mixture.
-/

public section

noncomputable section

open MeasureTheory Real InnerProductSpace Laplacian Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]

private def kernelDeriv (y x : EuclideanSpace ℝ ι) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (-fderiv ℝ (heatKernel p.2) (y - p.1 • x) x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Δ (heatKernel p.2 : EuclideanSpace ℝ ι → ℝ) (y - p.1 • x)) • ContinuousLinearMap.snd ℝ ℝ ℝ

omit [DecidableEq ι] in
private theorem hasFDerivAt_kernel (y x : EuclideanSpace ℝ ι) {p : ℝ × ℝ}
    (hp : 0 < p.2) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ heatKernel q.2 (y - q.1 • x)) (kernelDeriv y x p) p := by
  classical
  have hshift : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.2, y - q.1 • x)) p := by fun_prop
  have hd := (differentiableAt_heatKernel_uncurry (p := (p.2, y - p.1 • x)) hp).comp p hshift
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h₂ := hd.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hs := ((contDiff_heatKernel p.2 (k := ∞)).differentiable
    (by simp)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt p.1 ((hasDerivAt_const p.1 y).sub ((hasDerivAt_id p.1).smul_const x))
  have he₁ := h₁.unique hs
  have he₂ := h₂.unique (hasDerivAt_heatKernel hp (y - p.1 • x))
  refine hd.hasFDerivAt.congr_fderiv ?_
  simp only [one_smul, id_eq, zero_sub, map_neg] at he₁
  apply ContinuousLinearMap.prod_ext <;> apply ContinuousLinearMap.ext_ring
  · simpa [kernelDeriv] using he₁
  · simpa [kernelDeriv] using he₂

omit [DecidableEq ι] in
private theorem norm_signalDerivative_le (y x : EuclideanSpace ℝ ι) {c v δ B₀ B₁ : ℝ}
    (hδ : 0 < δ) (hc : δ ≤ |c|)
    (h₀ : ‖fderiv ℝ (heatKernel v) (y - c • x)‖ ≤ |B₀|)
    (h₁ : ‖fderiv ℝ (heatKernel v) (y - c • x)‖ * ‖y - c • x‖ ≤ |B₁|) :
    ‖fderiv ℝ (heatKernel v) (y - c • x) x‖ ≤ (|B₀| * ‖y‖ + |B₁|) / δ := by
  let z := y - c • x
  have hc' : 0 < |c| := hδ.trans_le hc
  have hx : ‖x‖ ≤ (‖y‖ + ‖z‖) / |c| := by
    apply (le_div_iff₀ hc').2
    simpa [z, norm_smul, mul_comm] using norm_sub_le y (y - c • x)
  calc
    _ ≤ ‖fderiv ℝ (heatKernel v) z‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (heatKernel v) z‖ * ((‖y‖ + ‖z‖) / |c|) := by gcongr
    _ = (‖fderiv ℝ (heatKernel v) z‖ * ‖y‖ +
        ‖fderiv ℝ (heatKernel v) z‖ * ‖z‖) / |c| := by ring
    _ ≤ (|B₀| * ‖y‖ + |B₁|) / δ := by gcongr

omit [DecidableEq ι] in
private theorem exists_eventually_norm_kernelDeriv_le (y : EuclideanSpace ℝ ι)
    {p : ℝ × ℝ} (hc : p.1 ≠ 0) (ht : 0 < p.2) :
    ∃ B : ℝ, ∀ᶠ q in 𝓝 p, 0 < q.2 ∧ ∀ x, ‖kernelDeriv y x q‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := exists_eventually_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := EuclideanSpace ℝ ι) ht 1 (α := 0) le_rfl
  obtain ⟨B₁, hB₁⟩ := exists_eventually_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := EuclideanSpace ℝ ι) ht 1 (α := 1) zero_le_one
  obtain ⟨B₂, hB₂⟩ := exists_eventually_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := EuclideanSpace ℝ ι) ht 2 (α := 0) le_rfl
  have hcl : 0 < |p.1| / 2 := by positivity
  have hcn : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |p.1| / 2 < |q.1| :=
    (continuousAt_fst.abs).eventually (eventually_gt_nhds (by linarith : |p.1| / 2 < |p.1|))
  refine ⟨(|B₀| * ‖y‖ + |B₁|) / (|p.1| / 2) +
    Module.finrank ℝ (EuclideanSpace ℝ ι) * |B₂|, ?_⟩
  filter_upwards [continuousAt_snd.eventually hB₀, continuousAt_snd.eventually hB₁,
    continuousAt_snd.eventually hB₂, hcn,
    continuousAt_snd.eventually (eventually_gt_nhds ht)] with q h₀ h₁ h₂ hq hqt
  refine ⟨hqt, fun x ↦ ?_⟩
  let z := y - q.1 • x
  have hd₀ : ‖fderiv ℝ (heatKernel q.2) z‖ ≤ |B₀| := by
    simpa only [rpow_zero, mul_one, norm_iteratedFDeriv_one] using (h₀ z).trans (le_abs_self _)
  have hd₁ : ‖fderiv ℝ (heatKernel q.2) z‖ * ‖z‖ ≤ |B₁| := by
    simpa only [rpow_one, norm_iteratedFDeriv_one] using (h₁ z).trans (le_abs_self _)
  have hsignal := norm_signalDerivative_le y x hcl hq.le hd₀ hd₁
  have hd₂ : ‖iteratedFDeriv ℝ 2 (heatKernel q.2) z‖ ≤ |B₂| := by
    simpa only [rpow_zero, mul_one] using (h₂ z).trans (le_abs_self _)
  have hlap : ‖Δ (heatKernel q.2 : EuclideanSpace ℝ ι → ℝ) z‖ ≤
      Module.finrank ℝ (EuclideanSpace ℝ ι) * |B₂| :=
    (norm_laplacian_le_norm_iteratedFDeriv_two _ _).trans
      (mul_le_mul_of_nonneg_left hd₂ (Nat.cast_nonneg _))
  unfold kernelDeriv
  calc
    _ ≤ ‖(-fderiv ℝ (heatKernel q.2) z x) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
        ‖(Δ (heatKernel q.2 : EuclideanSpace ℝ ι → ℝ) z) •
          ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ (heatKernel q.2) z x‖ +
        ‖Δ (heatKernel q.2 : EuclideanSpace ℝ ι → ℝ) z‖ := by
      rw [norm_smul, norm_smul, norm_neg]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_fst_le ..)) (mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_snd_le ..))
    _ ≤ _ := add_le_add hsignal hlap

omit [DecidableEq ι] in
private theorem continuous_kernelDeriv (y : EuclideanSpace ℝ ι) (p : ℝ × ℝ) :
    Continuous (fun x ↦ kernelDeriv y x p) := by
  have hD : Continuous (fderiv ℝ (heatKernel p.2 : EuclideanSpace ℝ ι → ℝ)) :=
    (contDiff_heatKernel p.2 (k := ∞)).continuous_fderiv (by simp)
  have hΔ : Continuous (Δ (heatKernel p.2 : EuclideanSpace ℝ ι → ℝ)) :=
    (contDiff_heatKernel p.2).continuous_laplacian
  unfold kernelDeriv
  exact (((hD.comp (by fun_prop)).clm_apply continuous_id).neg.smul continuous_const).add
    ((hΔ.comp (by fun_prop)).smul continuous_const)

omit [DecidableEq ι] in
private theorem hasFDerivAt_integral_kernel (y : EuclideanSpace ℝ ι)
    {p : ℝ × ℝ} (hc : p.1 ≠ 0) (ht : 0 < p.2) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ x, heatKernel q.2 (y - q.1 • x) ∂μ₀)
      (∫ x, kernelDeriv y x p ∂μ₀) p := by
  obtain ⟨B, hB⟩ := exists_eventually_norm_kernelDeriv_le y hc ht
  have hint := integrable_heatKernel_comp ht
    (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ y - p.1 • x) μ₀ by fun_prop)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q : ℝ × ℝ ↦ fun x ↦ heatKernel q.2 (y - q.1 • x))
    (F' := fun q x ↦ kernelDeriv y x q)
    (s := {q : ℝ × ℝ | 0 < q.2 ∧ ∀ x, ‖kernelDeriv y x q‖ ≤ B}) hB
    (.of_forall fun q ↦ (((contDiff_heatKernel q.2 (k := 0)).continuous).comp
      (by fun_prop)).aestronglyMeasurable) hint
    (continuous_kernelDeriv y p).aestronglyMeasurable
    (.of_forall fun x q hq ↦ hq.2 x) (integrable_const B)
    (.of_forall fun x q hq ↦ hasFDerivAt_kernel y x hq.1)

omit [DecidableEq ι] in
private theorem neg_fderiv_heatKernel_sub_smul_apply (x y : EuclideanSpace ℝ ι)
    {c v : ℝ} (hc : c ≠ 0) :
    -fderiv ℝ (heatKernel v) (y - c • x) x =
      -(1 / c) * (Module.finrank ℝ (EuclideanSpace ℝ ι) * heatKernel v (y - c • x) +
        fderiv ℝ (heatKernel v) (y - c • x) y) -
      (2 * v / c) * Δ (heatKernel v : EuclideanSpace ℝ ι → ℝ) (y - c • x) := by
  set z := y - c • x
  let D := fderiv ℝ (heatKernel v) z
  have hEuler : D z = -(Module.finrank ℝ (EuclideanSpace ℝ ι) * heatKernel v z) -
      (2 * v) * Δ (heatKernel v : EuclideanSpace ℝ ι → ℝ) z :=
    fderiv_heatKernel_apply_self v z
  have hshift : z + c • x = y := sub_add_cancel _ _
  have hDy : D z + c * D x = D y := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg D hshift
  -- Express the signal derivative using the spatial derivative in the observation direction.
  calc
    -fderiv ℝ (heatKernel v) z x = (D z - D y) / c := by
      rw [← hDy]
      field_simp [hc]
      ring
    _ = _ := by rw [hEuler]; ring

private theorem integral_neg_fderiv_heatKernel_sub_smul_apply {c s : ℝ}
    (hc : c ≠ 0) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    (∫ x, -fderiv ℝ (heatKernel (s ^ 2 / 2)) (y - c • x) x ∂μ₀) =
      -(1 / c) * (Fintype.card ι * smoothedDensity μ₀ c s y +
        ⟪y, gradient (smoothedDensity μ₀ c s) y⟫) -
      (s ^ 2 / c) * Δ (smoothedDensity μ₀ c s) y := by
  have hv : 0 < s ^ 2 / 2 := by positivity
  have hshift : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ y - c • x) μ₀ := by
    fun_prop
  have hintK := integrable_heatKernel_comp hv hshift
  have hintD := integrable_fderiv_heatKernel_comp hv hshift
  have hintDy : Integrable (fun x ↦ fderiv ℝ (heatKernel (s ^ 2 / 2)) (y - c • x) y) μ₀ :=
    (ContinuousLinearMap.apply ℝ ℝ y).integrable_comp hintD
  have hintΔ := integrable_laplacian_heatKernel_comp hv hshift
  have hvs : 2 * (s ^ 2 / 2) = s ^ 2 := by ring
  have hpoint (x : EuclideanSpace ℝ ι) :
      -fderiv ℝ (heatKernel (s ^ 2 / 2)) (y - c • x) x =
        -(1 / c) * (Fintype.card ι * heatKernel (s ^ 2 / 2) (y - c • x) +
          fderiv ℝ (heatKernel (s ^ 2 / 2)) (y - c • x) y) -
        (s ^ 2 / c) *
          Δ (heatKernel (s ^ 2 / 2) : EuclideanSpace ℝ ι → ℝ) (y - c • x) := by
    have h := neg_fderiv_heatKernel_sub_smul_apply (v := s ^ 2 / 2) x y hc
    rwa [finrank_euclideanSpace, hvs] at h
  have hintSum : Integrable (fun x ↦ (Fintype.card ι : ℝ) *
      heatKernel (s ^ 2 / 2) (y - c • x) + fderiv ℝ (heatKernel (s ^ 2 / 2)) (y - c • x) y) μ₀ :=
    (hintK.const_mul _).add hintDy
  simp_rw [hpoint]
  rw [integral_sub (hintSum.const_mul (-(1 / c))) (hintΔ.const_mul (s ^ 2 / c))]
  simp only [integral_const_mul, integral_add (hintK.const_mul (Fintype.card ι : ℝ)) hintDy]
  have hgradient :
      (∫ x, fderiv ℝ (heatKernel (s ^ 2 / 2)) (y - c • x) y ∂μ₀) =
        ⟪y, gradient (smoothedDensity μ₀ c s) y⟫ := by
    rw [← ContinuousLinearMap.integral_apply hintD, ← fderiv_smoothedDensity hs]
    rw [← inner_gradient_left, real_inner_comm y]
  rw [← smoothedDensity_eq_integral_heatKernel hs, hgradient, ← laplacian_smoothedDensity hs]

private theorem integral_kernelDeriv {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    (∫ x, kernelDeriv y x (c, s ^ 2 / 2) ∂μ₀) =
      (-(1 / c) * (Fintype.card ι * smoothedDensity μ₀ c s y +
        ⟪y, gradient (smoothedDensity μ₀ c s) y⟫) -
        (s ^ 2 / c) * Δ (smoothedDensity μ₀ c s) y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Δ (smoothedDensity μ₀ c s) y • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  obtain ⟨B, hB⟩ := exists_eventually_norm_kernelDeriv_le y
    (p := (c, s ^ 2 / 2)) hc (by positivity)
  have hint : Integrable (fun x ↦ kernelDeriv y x (c, s ^ 2 / 2)) μ₀ :=
    Integrable.of_bound (continuous_kernelDeriv y _).aestronglyMeasurable B
      (.of_forall fun x ↦ hB.self_of_nhds.2 x)
  apply ContinuousLinearMap.prod_ext <;> apply ContinuousLinearMap.ext_ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.integral_apply hint]
    simpa [kernelDeriv] using
      integral_neg_fderiv_heatKernel_sub_smul_apply (μ₀ := μ₀) hc hs y
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.integral_apply hint]
    simpa [kernelDeriv] using (laplacian_smoothedDensity (μ₀ := μ₀) (c := c) hs y).symm

/-- **Noise derivative of the smoothed density.** This includes zero signal and negative noise
levels, since the smoothing depends on the square of the noise. -/
theorem hasDerivAt_smoothedDensity_noise {c s : ℝ} (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r ↦ smoothedDensity μ₀ c r y)
      (s * Δ (smoothedDensity μ₀ c s) y) s := by
  have h := (hasDerivAt_integral_heatKernel (μ := μ₀) (z := fun x ↦ y - c • x)
    (by positivity : 0 < s ^ 2 / 2) (by fun_prop)).comp s
      (((hasDerivAt_id s).pow 2).div_const 2)
  have hd : (∫ x, Δ (heatKernel (s ^ 2 / 2) : EuclideanSpace ℝ ι → ℝ)
      (y - c • x) ∂μ₀) * (2 * s ^ (2 - 1) * 1 / 2) =
      s * Δ (smoothedDensity μ₀ c s) y := by
    rw [laplacian_smoothedDensity hs]
    ring
  exact (h.congr_deriv hd).congr_of_eventuallyEq
    ((eventually_ne_nhds hs).mono fun r hr ↦ smoothedDensity_eq_integral_heatKernel hr y)

/-- **Joint derivative in signal and noise.** This can be composed with differentiable maps
into the level parameters, without requiring any moment of the data measure. -/
theorem hasFDerivAt_smoothedDensity_level {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ smoothedDensity μ₀ q.1 q.2 y)
      ((-(1 / c) * (Fintype.card ι * smoothedDensity μ₀ c s y +
        ⟪y, gradient (smoothedDensity μ₀ c s) y⟫) -
          (s ^ 2 / c) * Δ (smoothedDensity μ₀ c s) y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (s * Δ (smoothedDensity μ₀ c s) y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (c, s) := by
  have hnoise := (((hasDerivAt_id s).pow 2).div_const 2).comp_hasFDerivAt
    (c, s) (hasFDerivAt_snd (𝕜 := ℝ))
  have hlevel := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hnoise
  have h := (hasFDerivAt_integral_kernel (μ₀ := μ₀) y
    (p := (c, s ^ 2 / 2)) hc (by positivity)).comp (c, s) hlevel
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq
    ((continuousAt_snd.eventually (eventually_ne_nhds hs)).mono fun q hq ↦
      smoothedDensity_eq_integral_heatKernel hq y)
  rw [integral_kernelDeriv hc hs]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, id_eq,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- **The Fokker–Planck equation along a Gaussian noising path.** The drift is the linear field
`y ↦ (c′ / c t) • y`. Set `g² = 2 * (s t * s′ - (s t)² * c′ / c t)`, twice the Laplacian
coefficient and the squared diffusion coefficient when nonnegative. The formula expands the
forward equation `∂ₜp = -div((c′/c) y p) + (g²/2) Δp`. -/
theorem hasDerivAt_smoothedDensity_path {c s : ℝ → ℝ} {c' s' t : ℝ}
    (hc : HasDerivAt c c' t) (hs : HasDerivAt s s' t)
    (hct : c t ≠ 0) (hst : s t ≠ 0) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r ↦ smoothedDensity μ₀ (c r) (s r) y)
      (-(c' / c t) * (Fintype.card ι * smoothedDensity μ₀ (c t) (s t) y +
        ⟪y, gradient (smoothedDensity μ₀ (c t) (s t)) y⟫) +
        (s t * s' - (s t) ^ 2 * c' / c t) *
          Δ (smoothedDensity μ₀ (c t) (s t)) y) t := by
  have h := (hasFDerivAt_smoothedDensity_level (μ₀ := μ₀) hct hst y).comp_hasDerivAt t
    (hc.prodMk hs)
  apply h.congr_deriv
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- For the smoothed density `p`, the divergence of `p (a x + G ∇ log p)` is
`a (d p + ⟪x, ∇p⟫) + G Δp`. The coefficients may have either sign, so the formula applies
both to reverse diffusion and to the probability-flow ODE. At zero noise this identity
uses the constant value of the totalized density. -/
theorem trace_fderiv_smoothedDensity_smul_add_noisyScore {c s : ℝ} (a G : ℝ)
    (y : EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun z ↦ smoothedDensity μ₀ c s z •
          (a • z + G • noisyScore μ₀ c s z)) y).toLinearMap =
      a * (Fintype.card ι * smoothedDensity μ₀ c s y +
        ⟪y, gradient (smoothedDensity μ₀ c s) y⟫) +
        G * Δ (smoothedDensity μ₀ c s) y := by
  set p := smoothedDensity μ₀ c s
  have hp : ContDiff ℝ ∞ p := by
    by_cases hs : s = 0
    · simp only [p, hs, funext (smoothedDensity_zero_noise μ₀ c)]
      exact contDiff_const
    exact contDiff_smoothedDensity hs
  have hfl : (fun z ↦ p z • (a • z + G • noisyScore μ₀ c s z)) =
      fun z ↦ a • (p z • z) + G • gradient p z := by
    funext z
    rw [smul_add, smul_comm (p z) a, smul_comm (p z) G]
    by_cases hs : s = 0
    · simp [p, hs]
    rw [smoothedDensity_smul_noisyScore hs]
  have hd := hp.differentiable (by simp) y
  have hg := (hp.gradient_right (m := 1) (by simp)).differentiable one_ne_zero y
  have hid : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ ι ↦ z) y := differentiableAt_id
  rw [hfl, fderiv_fun_add ((hd.fun_smul hid).fun_const_smul a) (hg.fun_const_smul G),
    fderiv_fun_const_smul (hd.fun_smul hid), fderiv_fun_const_smul hg]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul,
    trace_fderiv_smul hd hid, ← laplacian_eq_trace_fderiv_gradient]
  simp [fderiv_fun_id, LinearMap.trace_id, finrank_euclideanSpace, mul_comm (p y)]

/-- **The probability-flow equation along a Gaussian noising path.** With drift coefficient
`a = c′ / c` and Laplacian coefficient `b = s s′ - s² a`, the density satisfies the continuity
equation `∂ₜp = -div(p (a x - b ∇ log p))`. Neither coefficient has a sign restriction. -/
theorem hasDerivAt_smoothedDensity_path_neg_trace {c s : ℝ → ℝ} {c' s' t : ℝ}
    (hc : HasDerivAt c c' t) (hs : HasDerivAt s s' t)
    (hct : c t ≠ 0) (hst : s t ≠ 0) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r ↦ smoothedDensity μ₀ (c r) (s r) y)
      (-LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun x ↦ smoothedDensity μ₀ (c t) (s t) x •
          ((c' / c t) • x - (s t * s' - s t ^ 2 * c' / c t) •
            noisyScore μ₀ (c t) (s t) x)) y).toLinearMap) t := by
  refine (hasDerivAt_smoothedDensity_path hc hs hct hst y).congr_deriv ?_
  simp only [sub_eq_add_neg, ← neg_smul, trace_fderiv_smoothedDensity_smul_add_noisyScore]
  ring

/-- **Signal derivative of the smoothed density.** No moment condition on the data is required
away from zero signal. -/
theorem hasDerivAt_smoothedDensity_signal {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r ↦ smoothedDensity μ₀ r s y)
      (-(1 / c) * (Fintype.card ι * smoothedDensity μ₀ c s y +
        ⟪y, gradient (smoothedDensity μ₀ c s) y⟫) -
        (s ^ 2 / c) * Δ (smoothedDensity μ₀ c s) y) c := by
  exact (hasDerivAt_smoothedDensity_path (μ₀ := μ₀)
    (hasDerivAt_id c) (hasDerivAt_const c s) hc hs y).congr_deriv (by
      simp only [id_eq]
      ring)

/-! ### The named noising paths -/

/-- **The heat equation along a noise path.** With the signal level `c` held fixed, the smoothed
density along a differentiable noise level `σ` with `σ t ≠ 0` satisfies
`∂ₜp = σ t σ′ Δp = ((σ²)′ / 2) Δp` at every point. For `c = 1` this is the Fokker–Planck equation
of the variance-exploding path `(1, σ)`. Unlike `hasDerivAt_smoothedDensity_path`, this allows a
zero signal level. -/
theorem hasDerivAt_smoothedDensity_noisePath (c : ℝ) {σ : ℝ → ℝ} {σ' t : ℝ}
    (hσ : HasDerivAt σ σ' t) (hσt : σ t ≠ 0) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r ↦ smoothedDensity μ₀ c (σ r) y)
      (σ t * σ' * Δ (smoothedDensity μ₀ c (σ t)) y) t :=
  ((hasDerivAt_smoothedDensity_noise (c := c) hσt y).comp t hσ).congr_deriv (by ring)

variable {β : ℝ → ℝ} {t : ℝ}

/-- **The Fokker–Planck equation of the variance-preserving path.** At a time `t` where the
schedule `β` is integrable on `[0, t]`, strongly measurable near `t` and continuous at `t` (for
example, any continuous `β`), and `∫₀ᵗ β > 0`, the smoothed density `p` along the path
`(vpSignal β, vpNoise β)` satisfies `∂ₜp = (β t / 2) (∇·(y p) + Δp)` at every point, where
`∇·(y p) = d p + ⟪y, ∇p⟫`. This is the Fokker–Planck equation of the linear equation
`dX = -(β / 2) X dt + √β dB`: the drift coefficient is `-β t / 2` and the diffusion coefficient
is `β t`. -/
theorem hasDerivAt_smoothedDensity_vp (hβ : IntervalIntegrable β volume 0 t)
    (hm : StronglyMeasurableAtFilter β (𝓝 t)) (hc : ContinuousAt β t)
    (h : 0 < ∫ u in (0 : ℝ)..t, β u) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r ↦ smoothedDensity μ₀ (vpSignal β r) (vpNoise β r) y)
      (β t / 2 * (Fintype.card ι * smoothedDensity μ₀ (vpSignal β t) (vpNoise β t) y +
        ⟪y, gradient (smoothedDensity μ₀ (vpSignal β t) (vpNoise β t)) y⟫ +
        Δ (smoothedDensity μ₀ (vpSignal β t) (vpNoise β t)) y)) t := by
  have hσ := (vpNoise_pos h).ne'
  refine (hasDerivAt_smoothedDensity_path (hasDerivAt_vpSignal hβ hm hc)
    (hasDerivAt_vpNoise hβ hm hc h.ne') (vpSignal_pos β t).ne' hσ y).congr_deriv ?_
  rw [vpNoise_sq h.le]
  field_simp [(vpSignal_pos β t).ne']
  ring

/-- **The Fokker–Planck equation of the sub-variance-preserving path.** At a time `t` where the
schedule `β` is integrable on `[0, t]`, strongly measurable near `t` and continuous at `t` (for
example, any continuous `β`), and `∫₀ᵗ β ≠ 0`, the smoothed density `p` along the path with signal
level `α = vpSignal β` and noise level `1 - α²` satisfies
`∂ₜp = (β t / 2) (∇·(y p) + (1 - α⁴) Δp)` at every point, where `∇·(y p) = d p + ⟪y, ∇p⟫`: the
drift coefficient is `-β t / 2` and the diffusion coefficient is
`β t (1 - α⁴) = β t (1 - exp (-2 ∫₀ᵗ β))`. -/
theorem hasDerivAt_smoothedDensity_subVP (hβ : IntervalIntegrable β volume 0 t)
    (hm : StronglyMeasurableAtFilter β (𝓝 t)) (hc : ContinuousAt β t)
    (h : ∫ u in (0 : ℝ)..t, β u ≠ 0) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r ↦ smoothedDensity μ₀ (vpSignal β r) (1 - vpSignal β r ^ 2) y)
      (β t / 2 * (Fintype.card ι * smoothedDensity μ₀ (vpSignal β t) (1 - vpSignal β t ^ 2) y +
        ⟪y, gradient (smoothedDensity μ₀ (vpSignal β t) (1 - vpSignal β t ^ 2)) y⟫ +
        (1 - vpSignal β t ^ 4) * Δ (smoothedDensity μ₀ (vpSignal β t) (1 - vpSignal β t ^ 2)) y))
      t := by
  have hα := hasDerivAt_vpSignal hβ hm hc
  have hs : HasDerivAt (fun r ↦ 1 - vpSignal β r ^ 2) (β t * vpSignal β t ^ 2) t := by
    convert (hα.pow 2).const_sub 1 using 1
    push_cast
    ring
  refine (hasDerivAt_smoothedDensity_path hα hs (vpSignal_pos β t).ne'
    (one_sub_vpSignal_sq_ne_zero h) y).congr_deriv ?_
  field_simp [(vpSignal_pos β t).ne']
  ring

end TauCeti.Probability
