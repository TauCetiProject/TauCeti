/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrability and integration of Laplacians

The Laplacian of a compactly supported twice continuously differentiable function has integral
zero. More generally, an integrable `C²` scalar function whose Laplacian is bounded below by an
integrable function has an integrable Laplacian. Dilated cutoffs turn the one-sided
bound into a global mass bound. The Laplacian of an integrable `C²` function has integral zero.
These statements allow integrated Bochner estimates without
assuming derivative decay at infinity.

Green's first identity `∫ ⟪∇u, ∇v⟫ = -∫ v Δu` holds for a compactly supported `C¹` function `v`
and a function `u` that is `C²` near the support of `v`, with no condition on `u` at infinity. So
does its form for a continuous bilinear pairing `B` of vector-valued maps,
`∫ B (Δ u) v = -∫ ∑ᵢ B (∂ᵢ u) (∂ᵢ v)`.
-/

public section

namespace TauCeti

open MeasureTheory Filter Metric
open scoped ContDiff Laplacian Gradient InnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F}

/-- The integral of the Laplacian of a compactly supported `C²` function vanishes. -/
theorem integral_laplacian_eq_zero_of_hasCompactSupport (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : ∫ x, Δ f x ∂μ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hd := hf.fderiv_right (m := 1) (by norm_num)
  have hi (i) : Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) μ :=
    (((hd.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        ((hc.fderiv_apply (𝕜 := ℝ) (b i)).fderiv_apply (𝕜 := ℝ) (b i))
  simp_rw [laplacian_eq_sum_fderiv_fderiv_apply b (hd.differentiable one_ne_zero _)]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  apply Finset.sum_eq_zero
  intro i _
  exact integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (hd.clm_apply contDiff_const) (hc.fderiv_apply (𝕜 := ℝ) (b i)) (b i)

/-- **Green's first identity for a bilinear pairing.** For a continuous bilinear map `B`, an
orthonormal basis `b`, a compactly supported `C¹` map `v` and a map `u` that is `C²` at every
point of the support of `v`, `∫ B (Δ u) v = -∫ ∑ᵢ B (∂_{bᵢ} u) (∂_{bᵢ} v)`. Nothing is assumed
about `u` away from the support of `v`. -/
theorem integral_bilinear_laplacian_eq_neg_integral_sum_fderiv {V W ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (B : F →L[ℝ] V →L[ℝ] W) {u : E → F} {v : E → V}
    (hu : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 u x) (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) :
    ∫ x, B (Δ u x) (v x) ∂μ = -∫ x, ∑ i, B (fderiv ℝ u x (b i)) (fderiv ℝ v x (b i)) ∂μ := by
  -- Replace `u` by a globally `C²` map `u₁` agreeing with it near the support of `v`.
  obtain ⟨u₁, hu₁, -, hu₁u⟩ := hvc.isCompact.exists_contDiff_eventuallyEq 2 hu
  have hΔ (x : E) :
      B (Δ u x) (v x) = ∑ i, B (fderiv ℝ (fderiv ℝ u₁) x (b i) (b i)) (v x) := by
    by_cases hx : x ∈ tsupport v
    · rw [← (InnerProductSpace.laplacian_congr_nhds (hu₁u x hx)).self_of_nhds,
        congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u₁ b) x,
        map_sum]
      simp [iteratedFDeriv_two_apply]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hd (x : E) : ∑ i, B (fderiv ℝ u x (b i)) (fderiv ℝ v x (b i)) =
      ∑ i, B (fderiv ℝ u₁ x (b i)) (fderiv ℝ v x (b i)) := by
    by_cases hx : x ∈ tsupport v
    · rw [(hu₁u x hx).fderiv_eq]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have hv0 (x : E) (hx : x ∉ tsupport v) : v x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp_rw [hΔ, hd]
  rw [integral_finsetSum _ fun i _ ↦ integrable_bilinear_of_forall_notMem_tsupport_eq_zero B hvc
      (hu₁.continuous_fderiv_fderiv_apply le_rfl (b i) (b i)) hv.continuous hv0,
    integral_finsetSum _ fun i _ ↦ integrable_bilinear_of_forall_notMem_tsupport_eq_zero B hvc
      ((hu₁.continuous_fderiv two_ne_zero).clm_apply continuous_const)
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx],
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_bilinear_fderiv_apply_eq_neg_integral_fderiv_fderiv_apply B
    (fun x _ ↦ hu₁.contDiffAt) hv hvc (b i) (b i), neg_neg]

/-- **Green's first identity against a compactly supported function.** For a compactly supported
`C¹` function `v` and a function `u` that is `C²` at every point of the support of `v`,
`∫ ⟪∇u, ∇v⟫ = -∫ v Δu`. No integrability or decay of `u` is needed, and nothing is assumed about
`u` away from the support of `v`. -/
theorem integral_inner_gradient_eq_neg_integral_mul_laplacian {u v : E → ℝ}
    (hu : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 u x) (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    ∫ x, ⟪∇ u x, ∇ v x⟫_ℝ ∂μ = -∫ x, v x * Δ u x ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have hinner (x) : ⟪∇ u x, ∇ v x⟫_ℝ = ∑ i, fderiv ℝ u x (b i) * fderiv ℝ v x (b i) := by
    rw [← b.sum_inner_mul_inner (∇ u x) (∇ v x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm (∇ v x), inner_gradient_left]
  have h := integral_bilinear_laplacian_eq_neg_integral_sum_fderiv (μ := μ) b
    (ContinuousLinearMap.mul ℝ ℝ) hu hv hvc
  simp only [ContinuousLinearMap.mul_apply'] at h
  simp_rw [hinner, mul_comm (v _), h, neg_neg]

/-- On a ball, the Laplacian of a `C²` function plus an integrable function is integrable. -/
private theorem integrableOn_laplacian_add_ball {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hgi : Integrable g μ) (r : ℝ) : IntegrableOn (fun x ↦ Δ f x + g x) (ball 0 r) μ :=
  ((hf.continuous_laplacian.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall).add hgi.integrableOn

/-- The mass of `Δ f + g` on a ball is bounded using a cutoff `χ` that is `1` on the ball and
whose Laplacian is at most `C / R ^ 2`, when `Δ f + g` is nonnegative: both derivatives move to
the cutoff by Green's identity, so no first-derivative integrability is needed. -/
private theorem integral_ball_laplacian_add_le {f g χ : E → ℝ} {C R : ℝ}
    (hf : ContDiff ℝ 2 f) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hle : ∀ x, -g x ≤ Δ f x) (hC0 : 0 ≤ C) (hR : 1 ≤ R) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ1 : ∀ x, ‖x‖ < R → χ =ᶠ[nhds x] fun _ ↦ 1)
    (hΔ : ∀ x, ‖Δ χ x‖ ≤ C / R ^ 2) (hχrange : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in ball 0 R, (Δ f x + g x) ∂μ ≤ C * (∫ x, ‖f x‖ ∂μ) + ∫ x, ‖g x‖ ∂μ := by
  let k := fun x ↦ Δ f x + g x
  have hk0 : ∀ x, 0 ≤ k x := fun x ↦ by dsimp [k]; linarith [hle x]
  have hχg : Integrable (fun x ↦ χ x * g x) μ :=
    hgi.bdd_mul hχ.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχrange x).1]
      exact (hχrange x).2)
  have hχΔ : Integrable (fun x ↦ χ x * Δ f x) μ :=
    (hχ.continuous.mul hf.continuous_laplacian).integrable_of_hasCompactSupport hχc.mul_right
  have hχk : Integrable (fun x ↦ χ x * k x) μ := by
    simpa only [k, mul_add, Pi.add_def] using hχΔ.add hχg
  have hΔf : Integrable (fun x ↦ Δ χ x * f x) μ :=
    ((hχ.of_le (by simp)).continuous_laplacian.mul hf.continuous)
      |>.integrable_of_hasCompactSupport hχc.laplacian.mul_right
  have hgreen : ∫ x, χ x * Δ f x ∂μ = ∫ x, Δ χ x * f x ∂μ := by
    let φ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
      ⟨χ, hχ.of_le (by simp), hχc, Set.subset_univ _⟩
    exact (hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ).symm
  have hbound (x : E) : Δ χ x * f x ≤ C * ‖f x‖ := by
    calc
      Δ χ x * f x ≤ ‖Δ χ x‖ * ‖f x‖ := by
        simpa only [Real.norm_eq_abs, abs_mul] using le_abs_self (Δ χ x * f x)
      _ ≤ C * ‖f x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (hΔ x).trans (div_le_self hC0 (one_le_pow₀ hR))
  calc
    ∫ x in ball 0 R, k x ∂μ ≤ ∫ x, χ x * k x ∂μ := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_mono
        ((integrableOn_laplacian_add_ball hf hgi R).integrable_indicator measurableSet_ball) hχk
      intro x
      by_cases hx : x ∈ ball (0 : E) R
      · simp only [Set.indicator_of_mem hx, (hχ1 x (mem_ball_zero_iff.mp hx)).self_of_nhds,
          one_mul]
        exact le_rfl
      · simp only [Set.indicator_of_notMem hx]
        exact mul_nonneg (hχrange x).1 (hk0 x)
    _ = (∫ x, Δ χ x * f x ∂μ) + ∫ x, χ x * g x ∂μ := by
      simp_rw [k, mul_add]
      rw [integral_add hχΔ hχg, hgreen]
    _ ≤ (∫ x, C * ‖f x‖ ∂μ) + ∫ x, ‖g x‖ ∂μ := by
      apply add_le_add (integral_mono hΔf (hfi.norm.const_mul C) hbound)
      apply integral_mono hχg hgi.norm
      intro x
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (hχrange x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχrange x).2)
    _ = _ := by rw [integral_const_mul]

/-- An integrable `C²` function with an integrable lower bound on its Laplacian has
an integrable Laplacian. No bounds on its first derivatives at infinity are required. -/
theorem integrable_laplacian_of_integrable_of_le {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hle : ∀ x, -g x ≤ Δ f x) : Integrable (Δ f) μ := by
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  have hC0 : 0 ≤ C := by
    obtain ⟨χ, -, -, -, -, -, hΔ, -⟩ := hC 1 zero_lt_one
    simpa using (norm_nonneg (Δ χ 0)).trans (hΔ 0)
  have hR : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  -- Bound the mass on expanding balls by the same constant, using nonnegative cutoffs.
  have hki : Integrable (fun x ↦ Δ f x + g x) μ := by
    apply (aecover_ball (μ := μ) (x := (0 : E)) hR).integrable_of_integral_bounded_of_nonneg_ae
        (C * (∫ x, ‖f x‖ ∂μ) + ∫ x, ‖g x‖ ∂μ)
        (fun n ↦ integrableOn_laplacian_add_ball hf hgi (n + 1))
        (ae_of_all μ fun x ↦ by linarith [hle x])
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨χ, hχ, hχc, hχ1, -, -, hΔ, hχrange⟩ := hC (n + 1) (by positivity)
    exact integral_ball_laplacian_add_le hf hfi hgi hle hC0
      (by simp) hχ hχc hχ1 hΔ hχrange
  simpa only [Pi.sub_def, add_sub_cancel_right] using hki.sub hgi

/-- The Laplacian of an integrable `C²` function has integral zero. No decay of its first
derivatives at infinity is required: against the dilated cutoffs `χ_R`, both derivatives move to
the cutoff, whose Laplacian is `O(R⁻²)`. -/
theorem integral_laplacian_eq_zero_of_integrable {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hfi : Integrable f μ) : ∫ x, Δ f x ∂μ = 0 := by
  by_cases hΔ : Integrable (Δ f) μ
  swap
  · exact integral_undef hΔ
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  choose χ hχ hχc hχ1 _ _ hΔχ hχr using fun n : ℕ ↦ hC (n + 1) (by positivity)
  -- `∫ χₙ Δf → ∫ Δf` by dominated convergence, since `χₙ = 1` on the ball of radius `n + 1`.
  have h₁ : Tendsto (fun n ↦ ∫ x, χ n x * Δ f x ∂μ) atTop (𝓝 (∫ x, Δ f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Δ f x‖)
      (fun n ↦ (hχ n).continuous.aestronglyMeasurable.mul hΔ.aestronglyMeasurable) hΔ.norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχr n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχr n x).2
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [(hχ1 n x (by linarith)).self_of_nhds, one_mul]
  -- By Green's identity `∫ χₙ Δf = ∫ Δχₙ f`, which is at most `C / (n + 1)² ∫ ‖f‖`.
  have h₂ : Tendsto (fun n ↦ ∫ x, χ n x * Δ f x ∂μ) atTop (𝓝 0) := by
    have hgreen (n : ℕ) : ∫ x, χ n x * Δ f x ∂μ = ∫ x, Δ (χ n) x * f x ∂μ := by
      let φ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
        ⟨χ n, (hχ n).of_le (by simp), hχc n, Set.subset_univ _⟩
      exact (hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ).symm
    have hle (n : ℕ) : ‖∫ x, χ n x * Δ f x ∂μ‖ ≤ C * (∫ x, ‖f x‖ ∂μ) / ((n : ℝ) + 1) ^ 2 := by
      rw [hgreen, mul_div_right_comm, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hΔχ n x) (norm_nonneg _)
    refine squeeze_zero_norm hle (tendsto_const_nhds.div_atTop ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique h₁ h₂

end TauCeti
