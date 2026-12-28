/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# A point is removable for the distributional Laplacian of a continuous function

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` of dimension at
least two, let `p` be a point, and let `u` be continuous on `Ω` and of class `C²` on `Ω \ {p}`. If
the pointwise Laplacian `Δ u` is locally integrable on `Ω`, then it is the distributional Laplacian
of `u` on all of `Ω`: for every test function `φ` on `Ω`,

`∫ Δφ • u = ∫ φ • Δu`.

No bound on the derivatives of `u` near `p` is needed. The statement fails in dimension one, where
`|x|` has distributional Laplacian `2δ₀`, and it can fail for unbounded `u`: the logarithm in the
plane and the Newtonian kernels in higher dimension are, up to constants, fundamental solutions of
the Laplacian.

For the proof, cut `φ` off on the ball of radius `2r` about `p`. The error is
`∫ Δ(ρ φ) • (u - u p)`, where `ρ` is the cutoff. The Laplacian of `ρ φ` is `O(r⁻²)`, the ball has
measure `O(r²)` since the dimension is at least two, and `u - u p` tends to zero on it.

## Main results

* `ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian_of_continuousOn`: the
  removability.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {u : E → F} {p : E}

/-- **Cutoffs of a test function at a point.** There are a constant `K` and, for every radius
`0 < r ≤ 1`, a smooth `ρ` with values in `[0, 1]`, equal to `1` near `p` and to `0` off the ball of
radius `2r`, such that `Δ (ρ φ)` is bounded by `K / r²` and vanishes off that ball. -/
private theorem exists_cutoff_norm_laplacian_mul_le (φ : 𝓓(Ω, ℝ)) (p : E) :
    ∃ K : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧
      (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧ ρ =ᶠ[𝓝 p] (fun _ ↦ 1) ∧
      (∀ x, 2 * r < dist x p → ρ x = 0) ∧
      (∀ x, 2 * r < dist x p → Δ (fun y ↦ ρ y * φ y) x = 0) ∧
      ∀ x, ‖Δ (fun y ↦ ρ y * φ y) x‖ ≤ K / r ^ 2 := by
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨M₀, hM₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨M₁, hM₁⟩ := (hφ.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨M₂, hM₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support
    φ.hasCompactSupport.laplacian
  have h₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ p)
  have hC0 : 0 ≤ C := by
    obtain ⟨χ, -, -, -, -, hd, -⟩ := hC 1 one_pos
    simpa using (norm_nonneg _).trans (hd 0)
  refine ⟨M₂ + 2 * (C * M₁) + M₀ * C, fun r hr hr1 ↦ ?_⟩
  obtain ⟨χ, hχ, -, hχ1, hχ0, hχd, hχΔ, hχI⟩ := hC r hr
  have hzero (x : E) (hx : 2 * r < dist x p) : (fun y ↦ χ (y - p)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    (continuous_sub_right p).continuousAt.eventually (hχ0 _ (by rwa [← dist_eq_norm]))
  have hρ : ContDiff ℝ ∞ fun x ↦ χ (x - p) := hχ.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun x ↦ χ (x - p), hρ, fun x ↦ hχI _,
    (continuous_sub_right p).continuousAt.eventually (hχ1 _ (by simpa using hr)),
    fun x hx ↦ (hzero x hx).self_of_nhds, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have h : (fun y ↦ χ (y - p) * φ y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      (hzero x hx).mono fun y hy ↦ by simp only [hy, zero_mul]
    rw [(laplacian_congr_nhds h).self_of_nhds, laplacian_const, Pi.zero_apply]
  · have hΔ : Δ (fun y ↦ χ (y - p)) x = Δ χ (x - p) := by
      simpa only [sub_eq_add_neg] using congrFun (laplacian_comp_add_right χ (-p)) x
    have hr2 : r ^ 2 ≤ r := by nlinarith
    have hχ1' : ‖χ (x - p)‖ ≤ 1 / r ^ 2 := by
      rw [Real.norm_of_nonneg (hχI _).1]
      exact (hχI _).2.trans ((one_le_div (by positivity)).2 (hr2.trans hr1))
    have hd : ‖fderiv ℝ (fun y ↦ χ (y - p)) x‖ ≤ C / r ^ 2 := by
      rw [fderiv_comp_sub]
      exact (hχd _).trans (div_le_div_of_nonneg_left hC0 (by positivity) hr2)
    refine ((hρ.of_le (by simp)).contDiffAt.norm_laplacian_fun_mul_le hφ.contDiffAt).trans ?_
    rw [hΔ]
    calc _ ≤ 1 / r ^ 2 * M₂ + 2 * (C / r ^ 2 * M₁) + M₀ * (C / r ^ 2) := by
          gcongr
          exacts [hM₂ x, hM₁ x, hM₀ x, hχΔ _]
      _ = (M₂ + 2 * (C * M₁) + M₀ * C) / r ^ 2 := by ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Green's identity against `(1 - ρ) φ`, which is supported away from `p` when `ρ = 1` near `p`. -/
private theorem integral_one_sub_smul_laplacian_eq (hu : ContDiffOn ℝ 2 u (Ω \ {p}))
    (hloc : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ)) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ1 : ρ =ᶠ[𝓝 p] fun _ ↦ 1) :
    ∫ x, (1 - ρ x) • (φ x • Δ u x) ∂μ =
      ∫ x, Δ (φ : E → ℝ) x • u x ∂μ - ∫ x, Δ (fun y ↦ ρ y * φ y) x • u x ∂μ := by
  let Ω' : Opens E := ⟨(Ω : Set E) \ {p}, Ω.isOpen.sdiff isClosed_singleton⟩
  let χ : 𝓓(Ω, ℝ) := ⟨fun x ↦ ρ x * φ x, hρ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  have hχ : (χ : E → ℝ) = fun x ↦ ρ x * φ x := TestFunction.coe_mk
  have hψp : p ∉ tsupport ((φ - χ : 𝓓(Ω, ℝ)) : E → ℝ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hρ1] with x hx
    simp [hχ, hx]
  let ψ : 𝓓(Ω', ℝ) := ⟨(φ - χ : 𝓓(Ω, ℝ)), (φ - χ).contDiff, (φ - χ).hasCompactSupport,
    fun x hx ↦ ⟨(φ - χ).tsupport_subset hx, fun h ↦ hψp (h ▸ hx)⟩⟩
  have hψ : (ψ : E → ℝ) = (φ : E → ℝ) - (χ : E → ℝ) := by
    rw [show (ψ : E → ℝ) = ((φ - χ : 𝓓(Ω, ℝ)) : E → ℝ) from TestFunction.coe_mk,
      FunLike.coe_sub]
  have hψΔ (x : E) : Δ (ψ : E → ℝ) x = Δ (φ : E → ℝ) x - Δ (χ : E → ℝ) x := by
    rw [hψ, ((φ.contDiff.of_le (by simp)).contDiffAt).laplacian_sub
      ((χ.contDiff.of_le (by simp)).contDiffAt)]
  have h := ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) (Ω := Ω') hu ψ
  simp only [hψΔ, sub_smul] at h
  rw [integral_sub (φ.integrable_laplacian_smul (by simp) hloc)
    (χ.integrable_laplacian_smul (by simp) hloc), hχ] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hψ, hχ, Pi.sub_apply, smul_smul]
  congr 1
  ring

/-- The case of a function vanishing at the exceptional point. -/
private theorem integral_laplacian_smul_eq_of_apply_eq_zero (hE : 2 ≤ Module.finrank ℝ E)
    (hp : p ∈ Ω) (hu : ContDiffOn ℝ 2 u (Ω \ {p})) (hc : ContinuousOn u Ω)
    (hΔ : LocallyIntegrableOn (Δ u) Ω μ) (h0 : u p = 0) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, φ x • Δ u x ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨K, hK⟩ := exists_cutoff_norm_laplacian_mul_le φ p
  let r : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := Nat.one_div_pos_of_nat
  have hr1 (j : ℕ) : r j ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ρ hρ hρ01 hρ1 hρ0 hΔ0 hΔK using fun j ↦ hK (r j) (hr j) (hr1 j)
  have herr := tendsto_integral_smul_of_norm_le_div_sq μ hE
    (by simpa only [ContinuousAt, h0] using hc.continuousAt (Ω.isOpen.mem_nhds hp)) hr hr0 hΔK hΔ0
  have hlim := tendsto_integral_one_sub_smul (measure_singleton p) hr0
    (fun j ↦ (hρ j).continuous.aestronglyMeasurable) hρ01 hρ0 (φ.integrable_smul hΔ)
  refine tendsto_nhds_unique ?_ hlim
  simp_rw [integral_one_sub_smul_laplacian_eq hu
    (hc.locallyIntegrableOn Ω.isOpen.measurableSet) φ (hρ _) (hρ1 _)]
  simpa using tendsto_const_nhds.sub herr

/-- **A point is removable for the distributional Laplacian of a continuous function.** In dimension
at least two, let `u` be continuous on the open set `Ω` and of class `C²` on `Ω \ {p}`, with `Δ u`
locally integrable on `Ω`. Then `∫ Δφ • u = ∫ φ • Δu` for every test function `φ` on `Ω`: the
distributional Laplacian of `u` on `Ω` is its pointwise Laplacian, with no mass at `p`. -/
theorem _root_.ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian_of_continuousOn
    (hE : 2 ≤ Module.finrank ℝ E) (hu : ContDiffOn ℝ 2 u (Ω \ {p})) (hc : ContinuousOn u Ω)
    (hΔ : LocallyIntegrableOn (Δ u) Ω μ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, φ x • Δ u x ∂μ := by
  by_cases hp : p ∈ Ω
  swap
  · rw [sdiff_singleton_eq_self (by simpa using hp)] at hu
    exact hu.integral_laplacian_smul_eq_integral_smul_laplacian φ
  -- Subtract the constant `u p`, which changes neither side.
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hΔv : Δ (fun x ↦ u x - u p) = Δ u := by
    funext x
    have hd : fderiv ℝ (fun x ↦ u x - u p) = fderiv ℝ u := funext fun y ↦ fderiv_sub_const _
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply, hd]
  have h := integral_laplacian_smul_eq_of_apply_eq_zero (μ := μ) (u := fun x ↦ u x - u p) hE hp
    (hu.sub contDiffOn_const) (hc.sub continuousOn_const) (hΔv ▸ hΔ) (sub_self _) φ
  rw [hΔv] at h
  rw [← h]
  by_cases hF : CompleteSpace F
  swap
  · rw [integral_of_not_completeSpace hF, integral_of_not_completeSpace hF]
  simp only [smul_sub]
  rw [integral_sub
    (φ.integrable_laplacian_smul (by simp) (hc.locallyIntegrableOn Ω.isOpen.measurableSet))
    ((hφ.continuous_laplacian.integrable_of_hasCompactSupport
      φ.hasCompactSupport.laplacian).smul_const _), integral_smul_const,
    integral_laplacian_eq_zero_of_hasCompactSupport hφ φ.hasCompactSupport, zero_smul, sub_zero]

end TauCeti
