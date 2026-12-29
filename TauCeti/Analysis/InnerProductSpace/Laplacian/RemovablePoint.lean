/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.Support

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

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Green's identity against `(1 - ρ) φ`, which is supported away from `p` when `ρ = 1` near `p`. -/
private theorem integral_one_sub_smul_laplacian_eq (hu : ContDiffOn ℝ 2 u (Ω \ {p}))
    (hloc : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ)) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ1 : ρ =ᶠ[𝓝 p] fun _ ↦ 1) :
    ∫ x, (1 - ρ x) • (φ x • Δ u x) ∂μ =
      ∫ x, Δ (φ : E → ℝ) x • u x ∂μ - ∫ x, Δ (fun y ↦ ρ y * φ y) x • u x ∂μ := by
  let Ω' : Opens E := ⟨(Ω : Set E) \ {p}, Ω.isOpen.sdiff isClosed_singleton⟩
  let χ : 𝓓(Ω, ℝ) := TestFunction.smulLeftCLM Ω ℝ ⊤ ρ φ
  have hχ : (χ : E → ℝ) = fun x ↦ ρ x * φ x := TestFunction.smulLeftCLM_apply hρ φ
  have hsub : ((φ - χ : 𝓓(Ω, ℝ)) : E → ℝ) = fun x ↦ (1 - ρ x) • φ x := by
    funext x
    simp [hχ, sub_mul]
  let ψ : 𝓓(Ω', ℝ) := ⟨(φ - χ : 𝓓(Ω, ℝ)), (φ - χ).contDiff, (φ - χ).hasCompactSupport,
    hsub ▸ tsupport_one_sub_smul_subset_sdiff_singleton φ.tsupport_subset hρ1⟩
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
  obtain ⟨K, hK⟩ := (φ.contDiff.of_le (by simp)).exists_cutoff_norm_laplacian_mul_le
    φ.hasCompactSupport p
  let r : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := Nat.one_div_pos_of_nat
  have hr1 (j : ℕ) : r j ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ρ hρ hρ01 hρ1 hρ0 hΔ0 hΔK using fun j ↦ hK (r j) (hr j) (hr1 j)
  have herr := μ.tendsto_integral_smul_of_norm_le_div_sq hE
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
