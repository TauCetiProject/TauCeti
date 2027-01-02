/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Distance
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.StochasticOrder.Strassen

/-!
# Martingale kernels and convex order

Conditional Jensen gives convex order for a martingale transition and increasing convex
order for a submartingale transition. A finite first moment at the output already gives
conditional integrability almost everywhere. In the martingale case it also gives a finite
first moment at the input.

For the converse on compact supports it suffices to bound the output law alone. Testing
convex order with distance to a closed convex set shows that the input law is carried
by the convex hull of the output support. The compact dilation theorem then applies.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {μ ν : Measure ℝ} {κ : Kernel ℝ ℝ}

/-- Apply Jensen to the transition from each starting point. It suffices to compare the
test function at that point to its value at the conditional mean. -/
private theorem integral_le_of_le_conditional_mean
    (hκ : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x))
    (hν : Integrable id (κ ∘ₘ μ)) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφμ : Integrable φ μ) (hφν : Integrable φ (κ ∘ₘ μ))
    (h : ∀ᵐ x ∂μ, φ x ≤ φ (∫ y, y ∂κ x)) :
    ∫ x, φ x ∂μ ≤ ∫ y, φ y ∂(κ ∘ₘ μ) := by
  rw [Measure.integral_bind κ.aemeasurable hφν]
  refine integral_mono_ae hφμ (Measure.integrable_integral_bind κ.aemeasurable hφν) ?_
  filter_upwards [hκ, h, Measure.ae_integrable_of_integrable_comp hν,
    Measure.ae_integrable_of_integrable_comp hφν] with x hprob hx hi hiφ
  exact hx.trans (hφ.map_integral_le (ConvexOn.continuousOn isOpen_univ hφ) isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) hi hiφ)

/-- A martingale transition with integrable output increases convex order. -/
theorem convexOrderLE_of_martingale_kernel (hκ : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x))
    (hν : Integrable id (κ ∘ₘ μ)) (h : ∀ᵐ x ∂μ, ∫ y, y ∂κ x = x) :
    ConvexOrderLE μ (κ ∘ₘ μ) := by
  rw [convexOrderLE_def]
  refine ⟨(Measure.integrable_integral_bind κ.aemeasurable hν).congr h, hν, ?_⟩
  intro φ hφ hφμ hφν
  exact integral_le_of_le_conditional_mean hκ hν hφ hφμ hφν
    (h.mono fun _ hx ↦ (congrArg φ hx).symm.le)

/-- A submartingale transition with integrable marginals increases increasing convex order. -/
theorem increasingConvexOrderLE_of_submartingale_kernel
    (hκ : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x))
    (hμ : Integrable id μ) (hν : Integrable id (κ ∘ₘ μ))
    (h : ∀ᵐ x ∂μ, x ≤ ∫ y, y ∂κ x) :
    IncreasingConvexOrderLE μ (κ ∘ₘ μ) := by
  rw [increasingConvexOrderLE_def]
  refine ⟨hμ, hν, fun _ hm hφ hφμ hφν ↦ ?_⟩
  exact integral_le_of_le_conditional_mean hκ hν hφ hφμ hφν (h.mono fun _ hx ↦ hm hx)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A closed convex set carrying the upper law of a convex order also carries the lower law. -/
theorem ConvexOrderLE.ae_mem_of_isClosed_of_convex (h : ConvexOrderLE μ ν) {s : Set ℝ}
    (hs : IsClosed s) (hc : Convex ℝ s) (hν : ∀ᵐ x ∂ν, x ∈ s) :
    ∀ᵐ x ∂μ, x ∈ s := by
  have hz : (fun x ↦ Metric.infDist x s) =ᵐ[ν] fun _ ↦ 0 :=
    hν.mono fun _ hx ↦ Metric.infDist_zero_of_mem hx
  obtain ⟨hi, hle⟩ := h.integrable_and_integral_le hc.convexOn_infDist
    ((integrable_const _).congr hz.symm)
  rw [integral_congr_ae hz, integral_zero] at hle
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Metric.infDist_nonneg) hi).mp
    (le_antisymm hle (integral_nonneg fun _ ↦ Metric.infDist_nonneg))
  exact h0.mono fun _ hx ↦ (hs.mem_iff_infDist_zero hν.exists).mpr hx

/-- **Compact Strassen theorem on the line.** Only the upper law needs a compact carrier,
which need not be convex. The lower law and the kernel can use its convex hull. -/
theorem convexOrderLE_iff_exists_martingale_kernel_of_isCompact {K : Set ℝ} (hK : IsCompact K)
    (hν : ∀ᵐ x ∂ν, x ∈ K) :
    ConvexOrderLE μ ν ↔ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ν = κ ∘ₘ μ ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂κ x = x := by
  have hC : IsCompact (convexHull ℝ K) := hK.convexHull
  have hνC : ∀ᵐ x ∂ν, x ∈ convexHull ℝ K := hν.mono fun _ hx ↦ subset_convexHull ℝ K hx
  have hint {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ convexHull ℝ K)
      {φ : ℝ → ℝ} (hφ : Continuous φ) : Integrable φ ρ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hρ]
    exact hφ.continuousOn.integrableOn_compact hC
  constructor
  · intro h
    have hμC := h.ae_mem_of_isClosed_of_convex hC.isClosed (convex_convexHull ℝ K) hνC
    obtain ⟨D, hD, rfl, _, hmean⟩ := exists_dilation_of_convexOrder hC μ ν hμC hνC
      (fun _ hψ hc ↦ h.integral_le hψ (hint hμC hc) (hint hνC hc))
    exact ⟨D, hD, rfl, (Measure.ae_integrable_of_integrable_comp h.integrable_right).and hmean⟩
  · rintro ⟨D, hD, rfl, hm⟩
    exact convexOrderLE_of_martingale_kernel (.of_forall fun _ ↦ inferInstance)
      (hint hνC continuous_id) (hm.mono fun _ hx ↦ hx.2)

end TauCeti
