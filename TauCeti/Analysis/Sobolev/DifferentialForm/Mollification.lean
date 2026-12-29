/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.WeakExtDeriv
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.DifferentialForm.LocallyIntegrable

/-!
# Interior mollification of weak exterior derivatives

Testing against a reflected translate of the kernel shows that mollification commutes with
the exterior derivative in the interior. As in the convolution formula for the distributional
Laplacian in `TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution`, a local cutoff lets
us differentiate the convolution without integrability assumptions outside the domain.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Convolution

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {Ω : Opens V} {k : ℕ}
  {u : V → Covector V k} {w : V → Covector V (k + 1)}

/-- Interior mollification commutes with the weak exterior derivative. It suffices that `Ω`
contains the support of the reflected translate of the kernel at `x`. -/
theorem HasWeakExtDerivOn.extDeriv_convolution_left [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [SFinite μ] (h : HasWeakExtDerivOn μ Ω u w)
    {ρ : V → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (x : V) (hx : ∀ t ∈ tsupport ρ, x - t ∈ Ω) :
    extDeriv (fun y ↦ ((ρ ⋆[lsmul ℝ ℝ, μ] u) y).ofCovector) x =
      ((ρ ⋆[lsmul ℝ ℝ, μ] w) x).ofCovector := by
  -- Cache the operator-space instances as in HasWeakExtDerivOn.contDiffOn_smul.
  let : NormedAddCommGroup (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  have hconv {j : ℕ} (f : V → Covector V j) :
      (fun y ↦ ((ρ ⋆[lsmul ℝ ℝ, μ] f) y).ofCovector) =
        ρ ⋆[lsmul ℝ ℝ, μ] (fun y ↦ (f y).ofCovector) := by
    funext y
    simp only [convolution_lsmul_swap, ← Covector.ofCovectorL_apply,
      ← ContinuousLinearEquiv.integral_comp_comm, map_smul]
  let L := lsmul ℝ ℝ (E := V [⋀^Fin k]→L[ℝ] ℝ)
  obtain ⟨δ, hu', heq⟩ := hc.exists_convolution_eventuallyEq_indicator_cthickening L
    Ω.isOpen h.locallyIntegrableOn.covector_ofCovector hx
  set K := Metric.cthickening δ ((x - ·) '' tsupport ρ)
  have hd := (hc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) hu' x).fderiv
  have hi := ((hc.fderiv ℝ).convolutionExists_left (𝕜 := ℝ)
    (F := V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) (L.precompL V)
    (hρ.continuous_fderiv (by simp)) hu' x).integrable_swap
  have ht := h.integral_smul_ofCovector (reflectTranslateTestFunction ρ x hρ hc hx)
  -- Pass alternation through the integral of the differentiated kernel.
  rw [hconv u, extDeriv, heq.fderiv_eq, hd, convolution_eq_swap]
  rw [← alternatizeUncurryFinCLM_apply,
    ← (alternatizeUncurryFinCLM ℝ V ℝ (n := k)).integral_comp_comm (𝕜 := ℝ) hi]
  simp only [reflectTranslateTestFunction_apply, fderiv_reflectTranslateTestFunction] at ht
  rw [congrFun (hconv w) x, convolution_lsmul_swap, ht, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [← alternatizeUncurryFinCLM_apply, ← map_neg]
  congr 1
  ext v
  by_cases hy : x - y ∈ tsupport ρ
  · have hyK : y ∈ K := Metric.self_subset_cthickening _ ⟨x - y, hy, sub_sub_cancel x y⟩
    simp [L, Set.indicator_of_mem hyK]
  · simp [L, fderiv_of_notMem_tsupport ℝ hy]

end TauCeti
