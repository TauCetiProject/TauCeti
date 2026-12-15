/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite representability and Lᵖ comparisons

An Lᵖ comparison between two functions with values in a finite-dimensional space can be
tested after composition with every continuous linear map into a space in which it is
finitely representable. Almost isometric embeddings and passage to the limit preserve the
comparison constant exactly. The functions may have different domains and exponents.

This gives a common transfer argument for finite vector-valued tests, including finite
martingale transforms and randomized inequalities. Neither the measures nor the comparison
constant need be finite, and the endpoint exponents are allowed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, finite representability and martingale inequalities.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TauCeti

variable {𝕜 E F Ω Ω' : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {p q C : ℝ≥0∞}

/-- In a finite-dimensional space finitely representable in `F`, an Lᵖ comparison follows
from the same comparison after every continuous linear map into `F`, with no change in
the constant. The two functions may have different measure spaces and exponents. -/
theorem FinitelyRepresentable.eLpNorm_le_of_forall_comp [FiniteDimensional 𝕜 E]
    (h : FinitelyRepresentable 𝕜 E F) {f : Ω → E} {g : Ω' → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (hF : ∀ T : E →L[𝕜] F,
      eLpNorm (T ∘ f) p μ ≤ C * eLpNorm (T ∘ g) q ν) :
    eLpNorm f p μ ≤ C * eLpNorm g q ν := by
  have happrox (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
      eLpNorm f p μ ≤ ENNReal.ofReal ((1 - ε)⁻¹ * (1 + ε)) *
        (C * eLpNorm g q ν) := by
    obtain ⟨T, hT⟩ := h.exists_continuousLinearMap ⊤ hε
    let e := LinearIsometryEquiv.ofTop E (⊤ : Submodule 𝕜 E) rfl
    let U : E →L[𝕜] F := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hU (x : E) : (1 - ε) * ‖x‖ ≤ ‖U x‖ ∧ ‖U x‖ ≤ (1 + ε) * ‖x‖ := by
      simpa [U] using hT (e.symm x)
    have hlo := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf
      (ae_of_all μ fun ω ↦ (le_inv_mul_iff₀ (by linarith : 0 < 1 - ε)).2
        (hU (f ω)).1) p
    have hhi := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (U.continuous.comp_aestronglyMeasurable hg)
      (ae_of_all ν fun ω ↦ (hU (g ω)).2) q
    calc
      _ ≤ ENNReal.ofReal (1 - ε)⁻¹ * eLpNorm (U ∘ f) p μ := hlo
      _ ≤ ENNReal.ofReal (1 - ε)⁻¹ * (C * eLpNorm (U ∘ g) q ν) := by
        gcongr
        exact hF U
      _ ≤ ENNReal.ofReal (1 - ε)⁻¹ * (C *
          (ENNReal.ofReal (1 + ε) * eLpNorm g q ν)) := by
        gcongr
        exact hhi
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ac_rfl
  have ht : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 - ε)⁻¹ * (1 + ε)))
      (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (1 - ε)⁻¹ * (1 + ε)) 0 := by
      fun_prop (disch := norm_num)
    simpa [Function.comp_def, nhdsWithin] using
      (ENNReal.continuous_ofReal.continuousAt.comp hc).mono_left inf_le_left
  have hlim := ENNReal.Tendsto.mul_const ht (b := C * eLpNorm g q ν) (Or.inl one_ne_zero)
  apply ge_of_tendsto (by simpa using hlim)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (α := ℝ) zero_lt_one)] with ε hε hε₁
  exact happrox ε hε hε₁

end TauCeti
