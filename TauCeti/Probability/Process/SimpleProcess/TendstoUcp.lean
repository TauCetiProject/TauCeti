/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
public import TauCeti.Probability.Process.TendstoUcp

/-!
# Continuity of the elementary integral uniformly on compacts in probability

For a fixed simple process `V`, the supremum over `t ≤ T` of the elementary integral `V ●[B] X` is
at most a constant times the supremum of `X` over the same times, with a constant which depends on
neither `X`, `T` nor `ω`. Hence the elementary integral of `V` is continuous in the integrator for
the convergence uniformly on compacts in probability. The stochastic integrals which extend the
elementary integral inherit from this their continuity in the integrator, by approximation of the
integrand by simple processes.

## Main statements

* `TauCeti.SimpleProcess.exists_iSup_eNorm_integral_le`: the pathwise bound
  `sup_{t ≤ T} ‖(V ●[B] X) t‖ ≤ c * sup_{t ≤ T} ‖X t‖`.
* `TauCeti.SimpleProcess.tendstoUcp_integral`: if `Y n → Z` uniformly on compacts in probability,
  then `V ●[B] Y n → V ●[B] Z` uniformly on compacts in probability.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SemimartingaleIntegral/EmeryCompleteness.lean` by Rémy Degenne, declarations
`SimpleProcess.exists_iSup_eNorm_integral_le` and `SimpleProcess.tendstoUcp_integral`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ}

/-- For every simple process `V` there is a finite constant `c` such that
`sup_{t ≤ T} ‖(V ●[B] X) t ω‖ ≤ c * sup_{t ≤ T} ‖X t ω‖` for all processes `X`, all `T` and all
`ω`. -/
theorem exists_iSup_eNorm_integral_le (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) :
    ∃ c : ℝ≥0, ∀ (X : ι → Ω → F) (T : ι) (ω : Ω),
      ⨆ t ≤ T, ‖(V ●[B] X) t ω‖ₑ ≤ c * ⨆ t ≤ T, ‖X t ω‖ₑ := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  refine ⟨V.value.support.card * (‖B‖₊ * C.toNNReal * 2), fun X T ω ↦ iSup₂_le fun t ht ↦ ?_⟩
  have hX (s : ι) : ‖X (min s t) ω‖ₑ ≤ ⨆ t ≤ T, ‖X t ω‖ₑ :=
    le_iSup₂_of_le (min s t) ((min_le_right s t).trans ht) le_rfl
  calc ‖(V ●[B] X) t ω‖ₑ
      ≤ ∑ p ∈ V.value.support, ‖B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω)‖ₑ := by
        rw [integral_apply]
        exact eNorm_sum_le _ _
    _ ≤ ∑ _p ∈ V.value.support, ‖B‖ₑ * ENNReal.ofReal C *
          ((⨆ t ≤ T, ‖X t ω‖ₑ) + ⨆ t ≤ T, ‖X t ω‖ₑ) := by
        refine Finset.sum_le_sum fun p _ ↦ (B.le_opENorm₂ _ _).trans ?_
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hC p ω)
        · exact eNorm_sub_le.trans (add_le_add (hX p.2) (hX p.1))
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        rw [← two_mul, ENNReal.ofReal, eNorm_eq_nnNorm]
        ring

/-- **The elementary integral is continuous in the integrator** for the convergence uniformly on
compacts in probability: if `Y n → Z` uniformly on compacts in probability, then
`V ●[B] Y n → V ●[B] Z` uniformly on compacts in probability, for every simple process `V`. -/
theorem tendstoUcp_integral (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) {Y : ℕ → ι → Ω → F}
    {Z : ι → Ω → F} (h : TendstoUcp P Y Z) :
    TendstoUcp P (fun n ↦ V ●[B] Y n) (V ●[B] Z) := by
  obtain ⟨c, hc⟩ := V.exists_iSup_eNorm_integral_le B
  refine tendstoUcp_iff.2 fun T ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoUcp_iff.1 h T (ε / c) (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)) (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω hω ↦ ENNReal.div_le_of_le_mul' (hω.trans ?_)
  simpa only [integral_sub_right, Pi.sub_apply] using hc (Y n - Z) T ω

end TauCeti.SimpleProcess
