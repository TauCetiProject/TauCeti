/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Bounded commutants on maximal spectral domains

A bounded operator commuting with every measurable-set projection preserves
the original maximal domain of every measurable complex spectral integral
and intertwines its original action. Spectral cutoffs first admit all
approximating vectors to that domain; the closed graph then admits the limit.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 4.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded projection commutant admits the image to the original maximal domain
and commutes with the original spectral action there. -/
theorem exists_mem_spectralIntegral_domain_apply_of_commute (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (T : H →L[ℂ] H)
    (hT : ∀ B hB, Commute T (P.proj B hB)) (x : (P.spectralIntegral f hf).domain) :
    ∃ h : T x ∈ (P.spectralIntegral f hf).domain,
      P.spectralIntegral f hf ⟨T x, h⟩ = T (P.spectralIntegral f hf x) := by
  have hbounded := (P.forall_commute_integral_iff T).mpr hT
  let Q (M : ℝ) := P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const)
  have hdom (M : ℝ) : Q M (T x) ∈ (P.spectralIntegral f hf).domain :=
    P.proj_norm_le_mem_spectralIntegral_domain hf M (T x)
  have hact (M : ℝ) : P.spectralIntegral f hf ⟨Q M (T x), hdom M⟩ =
      T (P.spectralIntegral f hf
        ⟨Q M x, P.proj_norm_le_mem_spectralIntegral_domain hf M x⟩) := by
    change P.spectralIntegral f hf
      ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) (T x), _⟩ =
      T (P.spectralIntegral f hf
        ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x, _⟩)
    rw [P.spectralIntegral_proj_norm_le_eq_integral_truncate,
      P.spectralIntegral_proj_norm_le_eq_integral_truncate]
    simpa only [mul_apply_eq_comp] using
      congrArg (fun S : H →L[ℂ] H => S (x : H))
        (hbounded (BoundedBorelFunction.truncate f hf M)).eq.symm
  have hlim : Tendsto
      (fun M : ℝ => P.spectralIntegral f hf ⟨Q M (T x), hdom M⟩)
      atTop (𝓝 (T (P.spectralIntegral f hf x))) :=
    ((T.continuous.tendsto _).comp
      (P.tendsto_spectralIntegral_proj_norm_le_apply hf x)).congr
      (fun M => (hact M).symm)
  exact (P.isClosed_spectralIntegral hf).mem_domain_of_tendsto hdom
    (P.tendsto_proj_norm_le_apply hf (T x)) hlim

/-- Every bounded projection commutant preserves the original maximal spectral domain. -/
theorem apply_mem_spectralIntegral_domain_of_commute (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (T : H →L[ℂ] H)
    (hT : ∀ B hB, Commute T (P.proj B hB)) (x : (P.spectralIntegral f hf).domain) :
    T x ∈ (P.spectralIntegral f hf).domain :=
  (P.exists_mem_spectralIntegral_domain_apply_of_commute hf T hT x).choose

/-- After original-domain admission, a bounded projection commutant commutes with its action. -/
theorem spectralIntegral_apply_of_commute (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (T : H →L[ℂ] H)
    (hT : ∀ B hB, Commute T (P.proj B hB)) (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf
      ⟨T x, P.apply_mem_spectralIntegral_domain_of_commute hf T hT x⟩ =
        T (P.spectralIntegral f hf x) :=
  (P.exists_mem_spectralIntegral_domain_apply_of_commute hf T hT x).choose_spec

end TauCeti.ProjValMeasure
