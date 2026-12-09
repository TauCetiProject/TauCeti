/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Conj
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.LinearAlgebra.LinearPMap.Conj

/-!
# Unitary conjugation of unbounded spectral integrals

For a measurable symbol `f`, unitary transport of a normalized PVM preserves its maximal
second-moment domain and transports the entire partial operator. The domain follows from
the transported diagonal measures; the action follows by transporting each bounded truncation
and taking its strong limit. No separability or self-adjointness of the symbol is needed.

## Main declarations

* `mem_spectralIntegral_conj_domain_iff`: the transported maximal domain.
* `spectralIntegral_conj`: equality of the entire partial spectral integral with its conjugate.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS, 2009, Section 3.1,
  equations (3.25)–(3.30), for spectral-integral domains and unitary equivalence.
-/

public section

open Filter Topology

namespace TauCeti.ProjValMeasure

variable {X : Type*} [MeasurableSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The domain of a transported unbounded spectral integral is the unitary image of its
original maximal second-moment domain. -/
theorem mem_spectralIntegral_conj_domain_iff (P : ProjValMeasure X H)
    (U : H ≃ₗᵢ[ℂ] H') {f : X → ℂ} (hf : Measurable f) (x : H') :
    x ∈ ((P.conj U).spectralIntegral f hf).domain ↔
      U.symm x ∈ (P.spectralIntegral f hf).domain := by
  rw [(P.conj U).mem_spectralIntegral_domain_iff hf x, conj_diag,
    P.mem_spectralIntegral_domain_iff hf (U.symm x)]

/-- Unitary transport commutes with unbounded spectral integration, including the full domain
and the action on every domain vector. -/
theorem spectralIntegral_conj (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H')
    {f : X → ℂ} (hf : Measurable f) :
    (P.conj U).spectralIntegral f hf = (P.spectralIntegral f hf).conj U.toLinearEquiv := by
  refine LinearPMap.ext ?_ ?_
  · ext x
    exact (P.mem_spectralIntegral_conj_domain_iff U hf x).trans
      LinearPMap.mem_conj_domain_iff.symm
  · intro x hx hy
    have hxP := (P.mem_spectralIntegral_conj_domain_iff U hf x).1 hx
    have hleft := (P.conj U).tendsto_integral_truncate_spectralIntegral hf ⟨x, hx⟩
    have hright := (U.continuous.tendsto
      (P.spectralIntegral f hf ⟨U.symm x, hxP⟩)).comp
      (P.tendsto_integral_truncate_spectralIntegral hf ⟨U.symm x, hxP⟩)
    have htransport : Tendsto
        (fun M : ℝ => (P.conj U).integral (BoundedBorelFunction.truncate f hf M) x)
        atTop (𝓝 (U (P.spectralIntegral f hf ⟨U.symm x, hxP⟩))) := by
      simpa only [Function.comp_def, integral_conj,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using hright
    exact (tendsto_nhds_unique hleft htransport).trans
      (LinearPMap.conj_apply (A := P.spectralIntegral f hf)
        (e := U.toLinearEquiv) ⟨x, hy⟩).symm

end TauCeti.ProjValMeasure
