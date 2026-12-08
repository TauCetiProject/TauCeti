/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Bounded perturbations of spectral integrals

Adding a bounded Borel symbol preserves the maximal second-moment domain. The existing
spectral sum extension therefore becomes an equality of entire partial operators.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics* (2009), Lemma 3.5, equation (3.38).
-/

public noncomputable section

open MeasureTheory TauCeti

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adding a bounded Borel symbol preserves the entire domain of a spectral integral. -/
theorem spectralIntegral_add_boundedBorelFunction_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (g : BoundedBorelFunction X) :
    (P.spectralIntegral (f + g) (hf.add g.measurable)).domain =
      (P.spectralIntegral f hf).domain := by
  ext x
  have hg : MemLp (g : X → ℂ) 2 (P.diag x) := by
    apply (P.mem_spectralIntegral_domain_iff_memLp g.measurable x).1
    rw [P.spectralIntegral_coe_boundedBorelFunction]
    exact Submodule.mem_top
  rw [P.mem_spectralIntegral_domain_iff_memLp, P.mem_spectralIntegral_domain_iff_memLp]
  constructor
  · intro hfg
    simpa only [add_sub_cancel_right] using hfg.sub hg
  · intro hfx
    exact hfx.add hg

/-- The spectral integral of a symbol plus a bounded Borel symbol equals the natural sum
of the unbounded spectral integral and the everywhere-defined bounded integral. -/
theorem spectralIntegral_add_boundedBorelFunction (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (g : BoundedBorelFunction X) :
    P.spectralIntegral (f + g) (hf.add g.measurable) =
      P.spectralIntegral f hf + (P.integral g).toPMap ⊤ := by
  rw [← P.spectralIntegral_coe_boundedBorelFunction]
  symm
  apply LinearPMap.eq_of_le_of_domain_eq (P.add_le_spectralIntegral_add hf g.measurable)
  rw [LinearPMap.add_domain, P.spectralIntegral_coe_boundedBorelFunction,
    LinearMap.toPMap_domain, inf_top_eq, P.spectralIntegral_add_boundedBorelFunction_domain]

end TauCeti.ProjValMeasure
