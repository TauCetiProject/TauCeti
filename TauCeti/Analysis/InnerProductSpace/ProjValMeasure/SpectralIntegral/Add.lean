/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Everywhere-defined perturbations of spectral integrals

Adding a measurable symbol whose spectral integral is everywhere defined preserves
the maximal second-moment domain. The original sum extension gives equality of entire
partial maps. Bounded Borel perturbations specialize this result.

The finite-moment and sum-extension laws in `SpectralIntegral.lean` supply the proof;
L² addition and subtraction are reused from Mathlib.

The full-domain premise is necessary. On the complex square-summable sequence space,
let the diagonal PVM have spectral values `2^n`. The coordinate symbol `g(t) = t` has
domain `D = {x | sum_n 4^n * |x_n|^2 < infinity}`. The vector `x_n = 2^(-n)` is
square-summable, but its coordinate moment is the divergent sum of ones, so `D` is proper.
Taking `f = 0` disproves domain preservation without the premise. Taking `f = -g`
makes the sum symbol zero on the whole space, while the original operator sum is zero
only on `D`; equality of actions on `D` does not give equality of partial operators.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics* (2009), Lemma 3.5, equation (3.38).
-/

public noncomputable section

open MeasureTheory TauCeti

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An everywhere-defined second spectral integral preserves the maximal domain under addition.
The full-domain premise cannot be removed: zero plus an unbounded coordinate symbol can have
a proper original domain, although the first zero symbol has full domain. -/
theorem spectralIntegral_add_domain_of_domain_eq_top (P : ProjValMeasure X H)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfull : (P.spectralIntegral g hg).domain = ⊤) :
    (P.spectralIntegral (f + g) (hf.add hg)).domain =
      (P.spectralIntegral f hf).domain := by
  ext x
  have hgx : MemLp g 2 (P.diag x) := by
    apply (P.mem_spectralIntegral_domain_iff_memLp hg x).1
    rw [hfull]
    exact Submodule.mem_top
  rw [P.mem_spectralIntegral_domain_iff_memLp, P.mem_spectralIntegral_domain_iff_memLp]
  constructor
  · intro hfg
    simpa only [add_sub_cancel_right] using hfg.sub hgx
  · intro hfx
    exact hfx.add hgx

/-- Addition with an everywhere-defined second spectral integral gives equality of entire
partial maps on the original first domain. Opposite unbounded coordinate symbols show that
the full-domain premise is necessary for equality of partial operators, not just of actions. -/
theorem spectralIntegral_add_of_domain_eq_top (P : ProjValMeasure X H)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfull : (P.spectralIntegral g hg).domain = ⊤) :
    P.spectralIntegral (f + g) (hf.add hg) =
      P.spectralIntegral f hf + P.spectralIntegral g hg := by
  symm
  apply LinearPMap.eq_of_le_of_domain_eq (P.add_le_spectralIntegral_add hf hg)
  rw [LinearPMap.add_domain, hfull, inf_top_eq,
    P.spectralIntegral_add_domain_of_domain_eq_top hf hg hfull]

/-- Adding a bounded Borel symbol preserves the entire domain of a spectral integral. -/
@[simp] theorem spectralIntegral_add_boundedBorelFunction_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (g : BoundedBorelFunction X) :
    (P.spectralIntegral (f + g) (hf.add g.measurable)).domain =
      (P.spectralIntegral f hf).domain := by
  apply P.spectralIntegral_add_domain_of_domain_eq_top hf g.measurable
  rw [P.spectralIntegral_coe_boundedBorelFunction, LinearMap.toPMap_domain]

/-- The spectral integral of a symbol plus a bounded Borel symbol equals the natural sum
of the unbounded spectral integral and the everywhere-defined bounded integral. -/
theorem spectralIntegral_add_boundedBorelFunction (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (g : BoundedBorelFunction X) :
    P.spectralIntegral (f + g) (hf.add g.measurable) =
      P.spectralIntegral f hf + (P.integral g).toPMap ⊤ := by
  simpa only [P.spectralIntegral_coe_boundedBorelFunction] using
    P.spectralIntegral_add_of_domain_eq_top hf g.measurable
      (by rw [P.spectralIntegral_coe_boundedBorelFunction, LinearMap.toPMap_domain])

end TauCeti.ProjValMeasure
