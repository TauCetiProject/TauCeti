/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Haar
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Conjugation

/-!
# Conjugation means on compact groups

On a compact group `G` with normalized Haar measure, the **conjugation mean** of a function `m` is
the class function `k ↦ ∫ m (y⁻¹ k y) dy`. Averaging over conjugation is self-adjoint: for
continuous `f` and `m`, the integral of `f` against the conjugate of the conjugation mean of `m` is
the mean over `y` of the integrals of `conj m` against the conjugates `k ↦ f (y k y⁻¹)` of `f`.
So an integral against a class function given as a conjugation mean reduces to integrals against
the function `m` itself, which may be explicit when the class function is not.

## Main results

* `TauCeti.integral_mul_conj_integral_conj`: averaging over conjugation is self-adjoint.

## Provenance

The exchange of the two integrals is the Fubini step of `New.Orbital.integral_mul_conj_kTypeChar` in
`src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), stated there
for the maximal compact subgroup of a unitary group and a product of principal minors.
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [RCLike 𝕜]

/-- **Averaging over conjugation is self-adjoint.** For continuous `f` and `m` on a compact group,
`∫ f(k) conj (∫ m(y⁻¹ k y) dy) dk = ∫ (∫ conj m(k) f(y k y⁻¹) dk) dy` for normalized Haar
measure. -/
theorem integral_mul_conj_integral_conj {f m : G → 𝕜} (hf : Continuous f) (hm : Continuous m) :
    ∫ k, f k * conj (∫ y, m (y⁻¹ * k * y) ∂haarProb G) ∂haarProb G =
      ∫ y, (∫ k, conj (m k) * f (y * k * y⁻¹) ∂haarProb G) ∂haarProb G := by
  -- `F y k = conj m(k) f(y k y⁻¹)`, continuous on the compact group `G × G`
  let F (y k : G) : 𝕜 := conj (m k) * f (y * k * y⁻¹)
  have hF : Continuous (Function.uncurry F) :=
    (continuous_star.comp (hm.comp continuous_snd)).mul
      (hf.comp ((continuous_fst.mul continuous_snd).mul continuous_fst.inv))
  have h_integrand (k : G) : f k * conj (∫ y, m (y⁻¹ * k * y) ∂haarProb G) =
      ∫ y, F y (y⁻¹ * k * y) ∂haarProb G := by
    rw [← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [F, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc y, one_mul]
    ring
  have hF' : Continuous (Function.uncurry fun k y : G ↦ F y (y⁻¹ * k * y)) :=
    hF.comp (continuous_snd.prodMk ((continuous_snd.inv.mul continuous_fst).mul continuous_snd))
  simp_rw [h_integrand]
  rw [integral_integral_swap_of_hasCompactSupport hF' (.of_compactSpace _)]
  -- conjugation by `y` preserves the Haar measure
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simpa [ConjAct.smul_def] using
    integral_smul_eq_self (μ := haarProb G) (F y) (g := ConjAct.toConjAct y⁻¹)

end TauCeti
