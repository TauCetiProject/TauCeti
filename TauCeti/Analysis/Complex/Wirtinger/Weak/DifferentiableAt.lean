/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.DifferentiableAt
import Mathlib.Tactic.TypeStar

/-!
# Weak Wirtinger components at differentiability points

The two normalized components of a real weak derivative agree almost everywhere with the
classical Wirtinger derivatives wherever the given representative is real-differentiable.
The coefficient formulas use the native Wirtinger projections; for complex-valued maps they
are `(U z 1 - I * U z I) / 2` and `(U z 1 + I * U z I) / 2`.

No homeomorphism, continuity, or almost-everywhere differentiability assumption is imposed.
In particular, these formulas apply to locally `W¹,²` representatives with a native real weak
derivative; no square-integrability assumption is used here.

## References

* The coordinate normalization and a related comparison with an additional homeomorphism
  hypothesis appear in
  [WirtingerWeakApproximation.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Quasiconformal/WirtingerWeakApproximation.lean)
  (Apache 2.0). That source credits Wu Xiaobin's
  [Li-Zhong-QC-formalization](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2)
  (Apache 2.0) for its rational rectangle assembly.
-/

public section

open Complex MeasureTheory TopologicalSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {μ : Measure ℂ} [μ.IsAddHaarMeasure] {Ω : Opens ℂ} {u : ℂ → F}
  {U : ℂ → ℂ →L[ℝ] F}

/-- The normalized weak Wirtinger coefficient is the classical Wirtinger derivative at `1`
almost everywhere at the real differentiability points of the given representative. -/
theorem HasWeakFDerivOn.ae_eq_wirtingerDeriv_apply_one_of_differentiableAt
    (h : HasWeakFDerivOn μ Ω u U) :
    ∀ᵐ z ∂μ.restrict Ω, DifferentiableAt ℝ u z →
      (2 : ℂ)⁻¹ • (U z 1 - I • U z I) = wirtingerDeriv u z 1 := by
  filter_upwards [h.ae_eq_fderiv_of_differentiableAt] with z hz hd
  simp only [wirtingerDeriv_apply, hz hd, smul_eq_mul, mul_one]

/-- The normalized weak conjugate Wirtinger coefficient is the classical conjugate
Wirtinger derivative at `1` almost everywhere at the real differentiability points. -/
theorem HasWeakFDerivOn.ae_eq_conjWirtingerDeriv_apply_one_of_differentiableAt
    (h : HasWeakFDerivOn μ Ω u U) :
    ∀ᵐ z ∂μ.restrict Ω, DifferentiableAt ℝ u z →
      (2 : ℂ)⁻¹ • (U z 1 + I • U z I) = conjWirtingerDeriv u z 1 := by
  filter_upwards [h.ae_eq_fderiv_of_differentiableAt] with z hz hd
  simp only [conjWirtingerDeriv_apply, hz hd, smul_eq_mul, mul_one]

end TauCeti
