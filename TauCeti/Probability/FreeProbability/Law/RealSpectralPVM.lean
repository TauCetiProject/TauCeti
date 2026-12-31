/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.RealSpectralPVM
public import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional
public import TauCeti.Probability.FreeProbability.Law.Basic
import TauCeti.Probability.FreeProbability.Law.GNS

/-!
# Vector-state laws and real spectral projection-valued measures

For a bounded self-adjoint operator `Q` on a complex Hilbert space `H` and a vector `ξ : H`,
the C⋆-algebraic law of `Q` under `ContinuousLinearMap.innerPositiveLinearMap ℂ ξ` coincides with
the diagonal measure of `Q.realSpectralPVM hQ` at `ξ`
(`ContinuousLinearMap.law_innerPositiveLinearMap_eq_realSpectralPVM_diag`), and hence evaluates
on each measurable set `E ⊆ ℝ` to `ENNReal.ofReal (⟪ξ, (Q.realSpectralPVM hQ).proj E hE ξ⟫_ℂ).re`
(`ContinuousLinearMap.law_innerPositiveLinearMap_apply`).

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer, 1990, §IX.2.
* G. J. Murphy, *C⋆-Algebras and Operator Theory*, Academic Press, 1990, §3.3.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  rev. ed., Academic Press, 1980, §VII.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

universe u

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a bounded self-adjoint operator `Q` and a vector `ξ`, the law of `Q` under the vector
functional `innerPositiveLinearMap ℂ ξ` coincides with the diagonal measure of
`Q.realSpectralPVM hQ` at `ξ`. -/
theorem law_innerPositiveLinearMap_eq_realSpectralPVM_diag (Q : H →L[ℂ] H)
    (hQ : IsSelfAdjoint Q) (ξ : H) :
    (innerPositiveLinearMap ℂ ξ).law Q = (Q.realSpectralPVM hQ).diag ξ := by
  let := hQ.isStarNormal
  rw [(innerPositiveLinearMap ℂ ξ).law_eq_map_diagMeasure (StarAlgHom.id ℂ (H →L[ℂ] H)) ξ
      (fun _ ↦ by simp) hQ]
  exact (Q.realSpectralPVM_diag hQ ξ).symm

/-- Evaluation of the vector-functional law of a bounded self-adjoint operator `Q` on a measurable
set `E ⊆ ℝ` as the real part of the spectral projection expectation. -/
theorem law_innerPositiveLinearMap_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (innerPositiveLinearMap ℂ ξ).law Q E =
      ENNReal.ofReal (⟪ξ, (Q.realSpectralPVM hQ).proj E hE ξ⟫_ℂ).re := by
  have hinner := (Q.realSpectralPVM hQ).inner_proj E hE ξ
  have hre := congrArg Complex.re hinner
  simp only [Complex.ofReal_re] at hre
  rw [Q.law_innerPositiveLinearMap_eq_realSpectralPVM_diag hQ ξ, hre,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end ContinuousLinearMap
