/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.ProductRandomization
public import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.Analysis.Normed.Operator.Dense.Range

/-!
# Sharp bounds for coordinate maps of double random sums

For sign-symmetric probability laws with finite nonzero scalar moment of order `p`,
`TauCeti.finiteCoefficientProdEquiv` identifies independent entry sums with iterated
sums of the same array of vectors. The optimal uniform operator norms over all finite
rectangles are exactly `TauCeti.TypeCotype.alphaMinus` in the forward direction and
`TauCeti.TypeCotype.alphaPlus` in the reverse direction. Thus the comparison of the two
random norms measures uniform boundedness of these coordinate maps. Each individual map
and its inverse are continuous even if the corresponding supremum is infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, Proposition 7.5.4, pp. 132–133.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  [ν.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)

/-- The optimal uniform bound on the coordinate maps from independent entry sums to
iterated sums is the comparison constant `αₚ⁻`. -/
theorem alphaMinus_eq_iSup_eNorm_finiteCoefficientProdEquiv :
    alphaMinus E ν p = ⨆ (k : ℕ) (l : ℕ),
      ‖(finiteCoefficientProdEquiv hν h0 (Fin k) (Fin l) E).toContinuousLinearMap‖ₑ := by
  rw [alphaMinus_def]
  refine iSup_congr fun k ↦ iSup_congr fun l ↦ ?_
  let e := finiteCoefficientProdEquiv hν h0 (Fin k) (Fin l) E
  rw [e.toContinuousLinearMap.opENorm_eq_iSup_of_denseRange
    (finiteCoefficientEquiv (ι := Fin k × Fin l) (X := E) hν h0).surjective.denseRange]
  simp only [e, ContinuousLinearEquiv.coe_coe, finiteCoefficientProdEquiv_apply,
    eNorm_finiteCoefficientEquiv, lawNorm_finiteCoefficientEquiv]

/-- The optimal uniform bound on the inverse coordinate maps from iterated sums to
independent entry sums is the comparison constant `αₚ⁺`. -/
theorem alphaPlus_eq_iSup_eNorm_finiteCoefficientProdEquiv_symm :
    alphaPlus E ν p = ⨆ (k : ℕ) (l : ℕ),
      ‖(finiteCoefficientProdEquiv hν h0 (Fin k) (Fin l) E).symm.toContinuousLinearMap‖ₑ := by
  rw [alphaPlus_def]
  refine iSup_congr fun k ↦ iSup_congr fun l ↦ ?_
  let e := finiteCoefficientProdEquiv hν h0 (Fin k) (Fin l) E
  rw [e.symm.toContinuousLinearMap.opENorm_eq_iSup_of_denseRange (e.surjective.comp
    (finiteCoefficientEquiv (ι := Fin k × Fin l) (X := E) hν h0).surjective).denseRange]
  simp only [Function.comp_apply, e, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  simp only [finiteCoefficientProdEquiv_apply, eNorm_finiteCoefficientEquiv,
    lawNorm_finiteCoefficientEquiv]

end TauCeti.TypeCotype
