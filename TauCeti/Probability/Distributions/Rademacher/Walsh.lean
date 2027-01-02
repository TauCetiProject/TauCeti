/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Walsh realization of Rademacher random norms

On the uniform Boolean cube `ι → ZMod 2`, the coordinate characters `TauCeti.walsh {i}` are
independent real Rademacher variables. Consequently the random norm
`rademacherMeasure.lawNorm p` of a finite tuple is the `Lᵖ` norm of its Walsh random sum, at every
exponent, including `∞` and exponents below one
(`MeasureTheory.Measure.lawNorm_rademacherMeasure_eq_eLpNorm_sum_walsh_smul`). This lets
Fourier analysis on the Boolean cube be applied to random sums with real Rademacher coefficients.

The proof passes through the uniform cube of integer signs
(`TauCeti.eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure`) and the measure-preserving
identification `TauCeti.signCubeEquiv` of integer signs with `ZMod 2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

/-- The coordinate characters of the uniform Boolean cube realize the random norm with
independent real Rademacher coefficients, at every exponent, including `∞`. -/
theorem lawNorm_rademacherMeasure_eq_eLpNorm_sum_walsh_smul
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ENNReal) (x : ι → E) :
    rademacherMeasure.lawNorm p x =
      eLpNorm (fun b : ι → ZMod 2 ↦ ∑ i, TauCeti.walsh {i} b • x i) p (uniformOn Set.univ) := by
  have hcube := eLpNorm_comp_measurePreserving (p := p)
    (.of_discrete : AEStronglyMeasurable
      (fun b : ι → ZMod 2 ↦ ∑ i, TauCeti.walsh {i} b • x i) (uniformOn Set.univ))
    ((TauCeti.signCubeEquiv ι).measurePreserving_uniformOn_univ .of_discrete)
  rw [← TauCeti.eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure, ← hcube]
  congr 1
  ext ε
  simp only [Function.comp_apply, TauCeti.walsh_singleton_signCubeEquiv, Int.cast_smul_eq_zsmul,
    Units.smul_def]

end MeasureTheory.Measure
