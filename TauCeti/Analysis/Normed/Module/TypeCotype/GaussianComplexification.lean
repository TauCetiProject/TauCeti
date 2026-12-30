/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Space
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Probability.Distributions.Gaussian.Complexification.Embedding

/-!
# Type constants of the Gaussian complexification

A real normed space `E` embeds isometrically into its Gaussian complexification at the exponent
`r`, and the complexification embeds isometrically and real-linearly into the Bochner space `Lʳ` of
`E` over a Gaussian space. Type passes to Bochner spaces and to subspaces without loss, so for
`p ≤ r ≤ s` the two spaces have the same constants of real type `p` at the random moment `s`. This
reduces estimates for real spaces of type `p` to complex spaces with no loss in the constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 57–58, and 7.4.28, pp. 128–129.
-/

public section

open MeasureTheory TauCeti.TypeCotype
open scoped ENNReal

namespace TauCeti.GaussianComplexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ} [SigmaFinite ν]
  {p r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (r ≠ ∞)]

/-- For random moments `s ≥ r`, the Gaussian complexification of `E` at the exponent `r` inherits
real type `min p r` from type `p` of `E`, with the same constant. -/
theorem tau_le (hrs : r ≤ s) :
    tau (GaussianComplexification r E) ν (min p r) s ≤ tau E ν p s := by
  have : Fact (1 ≤ min p r) := ⟨le_min Fact.out Fact.out⟩
  exact toGaussianLpₗᵢ.tau_le.trans (tau_Lp_le Fact.out hrs)

/-- For `p ≤ r ≤ s`, a real normed space and its Gaussian complexification at the exponent `r` have
the same constant of real type `p` at the random moment `s`. -/
theorem tau_eq (hpr : p ≤ r) (hrs : r ≤ s) :
    tau (GaussianComplexification r E) ν p s = tau E ν p s :=
  le_antisymm (by simpa only [min_eq_left hpr] using tau_le (E := E) (ν := ν) (p := p) hrs)
    ofRealLI.tau_le

end TauCeti.GaussianComplexification
