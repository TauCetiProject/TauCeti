/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
public import TauCeti.Analysis.Normed.Module.SteinhausSum.CentralLimit

/-!
# Transferring sign–phase comparisons to Gaussian sums

A comparison between real-sign and uniform-phase moments, valid for every finite tuple in
one complex normed space, gives the same comparison between real and circular Gaussian
moments in that space. Both directions hold, with no change in the constant or the two
positive finite exponents. Real Gaussians and signs act through real scalars; circular
Gaussians have second absolute moment one.

Replace every vector by a block of copies divided by the square root of the block length.
The sign and phase block moment limits then transfer the assumed comparison to the two
Gaussian laws. In particular, lower bounds for phase sums relative to sign sums transfer
to lower bounds for circular Gaussian sums relative to real Gaussian sums. This allows
Gaussian examples to test the possible constants in sign–phase comparisons.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2, pp. 23–26.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A comparison of phase output moments with real-sign input moments for every finite
tuple in a fixed complex normed space transfers, with the same constant, to circular
Gaussian output moments and real Gaussian input moments. Both exponents may be below one. -/
theorem eLpNorm_complexGaussianSum_le_mul_of_steinhausMoment_le_rademacherMoment
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {C : ℝ}
    (h : ∀ (n : ℕ) (y : Fin n → E), steinhausMoment q y ≤ C * rademacherMoment p y)
    (x : ι → E) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal q)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      ENNReal.ofReal C *
        eLpNorm (gaussianSumCLM x) (.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  refine le_of_tendsto_of_tendsto' (tendsto_ofReal_steinhausMoment_inv_sqrt_smul x hq)
    (ENNReal.Tendsto.const_mul (tendsto_ofReal_rademacherMoment_inv_sqrt_smul x hp)
      (Or.inr ENNReal.ofReal_ne_top)) fun n ↦ ?_
  have hn := h _ ((fun j : ι × Fin n ↦ (√(n : ℝ))⁻¹ • x j.1) ∘
    (Fintype.equivFin (ι × Fin n)).symm)
  rw [rademacherMoment_comp_equiv] at hn
  rw [← ENNReal.ofReal_mul' (rademacherMoment_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal hn

/-- A comparison of real-sign output moments with phase input moments for every finite
tuple in a fixed complex normed space transfers, with the same constant, to real Gaussian
output moments and circular Gaussian input moments. Both exponents may be below one. -/
theorem eLpNorm_gaussianSumCLM_le_mul_of_rademacherMoment_le_steinhausMoment
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {C : ℝ}
    (h : ∀ (n : ℕ) (y : Fin n → E), rademacherMoment q y ≤ C * steinhausMoment p y)
    (x : ι → E) :
    eLpNorm (gaussianSumCLM x) (.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal C * eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal p)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  classical
  refine le_of_tendsto_of_tendsto' (tendsto_ofReal_rademacherMoment_inv_sqrt_smul x hq)
    (ENNReal.Tendsto.const_mul (tendsto_ofReal_steinhausMoment_inv_sqrt_smul x hp)
      (Or.inr ENNReal.ofReal_ne_top)) fun n ↦ ?_
  have hn := h _ ((fun j : ι × Fin n ↦ (√(n : ℝ))⁻¹ • x j.1) ∘
    (Fintype.equivFin (ι × Fin n)).symm)
  rw [rademacherMoment_comp_equiv] at hn
  rw [← ENNReal.ofReal_mul' (steinhausMoment_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hn

end TauCeti
