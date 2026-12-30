/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.RandomSums.Norm.Index

/-!
# Changing the law in double random sums

A uniform comparison of single random sums at a fixed moment passes to sums with independent
row and column families at the cost of squaring the multiplier. In particular a comparison
between Gaussian and unit sums on the original space suffices, without any estimate on a
space of vector-valued functions.

The proof adapts the two applications of Fubini in `TauCeti.MomentBound.doubleNorm_le`
to a change of law at a fixed moment.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.19, p. 144.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ ν : Measure 𝕜} [SigmaFinite μ] [SigmaFinite ν] {p C : ℝ≥0∞}

/-- Changing the law in both independent families of a double sum costs at most the square
of a uniform single-sum multiplier. The moment and the multiplier may be infinite. -/
theorem doubleNorm_le_sq_mul_of_lawNorm_le
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ p x ≤ C * lawNorm ν p x)
    [Fintype ι] [Fintype κ] (x : ι × κ → E) :
    doubleNorm μ p x ≤ C ^ 2 * doubleNorm ν p x := by
  let F (z : (ι → 𝕜) × (κ → 𝕜)) := ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)
  have hF (ρ σ : Measure 𝕜) : AEStronglyMeasurable F
      ((Measure.pi fun _ : ι ↦ ρ).prod (Measure.pi fun _ : κ ↦ σ)) :=
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable
  -- With the column law fixed, change the row law. Then reverse the order of integration.
  rw [doubleNorm_def, doubleNorm_def, eLpNorm_prod_eq_eLpNorm_eLpNorm_left (hF μ μ),
    pow_two, mul_assoc]
  refine le_trans (b := C * eLpNorm F
    p ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ μ))) ?_ ?_
  · rw [eLpNorm_prod_eq_eLpNorm_eLpNorm_left (hF ν μ)]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hF μ μ).eLpNorm_prod_left
      (.of_forall fun b ↦ ?_)
    have hb := h _ ((fun i ↦ ∑ j, b j • x (i, j)) ∘ (Fintype.equivFin ι).symm)
    rw [lawNorm_comp_equiv, lawNorm_comp_equiv] at hb
    simpa only [eNorm_eq_self, lawNorm_def, Finset.smul_sum, smul_smul, F] using hb
  · rw [eLpNorm_prod_eq_eLpNorm_eLpNorm (hF ν μ), eLpNorm_prod_eq_eLpNorm_eLpNorm (hF ν ν)]
    refine mul_le_mul' le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
      (hF ν μ).eLpNorm_prod_right (.of_forall fun a ↦ ?_))
    have ha := h _ ((fun j ↦ ∑ i, a i • x (i, j)) ∘ (Fintype.equivFin κ).symm)
    have hsum (b : κ → 𝕜) : ∑ j, b j • ∑ i, a i • x (i, j) = F (a, b) := by
      simp only [F, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm (b _)]
    rw [lawNorm_comp_equiv, lawNorm_comp_equiv] at ha
    simpa only [lawNorm_def, hsum, eNorm_eq_self] using ha

end MeasureTheory.Measure
