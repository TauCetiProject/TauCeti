/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.Probability.RandomSums.Norm.Index

/-!
# Changing the law and the moment in double random sums

Suppose that on every finite tuple of vectors of a space `E` the `q`-th random norm for a law `μ`
is at most `C` times the `p`-th random norm for a law `ν`, where `p ≤ q`. Then the double random
norms of arrays in `E` satisfy the same comparison with the multiplier `C²`
(`MeasureTheory.Measure.doubleNorm_le_sq_mul_of_lawNorm_le`). Only the comparison on `E` itself is
used, and not one on a space of vector-valued functions: the law of the row coefficients is changed
with the column coefficients fixed, Minkowski's inequality interchanges the two moments, and the
law of the column coefficients is changed with the row coefficients fixed.

For `μ = ν` this is the moment comparison `TauCeti.MomentBound.doubleNorm_le`. For different laws
it compares, for instance, Gaussian with unimodular coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.5.3 and 7.5.19, pp. 131–132 and 144.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
  {μ ν : Measure 𝕜} {p q C : ℝ≥0∞}

/-- A comparison of random norms on all tuples indexed by `Fin n` holds on tuples with any finite
index type, with the same multiplier. -/
theorem lawNorm_le_mul_of_forall_fin
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ q x ≤ C * lawNorm ν p x) (x : ι → E) :
    lawNorm μ q x ≤ C * lawNorm ν p x := by
  simpa only [lawNorm_comp_equiv] using h _ (x ∘ (Fintype.equivFin ι).symm)

/-- **Changing the law and the moment in a double random sum.** If the `q`-th random norm for `μ`
is at most `C` times the `p`-th random norm for `ν` on all finite tuples, and `p ≤ q`, then the
double random norms of every array satisfy the same bound with the multiplier `C²`. The moments and
the multiplier may be infinite. -/
theorem doubleNorm_le_sq_mul_of_lawNorm_le [SigmaFinite μ] [SigmaFinite ν]
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ q x ≤ C * lawNorm ν p x) (hpq : p ≤ q)
    (x : ι × κ → E) : doubleNorm μ q x ≤ C ^ 2 * doubleNorm ν p x := by
  let F (z : (ι → 𝕜) × (κ → 𝕜)) := ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)
  have hF (ρ σ : Measure 𝕜) : AEStronglyMeasurable F
      ((Measure.pi fun _ : ι ↦ ρ).prod (Measure.pi fun _ : κ ↦ σ)) :=
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable
  have hrow (b : κ → 𝕜) : eLpNorm (fun a ↦ F (a, b)) q (Measure.pi fun _ ↦ μ) ≤
      C * eLpNorm (fun a ↦ F (a, b)) p (Measure.pi fun _ ↦ ν) := by
    simpa only [lawNorm_def, Finset.smul_sum, smul_smul, F] using
      lawNorm_le_mul_of_forall_fin h fun i ↦ ∑ j, b j • x (i, j)
  have hcol (a : ι → 𝕜) : eLpNorm (fun b ↦ F (a, b)) q (Measure.pi fun _ ↦ μ) ≤
      C * eLpNorm (fun b ↦ F (a, b)) p (Measure.pi fun _ ↦ ν) := by
    have hsum (b : κ → 𝕜) : ∑ j, b j • ∑ i, a i • x (i, j) = F (a, b) := by
      simp only [F, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm (b _)]
    simpa only [lawNorm_def, hsum] using
      lawNorm_le_mul_of_forall_fin h fun j ↦ ∑ i, a i • x (i, j)
  calc
    doubleNorm μ q x
      = eLpNorm (fun b ↦ eLpNorm (fun a ↦ F (a, b)) q (Measure.pi fun _ ↦ μ)) q
          (Measure.pi fun _ ↦ μ) :=
        (doubleNorm_def μ q x).trans (eLpNorm_prod_eq_eLpNorm_eLpNorm_left (hF μ μ))
    _ ≤ C * eLpNorm (fun b ↦ eLpNorm (fun a ↦ F (a, b)) p (Measure.pi fun _ ↦ ν)) q
          (Measure.pi fun _ ↦ μ) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q (hF μ μ).eLpNorm_prod_left
          (.of_forall fun b ↦ by simpa only [eNorm_eq_self] using hrow b)
    _ ≤ C * eLpNorm (fun a ↦ eLpNorm (fun b ↦ F (a, b)) q (Measure.pi fun _ ↦ μ)) p
          (Measure.pi fun _ ↦ ν) :=
        mul_le_mul' le_rfl (eLpNorm_eLpNorm_swap_le (hF ν μ) hpq)
    _ ≤ C * (C * eLpNorm (fun a ↦ eLpNorm (fun b ↦ F (a, b)) p (Measure.pi fun _ ↦ ν)) p
          (Measure.pi fun _ ↦ ν)) :=
        mul_le_mul' le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hF ν μ).eLpNorm_prod_right
          (.of_forall fun a ↦ by simpa only [eNorm_eq_self] using hcol a))
    _ = C ^ 2 * doubleNorm ν p x := by
        rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm (hF ν ν), ← mul_assoc, ← pow_two, doubleNorm_def]

end MeasureTheory.Measure
