/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
public import TauCeti.Probability.RandomSums.Norm.Double
public import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.Analysis.RCLike.Basic

/-!
# Diagonals of product-randomized arrays

Let `ν` be a unit probability law, that is, uniform signs over `ℝ` or uniform phases over `ℂ`
(`MeasureTheory.Measure.IsUnitLaw` with total mass one). A square array `x : ι × ι → E`
randomized by products `εᵢ ε'ⱼ` of two independent families of coefficients of law `ν` has the
double random norm `MeasureTheory.Measure.doubleNorm ν p x`. Its diagonal `i ↦ x (i, i)` is
randomized by the products `εᵢ ε'ᵢ`, which are again independent with law `ν`. This file shows:

* `MeasureTheory.Measure.doubleNorm_diagonal`: the double random norm of a diagonal array is the
  random norm of its diagonal entries.
* `MeasureTheory.Measure.lawNorm_diag_le_doubleNorm`: for `1 ≤ p`, passing from a square array
  to its diagonal is contractive, `lawNorm ν p (fun i ↦ x (i, i)) ≤ doubleNorm ν p x`. Changing
  the signs of the `i`-th row and column together leaves the double random norm unchanged, and
  the average of these sign changes over all sign vectors is the diagonal part of the array.

Both hold at every exponent `p`, including `p = ∞`, subject to `1 ≤ p` for the second.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 8.4.5 and Proposition 8.4.6, pp. 214–216.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- The double random norm of a diagonal array with respect to a unit probability law is the
random norm of its diagonal entries, at every exponent. -/
theorem doubleNorm_diagonal [DecidableEq ι] (hν : IsUnitLaw ν) (x : ι → E) :
    doubleNorm ν p (fun ij : ι × ι ↦ if ij.1 = ij.2 then x ij.1 else 0) = lawNorm ν p x := by
  rw [doubleNorm_eq_eLpNorm_lawNorm]
  conv_rhs => rw [lawNorm_eq_eLpNorm_lawNorm_smul hν.symmetricLaw hν.ae_norm_eq_one]
  congr 1
  funext w
  congr 1
  funext i
  simp [smul_ite]

/-- **Diagonal projection.** For a unit probability law and `1 ≤ p`, the random norm of the
diagonal of a square array is at most its double random norm with products of independent row
and column coefficients. This holds at every exponent, including `p = ∞`. -/
theorem lawNorm_diag_le_doubleNorm (hν : IsUnitLaw ν) (hp : 1 ≤ p) (x : ι × ι → E) :
    lawNorm ν p (fun i ↦ x (i, i)) ≤ doubleNorm ν p x := by
  classical
  have : ν.IsNegInvariant :=
    ⟨by simpa [Measure.neg_def] using hν.map_const_mul (a := -1) (by simp)⟩
  set N := Fintype.card (ι → ℤˣ)
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [N]
  -- Averaging the sign changes `x (i, j) ↦ wᵢ wⱼ • x (i, j)` keeps exactly the diagonal.
  have hsum : (N : 𝕜) • (fun ij : ι × ι ↦ if ij.1 = ij.2 then x (ij.1, ij.1) else 0) =
      ∑ w : ι → ℤˣ, fun ij ↦ (w ij.1 * w ij.2) • x ij := by
    funext ij
    rw [Finset.sum_apply, Pi.smul_apply]
    simp_rw [mul_smul, TauCeti.sum_units_smul_units_smul]
    obtain ⟨i, j⟩ := ij
    rcases eq_or_ne i j with rfl | h
    · simp only [ite_true, Nat.cast_smul_eq_nsmul, N]
    · simp [h]
  rw [← doubleNorm_diagonal hν (fun i ↦ x (i, i))]
  refine (ENNReal.mul_le_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).1 ?_
  calc
    (N : ℝ≥0∞) * doubleNorm ν p (fun ij : ι × ι ↦ if ij.1 = ij.2 then x (ij.1, ij.1) else 0) =
        doubleNorm ν p ((N : 𝕜) •
          fun ij : ι × ι ↦ if ij.1 = ij.2 then x (ij.1, ij.1) else 0) := by
      rw [doubleNorm_smul, RCLike.eNorm_natCast]
    _ = doubleNorm ν p (∑ w : ι → ℤˣ, fun ij ↦ (w ij.1 * w ij.2) • x ij) := by rw [hsum]
    _ ≤ ∑ w : ι → ℤˣ, doubleNorm ν p (fun ij ↦ (w ij.1 * w ij.2) • x ij) :=
      doubleNorm_sum_le hp _ _
    _ = N * doubleNorm ν p x := by simp [N]

end MeasureTheory.Measure
