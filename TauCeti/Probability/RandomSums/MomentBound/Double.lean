/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.MomentBound.Rademacher
public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Moment comparison for double random sums

If the `q`-th moment of every single random sum is at most `K` times its `p`-th moment,
where `p ≤ q`, the corresponding double random sums satisfy the same comparison with
multiplier `K²`. Apply the single-sum bound in each variable and interchange the mixed
moments by Minkowski's inequality. No independence of the products of row and column
coefficients is needed.

This estimate transfers bounds on entrywise multipliers between moments: applying it
to the masked array and the reverse comparison to the original array costs the square
of the product of the two single-sum moment multipliers.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.3, pp. 131–132.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [SigmaFinite ν]
  {p q : ℝ≥0∞} {K : ℝ≥0}

/-- A single-sum moment comparison from `p` to `q ≥ p` gives a double-sum moment comparison
with the squared multiplier. This includes moments below one and the essential supremum,
arbitrary sigma-finite coefficient laws, and incomplete seminormed spaces. -/
theorem MomentBound.doubleNorm_le (h : MomentBound ν E q p K) (hpq : p ≤ q)
    (x : ι × κ → E) : doubleNorm ν q x ≤ (K : ℝ≥0∞) ^ 2 * doubleNorm ν p x := by
  classical
  let μ := Measure.pi fun _ : ι ↦ ν
  let ρ := Measure.pi fun _ : κ ↦ ν
  let F : (ι → 𝕜) × (κ → 𝕜) → E :=
    fun z ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)
  have hF : AEStronglyMeasurable F (μ.prod ρ) :=
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable
  have hcol (a : ι → 𝕜) :
      eLpNorm (fun b ↦ F (a, b)) q ρ ≤ K * eLpNorm (fun b ↦ F (a, b)) p ρ := by
    have hsum : (fun b : κ → 𝕜 ↦ ∑ j, b j • ∑ i, a i • x (i, j)) =
        fun b ↦ F (a, b) := by
      funext b
      simp only [F, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm (b _)]
    simpa only [hsum] using h.eLpNorm_sum_smul_le (fun j ↦ ∑ i, a i • x (i, j))
  have hrow (b : κ → 𝕜) :
      eLpNorm (fun a ↦ F (a, b)) q μ ≤ K * eLpNorm (fun a ↦ F (a, b)) p μ := by
    simpa only [F, Finset.smul_sum, smul_smul] using
      h.eLpNorm_sum_smul_le (fun i ↦ ∑ j, b j • x (i, j))
  calc
    doubleNorm ν q x = eLpNorm (fun a ↦ eLpNorm (fun b ↦ F (a, b)) q ρ) q μ :=
      (doubleNorm_def ν q x).trans (eLpNorm_prod_eq_eLpNorm_eLpNorm hF)
    _ ≤ eLpNorm (fun a ↦ K * eLpNorm (fun b ↦ F (a, b)) p ρ) q μ :=
      eLpNorm_mono_eNorm hF.eLpNorm_prod_right (by simpa only [eNorm_eq_self] using hcol)
    _ = K * eLpNorm (fun a ↦ eLpNorm (fun b ↦ F (a, b)) p ρ) q μ :=
      eLpNorm_const_mul_ennreal hF.eLpNorm_prod_right
    _ ≤ K * eLpNorm (fun b ↦ eLpNorm (fun a ↦ F (a, b)) q μ) p ρ :=
      mul_le_mul' le_rfl (eLpNorm_eLpNorm_swap_le hF.prod_swap hpq)
    _ ≤ K * eLpNorm (fun b ↦ K * eLpNorm (fun a ↦ F (a, b)) p μ) p ρ :=
      mul_le_mul' le_rfl (eLpNorm_mono_eNorm (p := p)
        (g := fun b ↦ (K : ℝ≥0∞) * eLpNorm (fun a ↦ F (a, b)) p μ) hF.eLpNorm_prod_left
        (by simpa only [eNorm_eq_self] using hrow))
    _ = K * (K * eLpNorm (fun b ↦ eLpNorm (fun a ↦ F (a, b)) p μ) p ρ) := by
      rw [eLpNorm_const_mul_ennreal hF.eLpNorm_prod_left]
    _ = (K : ℝ≥0∞) ^ 2 * doubleNorm ν p x := by
      rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF, ← mul_assoc, ← pow_two]
      rw [doubleNorm_def]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E ι κ : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype κ]

/-- Positive finite moments of a double real-sign sum are comparable with the square of
Kahane's multiplier. The multiplier is one when the target moment is smaller. -/
theorem doubleNorm_rademacherMeasure_le_kahaneConst_sq_mul {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (x : ι × κ → E) :
    doubleNorm Probability.rademacherMeasure (.ofReal q) x ≤
      (kahaneConst p q : ℝ≥0∞) ^ 2 * doubleNorm Probability.rademacherMeasure (.ofReal p) x := by
  rcases le_total p q with hpq | hqp
  · exact (momentBound_rademacherMeasure hp hq).doubleNorm_le
      (ENNReal.ofReal_le_ofReal hpq) x
  · rw [kahaneConst_of_le hqp, ENNReal.coe_one, one_pow, one_mul, doubleNorm_def,
      doubleNorm_def]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp)

end MeasureTheory.Measure
