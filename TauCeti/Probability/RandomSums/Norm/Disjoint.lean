/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Random sums with disjoint function coefficients

When at most one coefficient is nonzero almost everywhere, the random norm is a scalar
moment times the norm of the surviving term. Consequently the spatial `Lᵖ` norm is given
by a weighted `ℓᵖ` norm, even when the random moment differs from `p`. This is the disjoint
counterpart of `MeasureTheory.eLpNorm_lawNorm_two_smul` for orthogonal sums. It identifies
the finite cotype tests inside estimates for random sums with function coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 7.2.7, pp. 80–81.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {𝕜 E Ω ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p s : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For pairwise a.e. disjoint scalar functions, the spatial `Lᵖ` norm of the random
`Lˢ` norm is the scalar `s`-moment times the `ℓᵖ` norm of the products `‖fᵢ‖ₚ ‖xᵢ‖`.
Both norms may be infinite. No symmetry of the probability law is required. -/
theorem eLpNorm_lawNorm_smul_of_pairwise_aedisjoint (hν : AEStronglyMeasurable id ν)
    {f : ι → Ω → 𝕜} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hd : Pairwise fun i j ↦ AEDisjoint μ (Function.support (f i)) (Function.support (f j)))
    (x : ι → E) :
    eLpNorm (fun w ↦ ν.lawNorm s (fun i ↦ f i w • x i)) p μ =
      eLpNorm id s ν * eLpNorm (fun i ↦ eLpNorm (f i) p μ * ‖x i‖ₑ) p Measure.count := by
  classical
  let F := fun w ↦ WithLp.toLp p (fun i ↦ f i w • x i)
  have hF : AEStronglyMeasurable F μ :=
    .of_eval_piLp fun i ↦ (hf i).smul_const (x i)
  have hdisj : ∀ᵐ w ∂μ, ∀ i j, i ≠ j → f i w ≠ 0 → f j w = 0 := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hd hij)] with w hw
    exact fun _ hi ↦ Classical.byContradiction fun hj ↦ hw ⟨hi, hj⟩
  have heq : (fun w ↦ ν.lawNorm s (fun i ↦ f i w • x i)) =ᵐ[μ]
      fun w ↦ eLpNorm id s ν * ‖F w‖ₑ := by
    filter_upwards [hdisj] with w hw
    by_cases h : ∀ i, f i w = 0
    · simp [F, h, ← Pi.zero_def]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hsingle : (fun j ↦ f j w • x j) = Pi.single i (f i w • x i) := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      simp [hw i j (Ne.symm hj) hi, hj]
    simp only [F, hsingle, hν.lawNorm_single, PiLp.toLp_single, ← ofReal_norm, PiLp.norm_single]
  rw [eLpNorm_congr_ae heq, eLpNorm_const_mul_ennreal hF.eNorm.aestronglyMeasurable,
    eLpNorm_eNorm _ hF, ← eLpNorm_count_eLpNorm_eval_piLp]
  congr 2
  funext i
  exact (hf i).eLpNorm_smul_const (x i) p

end MeasureTheory
