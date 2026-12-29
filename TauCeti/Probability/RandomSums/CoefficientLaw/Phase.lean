/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.Norm.Index

/-!
# Random norms of Bochner functions with phase coefficients

For the uniform law on the complex unit circle and `1 ≤ p < ∞`, the random norm of order `p` of
finitely many elements of `Lᵖ(μ; E)` is the `Lᵖ` seminorm of the randomized sum of representatives
in the spatial and the phase variables jointly
(`MeasureTheory.Measure.lawNorm_phaseLaw_Lp_eq_eLpNorm_prod`). The phases are modelled by any
invariant probability measure on the circle. This translates estimates for random norms in Bochner
spaces, in particular bounds for families of operators between them, into estimates for functions on
the product space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–14.
-/

public section

open TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

/-- For uniform phases and `1 ≤ p < ∞`, the random norm of finitely many elements of `Lᵖ(μ; E)` is
the joint `Lᵖ` seminorm, in the spatial and the phase variables, of the randomized sum of any
representatives. The spatial measure need not be σ-finite. -/
theorem lawNorm_phaseLaw_Lp_eq_eLpNorm_prod {S ι E : Type*} [MeasurableSpace S] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure S} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {σ : Measure Circle} [IsProbabilityMeasure σ] [σ.IsMulLeftInvariant] {F : ι → Lp E p μ}
    {f : ι → S → E} (h : ∀ i, F i =ᵐ[μ] f i) :
    phaseLaw.lawNorm p F = eLpNorm (fun z : S × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • f i z.1) p
      (μ.prod (Measure.pi fun _ ↦ σ)) := by
  let e := Fintype.equivFin ι
  have key := eLpNorm_sum_circle_smul_prod_eq_eLpNorm_steinhausMoment (ν := σ) e
    (fun i ↦ (Lp.aestronglyMeasurable (F i)).congr (h i)) p.toReal
  rw [ENNReal.ofReal_toReal hp] at key
  rw [key, aestronglyMeasurable_id.lawNorm_Lp_eq_eLpNorm_lawNorm hp,
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_all_iff.2 h] with t ht
  have hphase := lawNorm_phaseLaw p.toReal fun j ↦ f (e.symm j) t
  rw [ENNReal.ofReal_toReal hp] at hphase
  rw [Function.comp_apply, ← hphase, funext ht]
  exact (lawNorm_comp_equiv e.symm fun i ↦ f i t).symm

end MeasureTheory.Measure
