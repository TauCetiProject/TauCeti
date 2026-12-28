/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
public import TauCeti.Probability.RandomSums.Norm
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Semicontinuity of random norms

The random norm `MeasureTheory.Measure.lawNorm ν s x` of a finite tuple `x` is lower
semicontinuous in `x` for every coefficient law and every exponent, including laws without
finite moments and `s = ∞`: this is Fatou's lemma for the pointwise convergent random sums
(`MeasureTheory.Measure.lowerSemicontinuous_lawNorm`). In particular, the random norms of the
values of strongly measurable functions depend measurably on the point
(`MeasureTheory.Measure.measurable_lawNorm_apply`). For a probability law with a finite scalar
moment of order `s ≥ 1` the random norm is continuous (`MeasureTheory.MemLp.continuous_lawNorm`).

For `1 ≤ s` the random norm is moreover weakly lower semicontinuous. If every coordinate of a
net of tuples converges weakly, then the random norm of the limit is at most the lower limit of
the random norms (`MeasureTheory.Measure.lawNorm_le_liminf_of_tendsto_dual`). By the triangle
inequality the sublevel sets of the random norm are convex
(`MeasureTheory.Measure.convex_setOf_lawNorm_le`), so Mazur's lemma applies
(`QuasiconvexOn.le_liminf_of_tendsto_weak`). This is the step that passes bounds for random sums
of operators to weak operator limits.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 182–183.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal ComplexOrder

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι]

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The random norm of a finite sum is lower semicontinuous in its vector coefficients, for
every coefficient law and every exponent, including laws without finite moments. -/
theorem lowerSemicontinuous_lawNorm (ν : Measure 𝕜) (s : ℝ≥0∞) :
    LowerSemicontinuous (fun x : ι → E ↦ ν.lawNorm s x) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun b ↦ IsSeqClosed.isClosed
    fun {x y} hx hxy ↦ ?_
  have hm (w : ι → E) : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • w i)
      (Measure.pi fun _ : ι ↦ ν) :=
    (by fun_prop : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • w i)).aestronglyMeasurable
  have hlim : ∀ z : ι → 𝕜,
      Tendsto (fun n ↦ ∑ i, z i • x n i) atTop (𝓝 (∑ i, z i • y i)) := fun z ↦
    tendsto_finsetSum _ fun i _ ↦ ((continuous_apply i).tendsto y |>.comp hxy).const_smul (z i)
  calc ν.lawNorm s y ≤ atTop.liminf fun n ↦ ν.lawNorm s (x n) := by
        simp only [lawNorm_def]
        exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hm (x n)) _ (hm y) (.of_forall hlim)
    _ ≤ b := liminf_le_of_frequently_le' (.of_forall hx)

/-- The random norms of the values of finitely many strongly measurable functions depend
measurably on the point, for every coefficient law and every exponent. -/
theorem measurable_lawNorm_apply {T : Type*} [MeasurableSpace T] {ν : Measure 𝕜} {s : ℝ≥0∞}
    {f : ι → T → E} (hf : ∀ i, StronglyMeasurable (f i)) :
    Measurable fun t ↦ ν.lawNorm s fun i ↦ f i t := by
  borelize (ι → E)
  exact (lowerSemicontinuous_lawNorm ν s).measurable.comp
    (StronglyMeasurable.of_eval hf).measurable

end NormedField

/-- For a probability law with a finite scalar moment of order `s ≥ 1`, the random norm of order
`s` of a finite sum is continuous in its vector coefficients. -/
theorem _root_.MeasureTheory.MemLp.continuous_lawNorm {𝕜 E : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞}
    (hν : MemLp id s ν) (hs : 1 ≤ s) : Continuous (fun x : ι → E ↦ ν.lawNorm s x) := by
  refine continuous_of_le_add_edist (eLpNorm id s ν * Fintype.card ι)
    (ENNReal.mul_ne_top hν.eLpNorm_ne_top (ENNReal.natCast_ne_top _)) fun x y ↦ ?_
  have hsum : ∑ i, ‖(x - y) i‖ₑ ≤ Fintype.card ι * edist x y := by
    refine (Finset.sum_le_card_nsmul _ _ (edist x y) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Pi.sub_apply, ← eDist_eq_eNorm_sub]
    exact edist_le_pi_edist x y i
  calc ν.lawNorm s x = ν.lawNorm s (y + (x - y)) := by rw [add_sub_cancel]
    _ ≤ ν.lawNorm s y + ν.lawNorm s (x - y) := lawNorm_add_le hs _ _
    _ ≤ ν.lawNorm s y + eLpNorm id s ν * (Fintype.card ι * edist x y) := by
      gcongr
      exact (lawNorm_le_eLpNorm_mul_sum_eNorm hs _).trans (by gcongr)
    _ = _ := by rw [mul_assoc]

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜} {s : ℝ≥0∞}

omit [OpensMeasurableSpace 𝕜] in
/-- At exponents `s ≥ 1` the sublevel sets of the random norm are convex, by the triangle
inequality. The coefficient law is arbitrary. -/
theorem convex_setOf_lawNorm_le (hs : 1 ≤ s) (b : ℝ≥0∞) :
    Convex 𝕜 {w : ι → E | ν.lawNorm s w ≤ b} := by
  intro w hw w' hw' t t' ht ht' htt'
  obtain ⟨α, hα, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp ht
  obtain ⟨β, hβ, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp ht'
  have hαβ : α + β = 1 := by exact_mod_cast htt'
  simp only [mem_ofPred_eq] at hw hw' ⊢
  calc ν.lawNorm s ((α : 𝕜) • w + (β : 𝕜) • w')
      ≤ ‖(α : 𝕜)‖ₑ * b + ‖(β : 𝕜)‖ₑ * b := by
        refine (lawNorm_add_le hs _ _).trans ?_
        rw [lawNorm_smul, lawNorm_smul]
        gcongr
    _ = b := by
        rw [← add_mul]
        simp only [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hα, abs_of_nonneg hβ,
          ← ENNReal.ofReal_add hα hβ, hαβ]
        simp

/-- At exponents `s ≥ 1` the random norm is weakly lower semicontinuous: if every coordinate of
a net of tuples converges weakly, then the random norm of the limit tuple is at most the lower
limit of the random norms. The coefficient law is arbitrary. -/
theorem lawNorm_le_liminf_of_tendsto_dual {α : Type*} {l : Filter α} (hs : 1 ≤ s)
    {x : α → ι → E} {y : ι → E}
    (hx : ∀ i (f : StrongDual 𝕜 E), Tendsto (fun a ↦ f (x a i)) l (𝓝 (f (y i)))) :
    ν.lawNorm s y ≤ l.liminf fun a ↦ ν.lawNorm s (x a) := by
  classical
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  -- The sublevel sets of the random norm are convex, by the triangle inequality.
  have hq : QuasiconvexOn ℝ univ (fun w : ι → E ↦ ν.lawNorm s w) := fun b ↦ by
    simpa only [sep_univ] using convex_RCLike_iff_convex_real.1 (convex_setOf_lawNorm_le hs b)
  refine hq.le_liminf_of_tendsto_weak (𝕜 := 𝕜)
    ((lowerSemicontinuous_lawNorm ν s).lowerSemicontinuousWithinAt _ _)
    (.of_forall fun _ ↦ mem_univ _) ?_
  exact TauCeti.tendsto_toWeakSpace_pi_of_forall fun i ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 (hx i)

end MeasureTheory.Measure
