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
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Semicontinuity of random norms

The random norm `MeasureTheory.Measure.lawNorm ν s x` of a finite tuple `x` is lower
semicontinuous in `x` for every coefficient law and every exponent, including laws without
finite moments and `s = ∞`: this is Fatou's lemma for the pointwise convergent random sums
(`MeasureTheory.Measure.lowerSemicontinuous_lawNorm`).

For `1 ≤ s` the random norm is moreover weakly lower semicontinuous. If every coordinate of a
net of tuples converges weakly, then the random norm of the limit is at most the lower limit of
the random norms (`MeasureTheory.Measure.lawNorm_le_liminf_of_tendsto_dual`). By the triangle
inequality the sublevel sets of the random norm are convex, so Mazur's lemma applies
(`QuasiconvexOn.le_liminf_of_tendsto_weak`). This is the step that passes bounds for random sums
of operators to weak operator limits.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 182–183.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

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

end NormedField

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- At exponents `s ≥ 1` the random norm is weakly lower semicontinuous: if every coordinate of
a net of tuples converges weakly, then the random norm of the limit tuple is at most the lower
limit of the random norms. The coefficient law is arbitrary. -/
theorem lawNorm_le_liminf_of_tendsto_dual {α : Type*} {l : Filter α} (hs : 1 ≤ s)
    {x : α → ι → E} {y : ι → E}
    (hx : ∀ i (f : StrongDual 𝕜 E), Tendsto (fun a ↦ f (x a i)) l (𝓝 (f (y i)))) :
    ν.lawNorm s y ≤ l.liminf fun a ↦ ν.lawNorm s (x a) := by
  classical
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  -- The sublevel sets of the random norm are convex, by the triangle inequality.
  have hq : QuasiconvexOn ℝ univ (fun w : ι → E ↦ ν.lawNorm s w) := by
    intro b w hw w' hw' t t' ht ht' htt'
    refine ⟨mem_univ _, ?_⟩
    rw [← algebraMap_smul 𝕜 t w, ← algebraMap_smul 𝕜 t' w']
    calc ν.lawNorm s ((algebraMap ℝ 𝕜 t) • w + (algebraMap ℝ 𝕜 t') • w')
        ≤ ‖algebraMap ℝ 𝕜 t‖ₑ * ν.lawNorm s w + ‖algebraMap ℝ 𝕜 t'‖ₑ * ν.lawNorm s w' := by
          rw [← lawNorm_smul, ← lawNorm_smul]
          exact lawNorm_add_le hs _ _
      _ ≤ ENNReal.ofReal t * b + ENNReal.ofReal t' * b := by
          rw [eNorm_algebraMap', eNorm_algebraMap', Real.eNorm_of_nonneg ht,
            Real.eNorm_of_nonneg ht']
          gcongr
          exacts [hw.2, hw'.2]
      _ = b := by rw [← add_mul, ← ENNReal.ofReal_add ht ht', htt', ENNReal.ofReal_one, one_mul]
  refine hq.le_liminf_of_tendsto_weak (𝕜 := 𝕜)
    ((lowerSemicontinuous_lawNorm ν s).lowerSemicontinuousWithinAt _ _)
    (.of_forall fun _ ↦ mem_univ _) ?_
  -- A functional on tuples is the sum of its restrictions to the coordinates.
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
  have hf (w : ι → E) :
      f w = ∑ i, (f.comp (ContinuousLinearMap.single 𝕜 (fun _ ↦ E) i)) (w i) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    rw [← _root_.map_sum, Finset.univ_sum_single]
  simp only [hf]
  exact tendsto_finsetSum _ fun i _ ↦ hx i _

end MeasureTheory.Measure
