/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.IndependentSeries.PartialSum
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Moment
import TauCeti.Probability.IndependentSeries.LevyEquivalence

/-!
# Extended moment norms of independent partial sums

For a series of independent random vectors converging in probability to a specified
limit, the moment norms of the partial sums converge to the moment norm of that limit.
The moments can be infinite. No symmetry, integrability or completeness is required.

Lévy's equivalence theorem gives almost sure convergence. The norm of the remainder
is then an almost sure limit of functions of the future coordinates, independent of
the prefix. This allows finite moment inequalities to pass to the series unchanged.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply partialSum_add_eq_add_partialSum
  aestronglyMeasurable_partialSum)
open scoped Topology ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {X : ℕ → Ω → E} {S : Ω → E}

/-- A partial sum of an almost surely convergent independent series is independent
of the norm of the remainder, even in a nonseparable target. -/
theorem indepFun_partialSum_norm_sub (hi : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 (S ω))) (n : ℕ) :
    IndepFun (partialSum X n) (fun ω ↦ ‖S ω - partialSum X n ω‖) μ := by
  -- On each block's law the evaluations are a.e. strongly measurable, even if
  -- addition is not jointly measurable on the ambient product measurable space.
  have heval {ι : Type} [Countable ι] (g : ι → ℕ) (i : ι) :
      AEStronglyMeasurable (fun z : ι → E ↦ z i) (μ.map fun ω j ↦ X (g j) ω) := by
    have hm : AEMeasurable (fun ω j ↦ X (g j) ω) μ :=
      aemeasurable_pi_iff.2 fun j ↦ (hX (g j)).aemeasurable
    have h := (measurable_pi_apply (X := fun _ : ι ↦ E) i).aemeasurable.map_map_of_aemeasurable hm
    exact AEStronglyMeasurable.comp_measurable (g := id)
      (by rw [h]; exact (hX (g i)).aestronglyMeasurable_id_map) (measurable_pi_apply i)
  let A (z : Fin n → E) := ∑ i, z i
  let B (z : ℕ → E) := limsup (fun m ↦ ‖∑ i ∈ Finset.range m, z i‖) atTop
  have hA : AEMeasurable A (μ.map fun ω (j : Fin n) ↦ X j ω) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ heval Fin.val i).aemeasurable
  have hB : AEMeasurable B (μ.map fun ω j ↦ X (n + j) ω) :=
    AEMeasurable.limsup fun m ↦ (Finset.aestronglyMeasurable_fun_sum (Finset.range m)
      fun i _ ↦ heval (n + ·) i).norm.aemeasurable
  refine ((hi.indepFun_prefix_shift (fun i ↦ (hX i).aemeasurable) n).comp₀
    (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable)
    (aemeasurable_pi_iff.2 fun i ↦ (hX (n + i)).aemeasurable) hA hB).congr ?_ ?_
  · exact .of_forall fun ω ↦ (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n).trans
      (partialSum_apply X n ω).symm
  filter_upwards [hc] with ω hω
  have ht : Tendsto (fun m ↦ partialSum X (n + m) ω) atTop (𝓝 (S ω)) :=
    hω.comp (show Tendsto (fun m ↦ n + m) atTop atTop from by
      simpa only [Nat.add_comm n] using tendsto_add_atTop_nat n)
  have he := (ht.sub_const (partialSum X n ω)).norm.limsup_eq
  simp only [partialSum_add_eq_add_partialSum, add_sub_cancel_left] at he
  simpa only [Function.comp_def, B, partialSum_apply] using he

/-- **Convergence of extended moment norms for independent series.** Convergence of
the partial sums in probability implies convergence of their moment norms at every
exponent, including the essential supremum and positive exponents below one. -/
theorem tendsto_eLpNorm_partialSum_of_tendstoInMeasure (hi : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hc : TendstoInMeasure μ (partialSum X) atTop S) (p : ℝ≥0∞) :
    Tendsto (fun n ↦ eLpNorm (partialSum X n) p μ) atTop (𝓝 (eLpNorm S p μ)) := by
  have := hi.isProbabilityMeasure
  have ht := hi.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable hX hc
  exact tendsto_eLpNorm_of_ae_tendsto_of_indepFun
    (fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hX i)) ht
    (fun n ↦ (hi.indepFun_partialSum_norm_sub hX ht n).comp
      continuous_norm.measurable measurable_id) p

end ProbabilityTheory.iIndepFun
