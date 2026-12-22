/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.MetricSpace.PartitionOfUnity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.Distributions.Gaussian.Limit

/-!
# Continuous Gaussian processes as Gaussian vectors in the space of continuous maps

Let `K` be a compact metrizable space and `F` a separable normed space. A random continuous map
`X : Ω → C(K, F)` whose evaluations form a Gaussian process has a Gaussian law on `C(K, F)`: every
continuous linear functional of `X`, not only the finite combinations of evaluations, is a real
Gaussian variable. This makes the theory of Gaussian measures on Banach spaces, such as Fernique's
theorem and the description of the support, available for the laws of continuous Gaussian
processes.

The proof approximates a path `x` by the finite combinations `∑ i, ρ i • x (t i)` of its values,
where `ρ` is a partition of unity subordinate to a cover by small balls centred at the `t i`.

## Main results

* `ContinuousMap.exists_tendsto_sum_smul_eval`: continuous maps on a compact metrizable space are
  uniform limits of combinations of their values at finitely many points, with coefficient
  functions that do not depend on the map.
* `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_continuousMap`: a continuous Gaussian process
  has a Gaussian law on `C(K, F)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

/-- On a compact metrizable space, a continuous map is the uniform limit of the combinations
`∑ i : J n, ρ n i • x i` of its values on finite sets `J n`; the coefficient functions `ρ n i` are
the same for all maps. -/
theorem ContinuousMap.exists_tendsto_sum_smul_eval (K F : Type*) [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace.MetrizableSpace K] [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    ∃ (J : ℕ → Finset K) (ρ : ∀ n, J n → C(K, ℝ)), ∀ x : C(K, F),
      Tendsto (fun n ↦ ∑ i : J n, ρ n i • ContinuousMap.const K (x i)) atTop (𝓝 x) := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have key (n : ℕ) : ∃ (J : Finset K) (ρ : PartitionOfUnity J K), ∀ i t, ρ i t ≠ 0 →
      dist (i : K) t < 1 / (n + 1 : ℝ) := by
    obtain ⟨J, -, hJ⟩ := (isCompact_univ (X := K)).elim_nhds_subcover
      (fun t ↦ Metric.ball t (1 / (n + 1 : ℝ))) fun t _ ↦ Metric.ball_mem_nhds t (by positivity)
    obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
      (fun i : J ↦ Metric.ball (i : K) (1 / (n + 1 : ℝ))) (fun _ ↦ Metric.isOpen_ball)
      (by simpa only [Set.iUnion_subtype] using hJ)
    refine ⟨J, ρ, fun i t ht ↦ ?_⟩
    rw [dist_comm]
    exact hρ i (subset_closure ht)
  choose J ρ hρ using key
  refine ⟨J, fun n i ↦ ρ n i, fun x ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hx⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ (ContinuousMap.dist_le (half_pos hε).le).2 (fun t ↦ ?_) |>.trans_lt
    (half_lt_self hε)⟩
  have hmem := (ρ n).finsum_smul_mem_convex (g := fun i _ ↦ x i) (Set.mem_univ t)
    (fun i hi ↦ Metric.mem_closedBall.2 (hx ((hρ n i t hi).trans
      ((Nat.one_div_le_one_div hn).trans_lt hN))).le) (convex_closedBall (x t) (ε / 2))
  simpa [finsum_eq_sum_of_fintype] using hmem

/-- **A continuous Gaussian process is a Gaussian vector.** If the evaluations of a random
continuous map `X` on a compact metrizable space form a Gaussian process, then `X` has a Gaussian
law on `C(K, F)`. -/
theorem ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_continuousMap {K F : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → C(K, F)} (hX : IsGaussianProcess (fun t ω ↦ X ω t) P) : HasGaussianLaw X P := by
  obtain ⟨J, ρ, hρ⟩ := ContinuousMap.exists_tendsto_sum_smul_eval K F
  let L (n : ℕ) : (J n → F) →L[ℝ] C(K, F) :=
    { toFun := fun v ↦ ∑ i, ρ n i • ContinuousMap.const K (v i)
      map_add' := fun v w ↦ by
        ext t
        simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext t
        simp [Finset.smul_sum, smul_comm c]
      cont := ContinuousMap.continuous_of_continuous_uncurry _ (by
        simp only [Function.uncurry_def, FunLike.coe_sum, Finset.sum_apply,
          ContinuousMap.smul_apply', ContinuousMap.const_apply]
        fun_prop) }
  exact hasGaussianLaw_of_ae_tendsto (fun n ↦ (hX.hasGaussianLaw (J n)).map_fun (L n))
    (ContinuousMap.aemeasurable_iff_eval.2 hX.aemeasurable)
    (ae_of_all P fun ω ↦ hρ (X ω))
