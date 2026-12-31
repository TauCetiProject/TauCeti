/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Convex.PartitionOfUnity
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Integral.Prod.LocallyIntegrable
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import TauCeti.Probability.Kernel.Integral
import TauCeti.Topology.ContinuousMap.SecondCountableSpace

/-!
# Conditional kernels as limits of averages over small balls

Let `ρ` be a measure on `X × Y`, where `X` is a second countable metric space with the Besicovitch
covering property, for instance a subset of a finite-dimensional real normed space, and `Y` is a
compact second countable space. Suppose that the first marginal `ρ.fst` is locally finite and that a
kernel `κ` disintegrates `ρ`, that is, `ρ.fst ⊗ₘ κ = ρ`. Then at `ρ.fst`-almost every `x`, the
averages of `ρ` over the cylinders `B_r(x) × Y` converge weakly to `δ_x ⊗ κ x` as `r → 0⁺`: for
every continuous `f` on `X × Y` with values in a normed space,

`(1 / ρ(B_r(x) × Y)) ∫_{B_r(x) × Y} f dρ → ∫ f(x, y) dκ_x(y)`.

The exceptional null set does not depend on `f`. This recovers the conditional measure at almost
every point from the measure `ρ` near the fibre over that point.

## Main results

* `ProbabilityTheory.Kernel.ae_tendsto_setAverage_preimage_closedBall` and
  `ProbabilityTheory.Kernel.ae_tendsto_setAverage_preimage_ball`: the convergence above, for closed
  and for open balls.
* `ProbabilityTheory.Kernel.ae_tendsto_setAverage_closedBall_integral` and
  `ProbabilityTheory.Kernel.ae_tendsto_setAverage_ball_integral`: for any locally finite measure `μ`
  on `X` and any finite kernel `κ`, at `μ`-almost every `x` the averages over small balls about `x`
  of the fibre integrals `z ↦ ∫ f(z, y) dκ_z(y)` tend to the fibre integral over `x`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 38.4, where this is applied to varifolds.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Topology TopologicalSpace
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {X Y F : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {κ : Kernel X Y} [IsFiniteKernel κ]

/-- The averages over small balls about `x` of the fibre integrals of `f` tend to the fibre integral
over `x` as soon as this holds for functions of `y` alone that are arbitrarily close to
`f (x, ·)`. -/
private theorem tendsto_setAverage_of_forall_exists_dist_lt {f : C(X × Y, F)} {x : X}
    (h : ∀ δ > 0, ∃ g : C(Y, F), dist (f.curry x) g < δ ∧
      Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, g y ∂κ z ∂μ) (𝓝[>] 0)
        (𝓝 (∫ y, g y ∂κ x))) :
    Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, f (z, y) ∂κ z ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set C := κ.bound.toReal
  have : 0 ≤ C := ENNReal.toReal_nonneg
  obtain ⟨δ, hδ, hCδ⟩ : ∃ δ > 0, C * δ < ε / 4 :=
    ⟨ε / 4 / (C + 1), by positivity, by
      rw [mul_div_left_comm]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (lt_add_one C))⟩
  obtain ⟨g, hg, hgx⟩ := h δ hδ
  -- Fibre integrals of `f` and `g` are close where `f` is close to `g`.
  have hdiff (z : X) {c : ℝ} (hz : dist (f.curry z) g ≤ c) :
      ‖∫ y, f (z, y) ∂κ z - ∫ y, g y ∂κ z‖ ≤ C * c := by
    have hfz : Continuous fun y ↦ f (z, y) := by fun_prop
    rw [← integral_sub (hfz.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine κ.norm_integral_le_bound_mul (dist_nonneg.trans hz) (Eventually.of_forall fun y ↦ ?_)
    rw [← dist_eq_norm, ← ContinuousMap.curry_apply]
    exact (ContinuousMap.dist_apply_le_dist y).trans hz
  obtain ⟨s, hs, hFi⟩ := f.continuous.locallyIntegrable_integral_kernel κ μ x
  obtain ⟨t, ht, hgi⟩ := Continuous.locallyIntegrable_integral_kernel
    (f := fun p : X × Y ↦ g p.2) (by fun_prop) κ μ x
  obtain ⟨η, hη, hηf⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (f.curry.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ))
    (inter_mem hs ht))
  filter_upwards [Ioo_mem_nhdsGT hη, Metric.tendsto_nhds.1 hgx (ε / 4) (by positivity)]
    with r hr hgr
  have hsub := (closedBall_subset_ball hr.2).trans hηf
  have h₁ := TauCeti.norm_setAverage_le_of_norm_le_const (μ := μ)
    (by positivity) fun z hz ↦ hdiff z (c := δ + δ)
      ((dist_triangle _ (f.curry x) _).trans (add_le_add (mem_ball.1 (hsub hz).1).le hg.le))
  rw [setAverage_fun_sub (hFi.mono_set (hsub.trans (inter_subset_right.trans inter_subset_left)))
    (hgi.mono_set (hsub.trans (inter_subset_right.trans inter_subset_right)))] at h₁
  have h₂ := hdiff x hg.le
  rw [← dist_eq_norm] at h₁ h₂
  rw [dist_comm] at h₂
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- If at the point `x` the averages over small balls of the fibre integrals of every continuous
real function of `y` alone tend to its fibre integral, then so do those of every continuous function
on `X × Y`, with values in any Banach space. -/
private theorem tendsto_setAverage_integral_of_forall_real [CompleteSpace F] {x : X}
    (hreal : ∀ φ : C(Y, ℝ), Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, φ y ∂κ z ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, φ y ∂κ x))) (f : C(X × Y, F)) :
    Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, f (z, y) ∂κ z ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  -- A vector-valued function of `y` is uniformly close to a finite sum `∑ ψ k • v k` with real
  -- functions `ψ k` and vectors `v k`.
  refine tendsto_setAverage_of_forall_exists_dist_lt fun δ hδ ↦ ?_
  obtain ⟨s, ψ, hψ⟩ :=
    (f.curry x).exists_partitionOfUnity_dist_finsum_smul_le (half_pos hδ)
  simp only [finsum_eq_sum_of_fintype] at hψ
  refine ⟨⟨fun y ↦ ∑ k, ψ k y • f.curry x k, by fun_prop⟩, ?_, ?_⟩
  · exact ((ContinuousMap.dist_le (half_pos hδ).le).2 fun y ↦
      (dist_comm _ _).trans_le (hψ y)).trans_lt (half_lt_self hδ)
  · have hint (z : X) : ∫ y, ∑ k, ψ k y • f.curry x k ∂κ z =
        ∑ k, (∫ y, ψ k y ∂κ z) • f.curry x k := by
      rw [integral_finsetSum _ fun k _ ↦ ((ψ k).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)).smul_const _]
      simp only [integral_smul_const]
    simp only [ContinuousMap.coe_mk, hint]
    refine (tendsto_finsetSum Finset.univ fun k _ ↦
      (hreal (ψ k)).smul_const (f.curry x k)).congr' ?_
    obtain ⟨η, hη, hηi⟩ : ∃ η > 0,
        ∀ k, IntegrableOn (fun z ↦ ∫ y, ψ k y ∂κ z) (ball x η) μ := by
      choose t ht hti using fun k ↦
        Continuous.locallyIntegrable_integral_kernel (f := fun p : X × Y ↦ ψ k p.2)
          (by fun_prop) κ μ x
      obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.1 (iInter_mem.2 ht)
      exact ⟨η, hη, fun k ↦ (hti k).mono_set (hηt.trans (iInter_subset t k))⟩
    filter_upwards [Ioo_mem_nhdsGT hη] with r hr
    rw [setAverage_fun_finsetSum fun k _ ↦
      ((hηi k).mono_set (closedBall_subset_ball hr.2)).smul_const _]
    simp only [average_smul_const]

variable (μ κ) in
/-- **Lebesgue differentiation of fibre integrals over closed balls.** Let `μ` be a locally finite
measure on `X` and `κ` a finite kernel. Then for `μ`-almost every `x` and every continuous
`f : X × Y → F`, the averages of `z ↦ ∫ f(z, y) dκ_z(y)` over the balls `closedBall x r` tend to
`∫ f(x, y) dκ_x(y)` as `r → 0⁺`. The exceptional null set does not depend on `f`. -/
theorem ae_tendsto_setAverage_closedBall_integral [HasBesicovitchCovering X] :
    ∀ᵐ x ∂μ, ∀ f : C(X × Y, F),
      Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, f (z, y) ∂κ z ∂μ) (𝓝[>] 0)
        (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [average_eq, integral_of_not_completeSpace hF]
  have := ContinuousMap.secondCountableTopology_of_compactSpace (X := Y) (Y := ℝ)
  -- By Lebesgue's differentiation theorem the claim holds for a countable dense set of real
  -- functions of `y` alone, hence for all real functions.
  filter_upwards [ae_all_iff.2 fun n ↦
    Besicovitch.ae_tendsto_average_closedBall μ
      (Continuous.locallyIntegrable_integral_kernel
        (f := fun p : X × Y ↦ denseSeq C(Y, ℝ) n p.2) (by fun_prop) κ μ)] with x hx
  refine tendsto_setAverage_integral_of_forall_real fun φ ↦ ?_
  simpa only [ContinuousMap.comp_apply, ContinuousMap.snd_apply] using
    tendsto_setAverage_of_forall_exists_dist_lt (μ := μ) (κ := κ)
      (f := φ.comp ContinuousMap.snd) (x := x) fun δ hδ ↦
        have ⟨n, hn⟩ := (denseRange_denseSeq C(Y, ℝ)).exists_dist_lt
          ((φ.comp ContinuousMap.snd : C(X × Y, ℝ)).curry x) hδ
        ⟨_, hn, hx n⟩

variable (μ κ) in
/-- **Lebesgue differentiation of fibre integrals over open balls.** Let `μ` be a locally finite
measure on `X` and `κ` a finite kernel. Then for `μ`-almost every `x` and every continuous
`f : X × Y → F`, the averages of `z ↦ ∫ f(z, y) dκ_z(y)` over the balls `ball x r` tend to
`∫ f(x, y) dκ_x(y)` as `r → 0⁺`. The exceptional null set does not depend on `f`. -/
theorem ae_tendsto_setAverage_ball_integral [HasBesicovitchCovering X] :
    ∀ᵐ x ∂μ, ∀ f : C(X × Y, F),
      Tendsto (fun r ↦ ⨍ z in ball x r, ∫ y, f (z, y) ∂κ z ∂μ) (𝓝[>] 0)
        (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  filter_upwards [ae_tendsto_setAverage_closedBall_integral (F := F) μ κ] with x hx f
  exact TauCeti.tendsto_setAverage_preimage_ball_of_closedBall measurable_id
    (by rw [Filter.comap_id]; exact μ.finiteAt_nhds x)
    (by rw [Filter.comap_id]; exact f.continuous.locallyIntegrable_integral_kernel κ μ x) (hx f)

variable {ρ : Measure (X × Y)} [IsLocallyFiniteMeasure ρ.fst]

/-- **Conditional measures are limits of averages over closed balls.** If `κ` disintegrates `ρ` over
its first marginal, then for `ρ.fst`-almost every `x` and every continuous `f : X × Y → F`, the
averages of `f` over the cylinders `closedBall x r × Y` tend to `∫ f(x, y) dκ_x(y)` as `r → 0⁺`. The
exceptional null set does not depend on `f`. -/
theorem ae_tendsto_setAverage_preimage_closedBall [HasBesicovitchCovering X] {κ : Kernel X Y}
    (hκ : ρ.fst ⊗ₘ κ = ρ) :
    ∀ᵐ x ∂ρ.fst, ∀ f : C(X × Y, F),
      Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' closedBall x r, f p ∂ρ) (𝓝[>] 0)
        (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  rcases eq_or_ne ρ.fst 0 with h0 | h0
  · simp [h0]
  obtain ⟨κ', hκκ', _⟩ :=
    exists_ae_eq_isMarkovKernel (Measure.ae_isProbabilityMeasure_of_compProd_fst_eq hκ) h0
  have hκ' : ρ.fst ⊗ₘ κ' = ρ := by
    by_cases hs : IsSFiniteKernel κ
    · rw [← Measure.compProd_congr hκκ', hκ]
    · have hρ : ρ = 0 := by rw [← hκ, Measure.compProd_of_not_isSFiniteKernel _ _ hs]
      simp [hρ]
  filter_upwards [ae_tendsto_setAverage_closedBall_integral (F := F) ρ.fst κ', hκκ']
    with x hx hxκ f
  rw [hxκ]
  obtain ⟨s, hs, hfs⟩ := f.continuous.integrableAtFilter_comap_fst ρ x
  obtain ⟨η, hη, hηs⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 hs
  refine (hx f).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hη] with r hr
  exact (Measure.setAverage_preimage_fst hκ' isClosed_closedBall.measurableSet
    (hfs.mono_set ((preimage_mono (closedBall_subset_ball hr.2)).trans hηs))).symm

/-- **Conditional measures are limits of averages over open balls.** If `κ` disintegrates `ρ` over
its first marginal, then for `ρ.fst`-almost every `x` and every continuous `f : X × Y → F`, the
averages of `f` over the cylinders `ball x r × Y` tend to `∫ f(x, y) dκ_x(y)` as `r → 0⁺`. The
exceptional null set does not depend on `f`. -/
theorem ae_tendsto_setAverage_preimage_ball [HasBesicovitchCovering X] {κ : Kernel X Y}
    (hκ : ρ.fst ⊗ₘ κ = ρ) :
    ∀ᵐ x ∂ρ.fst, ∀ f : C(X × Y, F),
      Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' ball x r, f p ∂ρ) (𝓝[>] 0)
        (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  filter_upwards [ae_tendsto_setAverage_preimage_closedBall (F := F) hκ] with x hx f
  obtain ⟨s, hs, hsfin⟩ := ρ.fst.finiteAt_nhds x
  -- `Measure.fst` is by definition the pushforward along `Prod.fst`.
  rw [Measure.fst] at hsfin
  exact TauCeti.tendsto_setAverage_preimage_ball_of_closedBall measurable_fst
    ⟨_, preimage_mem_comap hs, (Measure.le_map_apply measurable_fst.aemeasurable s).trans_lt hsfin⟩
    (f.continuous.integrableAtFilter_comap_fst ρ x) (hx f)

end ProbabilityTheory.Kernel
