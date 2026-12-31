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
import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import TauCeti.Topology.ContinuousMap.SecondCountableSpace

/-!
# Conditional kernels as limits of averages over small balls

Let `ρ` be a measure on `X × Y`, where `X` is a metric space with the Besicovitch covering property,
for instance a subset of a finite-dimensional real normed space, and `Y` is a compact second
countable space. Suppose that the first marginal `ρ.fst` is locally finite and that a kernel
`κ` disintegrates `ρ`, that is, `ρ.fst ⊗ₘ κ = ρ`. Then at `ρ.fst`-almost every `x`, the averages of
`ρ` over the cylinders `B_r(x) × Y` converge weakly to `δ_x ⊗ κ x` as `r → 0⁺`: for every
continuous `f` on `X × Y` with values in a normed space,

`(1 / ρ(B_r(x) × Y)) ∫_{B_r(x) × Y} f dρ → ∫ f(x, y) dκ_x(y)`.

The exceptional null set does not depend on `f`. This recovers the conditional measure at almost
every point from the measure `ρ` near the fibre over that point.

## Main results

* `TauCeti.norm_setAverage_sub_setAverage_le`: averages of two functions within `c` of each other
  are within `c` of each other.
* `TauCeti.tendsto_setAverage_preimage_ball_of_closedBall`: averages over the preimages of open
  balls about a point converge when those over the preimages of closed balls do.
* `ProbabilityTheory.Kernel.ae_tendsto_setAverage_preimage_closedBall` and
  `ProbabilityTheory.Kernel.ae_tendsto_setAverage_preimage_ball`: the convergence above, for closed
  and for open balls.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 38.4, where this is applied to varifolds.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Topology TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
/-- If `f` and `g` differ by at most `c` on a set of finite measure, so do their averages. -/
theorem norm_setAverage_sub_setAverage_le {μ : Measure X} {s : Set X} {f g : X → F} {c : ℝ}
    (hs : μ s ≠ ∞) (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) (hc : 0 ≤ c)
    (h : ∀ x ∈ s, ‖f x - g x‖ ≤ c) : ‖⨍ x in s, f x ∂μ - ⨍ x in s, g x ∂μ‖ ≤ c := by
  rw [setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub hf hg, norm_smul, norm_inv,
    Real.norm_of_nonneg measureReal_nonneg]
  refine inv_mul_le_of_le_mul₀ measureReal_nonneg hc ?_
  rw [mul_comm]
  exact norm_setIntegral_le_of_norm_le_const hs.lt_top h

/-- If the averages of `f` over the preimages under `π` of the closed balls about `x` converge to
`L` as the radius tends to `0`, then so do its averages over the preimages of the open balls about
`x`: an open ball is the increasing union of the closed balls of smaller radii. -/
theorem tendsto_setAverage_preimage_ball_of_closedBall {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {π : Z → X} (hπ : Measurable π) {f : Z → F} {x : X} {L : F}
    (hμ : μ.FiniteAtFilter ((𝓝 x).comap π)) (hf : IntegrableAtFilter f ((𝓝 x).comap π) μ)
    (h : Tendsto (fun r ↦ ⨍ y in π ⁻¹' closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r ↦ ⨍ y in π ⁻¹' ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨s, hs, hfs⟩ := hf
  obtain ⟨t, ht, htfin⟩ := hμ
  obtain ⟨δ, hδ, hδst⟩ := (Metric.nhds_basis_ball.comap π).mem_iff.1 (inter_mem hs ht)
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h (Metric.closedBall_mem_nhds L hε))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hη)] with r ⟨hr0, hr⟩
  have hball : π ⁻¹' ball x r ⊆ π ⁻¹' ball x δ :=
    preimage_mono (ball_subset_ball (hr.trans_le (min_le_left _ _)).le)
  have hfin : μ (π ⁻¹' ball x r) ≠ ∞ :=
    ((measure_mono (hball.trans (hδst.trans inter_subset_right))).trans_lt htfin).ne
  rcases eq_or_ne (μ (π ⁻¹' ball x r)) 0 with h0 | h0
  · -- All smaller closed balls are null too, so their averages vanish.
    have hr2 : r / 2 ∈ Ioo 0 η :=
      ⟨half_pos hr0, (half_lt_self hr0).trans (hr.trans_le (min_le_right _ _))⟩
    have h0' : μ (π ⁻¹' closedBall x (r / 2)) = 0 :=
      measure_mono_null (preimage_mono (closedBall_subset_ball (half_lt_self hr0))) h0
    have := hηε hr2
    simp only [mem_preimage, Measure.restrict_eq_zero.2 h0', average_zero_measure] at this
    simpa only [Measure.restrict_eq_zero.2 h0, average_zero_measure] using this
  · obtain ⟨u, hu, hur, hulim⟩ := exists_seq_strictMono_tendsto' hr0
    have hmono : Monotone fun n ↦ π ⁻¹' closedBall x (u n) :=
      fun _ _ hmn ↦ preimage_mono (closedBall_subset_closedBall (hu.monotone hmn))
    have hunion : ⋃ n, π ⁻¹' closedBall x (u n) = π ⁻¹' ball x r := by
      refine subset_antisymm (iUnion_subset fun n ↦
        preimage_mono (closedBall_subset_ball (hur n).2))
        fun y hy ↦ ?_
      obtain ⟨n, hn⟩ := (hulim.eventually (lt_mem_nhds (mem_ball.1 hy))).exists
      exact mem_iUnion.2 ⟨n, mem_closedBall.2 hn.le⟩
    have hint : Tendsto (fun n ↦ ∫ y in π ⁻¹' closedBall x (u n), f y ∂μ) atTop
        (𝓝 (∫ y in π ⁻¹' ball x r, f y ∂μ)) :=
      hunion ▸ tendsto_setIntegral_of_monotone (fun _ ↦ hπ isClosed_closedBall.measurableSet) hmono
        (hunion ▸ hfs.mono_set (hball.trans (hδst.trans inter_subset_left)))
    have hmeas : Tendsto (fun n ↦ μ.real (π ⁻¹' closedBall x (u n))) atTop
        (𝓝 (μ.real (π ⁻¹' ball x r))) :=
      (ENNReal.tendsto_toReal hfin).comp (hunion ▸ tendsto_measure_iUnion_atTop hmono)
    have havg : Tendsto (fun n ↦ ⨍ y in π ⁻¹' closedBall x (u n), f y ∂μ) atTop
        (𝓝 (⨍ y in π ⁻¹' ball x r, f y ∂μ)) := by
      simp only [setAverage_eq]
      exact (hmeas.inv₀ (ENNReal.toReal_ne_zero.2 ⟨h0, hfin⟩)).smul hint
    exact isClosed_closedBall.mem_of_tendsto havg (Eventually.of_forall fun n ↦ hηε
      ⟨(hur n).1, (hur n).2.trans (hr.trans_le (min_le_right _ _))⟩)

end TauCeti

namespace ProbabilityTheory.Kernel

universe u

variable {X Y : Type*} {F : Type u} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ : Measure (X × Y)} [IsLocallyFiniteMeasure ρ.fst] {κ : Kernel X Y} [IsFiniteKernel κ]

omit [CompactSpace Y] [IsLocallyFiniteMeasure ρ.fst]
  [SecondCountableTopology Y] [SecondCountableTopology X] [BorelSpace X] [OpensMeasurableSpace Y]
  [TopologicalSpace Y] [MetricSpace X] in
/-- The average of `f` over the cylinder `B × Y` is the average over `B`, for the first marginal, of
the fibre integrals of `f`. -/
private theorem setAverage_preimage_fst [SFinite ρ.fst] (hκ : ρ.fst ⊗ₘ κ = ρ) {B : Set X}
    (hB : MeasurableSet B) {f : X × Y → F} (hf : IntegrableOn f (Prod.fst ⁻¹' B) ρ) :
    ⨍ p in Prod.fst ⁻¹' B, f p ∂ρ = ⨍ z in B, ∫ y, f (z, y) ∂κ z ∂ρ.fst := by
  have h := Measure.setIntegral_compProd (μ := ρ.fst) (κ := κ) hB MeasurableSet.univ (f := f)
    (by rwa [hκ, prod_univ])
  rw [hκ, prod_univ] at h
  simp only [Measure.restrict_univ] at h
  rw [setAverage_eq, setAverage_eq, h, measureReal_def, measureReal_def, Measure.fst_apply hB]

omit [SecondCountableTopology X] [BorelSpace X] [CompactSpace Y] [TopologicalSpace Y]
  [SecondCountableTopology Y] [OpensMeasurableSpace Y] [MetricSpace X] in
/-- Integrals over the fibres of a function bounded by `c` are bounded by `κ.bound * c`. -/
private theorem norm_integral_le_bound_mul {h : Y → F} {c : ℝ} (hc : 0 ≤ c) (hh : ∀ y, ‖h y‖ ≤ c)
    (z : X) : ‖∫ y, h y ∂κ z‖ ≤ κ.bound.toReal * c := by
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hh)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound z univ)) hc

/-- Near each point `x`, a continuous function is integrable on the cylinder over a ball about `x`,
and its fibre integrals are integrable on the ball. -/
private theorem exists_pos_integrableOn_preimage_ball (f : C(X × Y, F)) (x : X) :
    ∃ η > 0, ρ.fst (ball x η) ≠ ∞ ∧ IntegrableOn f (Prod.fst ⁻¹' ball x η) ρ ∧
      IntegrableOn (fun z ↦ ∫ y, f (z, y) ∂κ z) (ball x η) ρ.fst := by
  obtain ⟨t, ht, htfin⟩ := ρ.fst.finiteAt_nhds x
  obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht
    (f.curry.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ one_pos)))
  have hfin : ρ.fst (ball x η) ≠ ∞ :=
    ((measure_mono (hηt.trans inter_subset_left)).trans_lt htfin).ne
  have hbdd (z : X) (hz : z ∈ ball x η) (y : Y) : ‖f (z, y)‖ ≤ 1 + ‖f.curry x‖ :=
    ((f.curry z).norm_coe_le_norm y).trans <|
      (norm_le_norm_add_norm_sub' _ (f.curry x)).trans <| by
        rw [add_comm, ← dist_eq_norm]
        exact add_le_add_left (hηt hz).2.le _
  exact ⟨η, hη, hfin,
    Measure.integrableOn_of_bounded (M := 1 + ‖f.curry x‖)
      (by rwa [← Measure.fst_apply measurableSet_ball]) f.continuous.aestronglyMeasurable
      ((ae_restrict_iff' (measurable_fst measurableSet_ball)).2
        (Eventually.of_forall fun p hp ↦ hbdd p.1 hp p.2)),
    Measure.integrableOn_of_bounded (M := κ.bound.toReal * (1 + ‖f.curry x‖)) hfin
      f.continuous.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz ↦
        norm_integral_le_bound_mul (by positivity) (hbdd z hz) z))⟩

/-- The averages over small balls about `x` of the fibre integrals of `f` tend to the fibre integral
over `x` as soon as this holds for functions of `y` alone that are arbitrarily close to
`f (x, ·)`. -/
private theorem tendsto_setAverage_of_forall_exists_dist_lt {f : C(X × Y, F)} {x : X}
    (h : ∀ δ > 0, ∃ g : C(Y, F), dist (f.curry x) g < δ ∧
      Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, g y ∂κ z ∂ρ.fst) (𝓝[>] 0)
        (𝓝 (∫ y, g y ∂κ x))) :
    Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, f (z, y) ∂κ z ∂ρ.fst) (𝓝[>] 0)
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
    refine norm_integral_le_bound_mul (dist_nonneg.trans hz) (fun y ↦ ?_) z
    exact (dist_eq_norm (f.curry z y) (g y)).symm.trans_le
      ((ContinuousMap.dist_apply_le_dist y).trans hz)
  obtain ⟨η₁, hη₁, hfin, -, hFi⟩ :=
    exists_pos_integrableOn_preimage_ball (ρ := ρ) (κ := κ) f x
  obtain ⟨η₂, hη₂, -, -, hgi : IntegrableOn (fun z ↦ ∫ y, g y ∂κ z) _ _⟩ :=
    exists_pos_integrableOn_preimage_ball (ρ := ρ) (κ := κ) (g.comp ContinuousMap.snd) x
  obtain ⟨η, hη, hηf⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (f.curry.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ))
    (inter_mem (ball_mem_nhds x hη₁) (ball_mem_nhds x hη₂)))
  filter_upwards [Ioo_mem_nhdsGT hη, Metric.tendsto_nhds.1 hgx (ε / 4) (by positivity)]
    with r hr hgr
  have hsub := (closedBall_subset_ball hr.2).trans hηf
  have hsub₁ := hsub.trans (inter_subset_right.trans inter_subset_left)
  have h₁ := TauCeti.norm_setAverage_sub_setAverage_le
    (ne_top_of_le_ne_top hfin (measure_mono hsub₁)) (hFi.mono_set hsub₁)
    (hgi.mono_set (hsub.trans (inter_subset_right.trans inter_subset_right)))
    (by positivity) fun z hz ↦ hdiff z (c := δ + δ)
      ((dist_triangle _ (f.curry x) _).trans (add_le_add (mem_ball.1 (hsub hz).1).le hg.le))
  have h₂ := hdiff x hg.le
  rw [← dist_eq_norm] at h₁ h₂
  rw [dist_comm] at h₂
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ < ε := by linarith

variable (ρ κ) in
/-- At almost every point, the averages over small balls of the fibre integrals of a continuous
function tend to its fibre integral. The null set depends neither on the function nor on the space
in which it takes its values. -/
private theorem ae_tendsto_setAverage_integral [HasBesicovitchCovering X] :
    ∀ᵐ x ∂ρ.fst, ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : C(X × Y, F)),
      Tendsto (fun r ↦ ⨍ z in closedBall x r, ∫ y, f (z, y) ∂κ z ∂ρ.fst) (𝓝[>] 0)
        (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  have := ContinuousMap.secondCountableTopology_of_compactSpace (X := Y) (Y := ℝ)
  have hloc (g : C(Y, ℝ)) : LocallyIntegrable (fun z ↦ ∫ y, g y ∂κ z) ρ.fst := fun x ↦
    have ⟨η, hη, _, _, h⟩ := exists_pos_integrableOn_preimage_ball (ρ := ρ) (κ := κ)
      (g.comp ContinuousMap.snd) x
    ⟨_, ball_mem_nhds x hη, h⟩
  -- By Lebesgue's differentiation theorem the claim holds for a countable dense set of real
  -- functions of `y` alone, hence for all real functions.
  filter_upwards [ae_all_iff.2 fun n ↦
    Besicovitch.ae_tendsto_average_closedBall ρ.fst (hloc (denseSeq C(Y, ℝ) n))] with x hx F _ _ _ f
  have hreal (φ : C(Y, ℝ)) := tendsto_setAverage_of_forall_exists_dist_lt (ρ := ρ) (κ := κ)
    (f := φ.comp ContinuousMap.snd) (x := x) fun δ hδ ↦
      have ⟨n, hn⟩ := (denseRange_denseSeq C(Y, ℝ)).exists_dist_lt
        ((φ.comp ContinuousMap.snd : C(X × Y, ℝ)).curry x) hδ
      ⟨_, hn, hx n⟩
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
        ∀ k, IntegrableOn (fun z ↦ ∫ y, ψ k y ∂κ z) (ball x η) ρ.fst := by
      choose t ht hti using fun k ↦ hloc (ψ k) x
      obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.1 (iInter_mem.2 ht)
      exact ⟨η, hη, fun k ↦ (hti k).mono_set (hηt.trans (iInter_subset t k))⟩
    filter_upwards [Ioo_mem_nhdsGT hη] with r hr
    rw [setAverage_eq, integral_finsetSum _ fun k _ ↦ ((hηi k).mono_set
      (closedBall_subset_ball hr.2)).smul_const _, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_const, setAverage_eq, smul_assoc]
    rfl

/-- **Conditional measures are limits of averages over closed balls.** If `κ` disintegrates `ρ` over
its first marginal, then for `ρ.fst`-almost every `x` and every continuous `f : X × Y → F`, the
averages of `f` over the cylinders `closedBall x r × Y` tend to `∫ f(x, y) dκ_x(y)` as `r → 0⁺`. The
exceptional null set does not depend on `f`. -/
theorem ae_tendsto_setAverage_preimage_closedBall [HasBesicovitchCovering X] {κ : Kernel X Y}
    (hκ : ρ.fst ⊗ₘ κ = ρ) :
    ∀ᵐ x ∂ρ.fst, ∀ f : C(X × Y, F),
      Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' closedBall x r, f p ∂ρ) (𝓝[>] 0)
        (𝓝 (∫ y, f (x, y) ∂κ x)) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [average_eq, integral_of_not_completeSpace hF]
  obtain ⟨κ', _, hκκ'⟩ := Measure.exists_isFiniteKernel_ae_eq κ.measurable.aemeasurable
    (Measure.ae_isProbabilityMeasure_of_fst_compProd_eq hκ)
  have hκ' : ρ.fst ⊗ₘ κ' = ρ := by
    by_cases hs : IsSFiniteKernel κ
    · rw [← Measure.compProd_congr hκκ', hκ]
    · have hρ : ρ = 0 := by rw [← hκ, Measure.compProd_of_not_isSFiniteKernel _ _ hs]
      simp [hρ]
  filter_upwards [ae_tendsto_setAverage_integral.{u} ρ κ', hκκ'] with x hx hxκ f
  rw [hxκ]
  obtain ⟨η, hη, -, hfi, -⟩ := exists_pos_integrableOn_preimage_ball (ρ := ρ) (κ := κ') f x
  refine (hx F f).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hη] with r hr
  exact (setAverage_preimage_fst hκ' isClosed_closedBall.measurableSet
    (hfi.mono_set (preimage_mono (closedBall_subset_ball hr.2)))).symm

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
  obtain ⟨η, hη, hfin, hfi, -⟩ := exists_pos_integrableOn_preimage_ball (ρ := ρ) (κ := 0) f x
  have hmem : Prod.fst ⁻¹' ball x η ∈ (𝓝 x).comap (Prod.fst : X × Y → X) :=
    preimage_mem_comap (ball_mem_nhds x hη)
  exact TauCeti.tendsto_setAverage_preimage_ball_of_closedBall measurable_fst
    ⟨_, hmem, by rwa [← Measure.fst_apply measurableSet_ball, lt_top_iff_ne_top]⟩
    ⟨_, hmem, hfi⟩ (hx f)

end ProbabilityTheory.Kernel
