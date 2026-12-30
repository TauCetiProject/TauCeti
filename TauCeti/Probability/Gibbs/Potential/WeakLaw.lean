/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Gibbs.Potential.Coding.Basic
import TauCeti.Data.Finset.Update
import TauCeti.Probability.Moments.Pi

/-!
# The conditional weak law on a coding set

Let `Φ` be an admissible nearest-neighbour potential (`TauCeti.Potential.IsNearestNeighbour`) for
a graph `G` on the sites, with an a priori measure `ρ` on the spin space, and let `μ` be a Gibbs
measure of its specification (`TauCeti.Potential.gibbsSpecificationWith`). On a finite independent
set `Λ` of `G` (a *coding set*), take for each site `i` a bounded measurable function `h i` of the
spin at `i` and of the spins at its neighbours, centred under the single-site laws:
`∫ h_i(y ω_{-i}) π_i(dy | ω) = 0` for every boundary condition `ω`. Then the sum
`∑_{i ∈ Λ} h i` is at most of order `√#Λ` in probability, uniformly over the Gibbs probability
measures:

`μ {t ≤ |∑_{i ∈ Λ} h i|} ≤ #Λ M² / t²`,

where `M` bounds the `h i` (`TauCeti.Potential.measure_le_abs_sum_le_of_isGibbs`). So along coding
sets whose size tends to infinity, the averages `#Λ⁻¹ ∑_{i ∈ Λ} h i` tend to `0` in probability
under every Gibbs measure (`TauCeti.Potential.tendstoInMeasure_codingAverage`). No uniqueness of
the Gibbs measure and no ergodicity is needed. This weak law is what makes the coding contrasts of
Besag's coding estimator converge: when they are bounded, the centred log-likelihood ratios of the
coding sites are such functions `h i`.

The reason is conditional independence. By the coding lemma
(`TauCeti.Potential.gibbsDistributionWith_eq_map_pi_of_isIndepSet`), given the configuration `ω` off
`Λ` the spins in `Λ` are independent with their single-site laws. The neighbours of a site of `Λ`
lie off `Λ`, so given `ω` each `h i` is a function of the spin at `i` alone, and the summands are
independent, centred and bounded by `M`. Chebyshev's inequality bounds the conditional probability
`γ_Λ({t ≤ |∑_{i ∈ Λ} h i|} | ω)` by `#Λ M² / t²` for every `ω`
(`TauCeti.Potential.gibbsDistributionWith_le_abs_sum_le`), and the DLR equations integrate this
uniform bound against `μ`.

## Main statements

* `TauCeti.Potential.gibbsDistributionWith_le_abs_sum_le`: Chebyshev's inequality for the sum over
  a coding set under the Gibbs distribution with any boundary condition.
* `TauCeti.Potential.measure_le_abs_sum_le_of_isGibbs`: the same bound under a Gibbs measure.
* `TauCeti.Potential.tendstoInMeasure_codingAverage`: the conditional weak law, for coding sets
  `Λ_n` with `#Λ_n → ∞`.
* `TauCeti.Potential.tendstoInMeasure_codingAverage_inter`: its form for the sites of one coding
  set `C` in growing windows `D_n`, the averages over `C ∩ D_n`.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), §5.4.3, pp. 194–195,
  and Appendix C.
* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1, p. 211.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped ENNReal Finset

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] [Countable I] {Φ : Potential I E}
  (ρ : Measure E) [SigmaFinite ρ] [NeZero ρ] {G : SimpleGraph I} {Λ : Finset I}
  {h : I → (I → E) → ℝ} {M t : ℝ}

/-- **Chebyshev's inequality on a coding set.** Let `Φ` be an admissible nearest-neighbour
potential and `Λ` a finite independent set of the graph. For functions `h i`, `i ∈ Λ`, of the spin
at `i` and its neighbours, bounded by `M` and centred under the single-site laws with boundary
condition `ω`, the Gibbs distribution `γ_Λ(· | ω)` gives `|∑_{i ∈ Λ} h i| ≥ t > 0` probability at
most `#Λ M² / t²`. -/
theorem gibbsDistributionWith_le_abs_sum_le (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I))
    (hmeas : ∀ i ∈ Λ, Measurable (h i))
    (hloc : ∀ i ∈ Λ, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ i ∈ Λ, ∀ x, |h i x| ≤ M) {ω : I → E}
    (hmean : ∀ i ∈ Λ, ∫ y, h i (update ω i y) ∂Φ.singleSiteLaw ρ i ω = 0) (ht : 0 < t) :
    Φ.gibbsDistributionWith ρ Λ ω {x | t ≤ |∑ i ∈ Λ, h i x|} ≤
      ENNReal.ofReal (#Λ * M ^ 2 / t ^ 2) := by
  have (i : Λ) : IsProbabilityMeasure (Φ.singleSiteLaw ρ i ω) :=
    Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero _ _)
      (hΦ.partitionFunctionWith_ne_top _ _)
  -- given `ω`, the function `h i` is `g i` of the spin at `i`
  let g (i : Λ) (y : E) : ℝ := h i (update ω i y)
  have hg (i : Λ) : Measurable (g i) := (hmeas i i.property).comp (measurable_update ω)
  have hgM (i : Λ) (y : E) : g i y ∈ Icc (-M) M := abs_le.1 (hbdd i i.property _)
  -- on `ζ ω_{Λᶜ}` the function `h i` sees only the spin `ζ i`: the neighbours of `i` lie off `Λ`
  have hsum (ζ : Λ → E) : ∑ i ∈ Λ, h i (updateFinset ω Λ ζ) = ∑ i : Λ, g i (ζ i) := by
    rw [← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun i _ ↦ hloc i i.property fun j hj ↦ ?_
    rcases mem_insert_iff.1 hj with rfl | hj
    · rw [updateFinset_apply_of_mem i.property, update_self]
    · rw [SimpleGraph.mem_neighborSet] at hj
      rw [updateFinset_apply_of_notMem fun hjΛ ↦ hΛ i.property hjΛ hj.ne hj, update_of_ne hj.ne']
  have hA : MeasurableSet {x : I → E | t ≤ |∑ i ∈ Λ, h i x|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum Λ hmeas))
  rw [gibbsDistributionWith_eq_map_pi_of_isIndepSet ρ hΦ hnn hΛ,
    Measure.map_apply measurable_updateFinset hA, preimage_ofPred_eq]
  simp_rw [hsum]
  -- the summands are independent, centred, and of variance at most `M²`
  have h := meas_ge_le_sum_variance_div_sq_pi (μ := fun i : Λ ↦ Φ.singleSiteLaw ρ i ω)
    (fun i ↦ memLp_of_bounded (ae_of_all _ (hgM i)) (hg i).aestronglyMeasurable 2) ht
  simp only [g, hmean _ (Subtype.prop _), Finset.sum_const_zero, sub_zero] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  calc ∑ i : Λ, Var[g i; Φ.singleSiteLaw ρ i ω] ≤ ∑ _i : Λ, M ^ 2 := by
        gcongr with i
        have := variance_le_sq_of_bounded (μ := Φ.singleSiteLaw ρ i ω) (ae_of_all _ (hgM i))
          (hg i).aemeasurable
        rwa [sub_neg_eq_add, add_self_div_two] at this
    _ = #Λ * M ^ 2 := by simp

variable (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- **Chebyshev's inequality on a coding set, under a Gibbs measure.** Let `Φ` be an admissible
nearest-neighbour potential and `Λ` a finite independent set of the graph. For functions `h i`,
`i ∈ Λ`, of the spin at `i` and its neighbours, bounded by `M` and centred under the single-site
laws with every boundary condition, every Gibbs measure `μ` of `Φ` satisfies
`μ {t ≤ |∑_{i ∈ Λ} h i|} ≤ #Λ M² / t² · μ(univ)` for `t > 0`. -/
theorem measure_le_abs_sum_le_of_isGibbs (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I))
    (hmeas : ∀ i ∈ Λ, Measurable (h i))
    (hloc : ∀ i ∈ Λ, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ i ∈ Λ, ∀ x, |h i x| ≤ M)
    (hmean : ∀ i ∈ Λ, ∀ ω, ∫ y, h i (update ω i y) ∂Φ.singleSiteLaw ρ i ω = 0)
    {μ : Measure (⊤ : Subshift Γ I E)} (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (ht : 0 < t) :
    μ {ω | t ≤ |∑ i ∈ Λ, h i ω.val|} ≤ ENNReal.ofReal (#Λ * M ^ 2 / t ^ 2) * μ univ := by
  have hA : MeasurableSet {x : I → E | t ≤ |∑ i ∈ Λ, h i x|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum Λ hmeas))
  rw [← preimage_ofPred_eq (p := fun x : I → E ↦ t ≤ |∑ i ∈ Λ, h i x|) (f := Subtype.val),
    ← hμ.lintegral_kernel Λ (measurable_subtypeVal hA), ← lintegral_const]
  refine lintegral_mono fun ω ↦ ?_
  rw [gibbsSpecificationWith_kernel, gibbsKernelWith_apply_preimage]
  exact gibbsDistributionWith_le_abs_sum_le ρ hΦ hnn hΛ hmeas hloc hbdd
    (fun i hi ↦ hmean i hi ω.val) ht

/-- **The conditional weak law on coding sets.** Let `Φ` be an admissible nearest-neighbour
potential and `μ` a finite Gibbs measure of `Φ`. Let `h i` be bounded measurable functions of the
spin at `i` and its neighbours, centred under the single-site laws with every boundary condition.
Along finite independent sets `Λ_n` of the graph with `#Λ_n → ∞`, the averages
`#Λ_n⁻¹ ∑_{i ∈ Λ_n} h i` tend to `0` in `μ`-measure. -/
theorem tendstoInMeasure_codingAverage (hΦ : Φ.IsAdmissible ρ) (hnn : Φ.IsNearestNeighbour G)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset I} (hΛ : ∀ n, G.IsIndepSet (Λ n : Set I))
    (hcard : Tendsto (fun n ↦ #(Λ n)) l atTop) (hmeas : ∀ i, Measurable (h i))
    (hloc : ∀ i, DependsOn (h i) (insert i (G.neighborSet i))) (hbdd : ∀ i x, |h i x| ≤ M)
    (hmean : ∀ i ω, ∫ y, h i (update ω i y) ∂Φ.singleSiteLaw ρ i ω = 0)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) :
    TendstoInMeasure μ (fun n ω ↦ (#(Λ n) : ℝ)⁻¹ * ∑ i ∈ Λ n, h i ω.val) l 0 := by
  refine (tendstoInMeasure_iff_dist (μ := μ)).2 fun ε hε ↦ ?_
  have hN : Tendsto (fun n ↦ (#(Λ n) : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hcard
  -- the bound `#Λ M² / (ε #Λ)² = M² / (ε² #Λ)` of Chebyshev's inequality tends to `0`
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (M ^ 2 / ε ^ 2 * (#(Λ n) : ℝ)⁻¹) * μ univ) l
      (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero.comp hN).const_mul (M ^ 2 / ε ^ 2))
    simpa using ENNReal.Tendsto.mul_const this (Or.inr (measure_ne_top μ univ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  have hset : {ω : (⊤ : Subshift Γ I E) |
      ε ≤ dist ((#(Λ n) : ℝ)⁻¹ * ∑ i ∈ Λ n, h i ω.val) ((0 : (⊤ : Subshift Γ I E) → ℝ) ω)} =
      {ω | ε * #(Λ n) ≤ |∑ i ∈ Λ n, h i ω.val|} := by
    ext ω
    simp only [mem_ofPred_eq, Pi.zero_apply, Real.dist_0_eq_abs, abs_mul, abs_inv,
      Nat.abs_cast, le_inv_mul_iff₀ hn, mul_comm]
  rw [hset]
  refine (measure_le_abs_sum_le_of_isGibbs ρ Γ hΦ hnn (hΛ n) (fun i _ ↦ hmeas i)
    (fun i _ ↦ hloc i) (fun i _ ↦ hbdd i) (fun i _ ↦ hmean i) hμ (by positivity)).trans_eq ?_
  congr 2
  field_simp

/-- **The conditional weak law for a coding set in growing windows.** Let `Φ` be an admissible
nearest-neighbour potential, `μ` a finite Gibbs measure of `Φ`, and `C` an independent set of the
graph. Let `h i` be bounded measurable functions of the spin at `i` and its neighbours, centred
under the single-site laws with every boundary condition. For windows `D_n` with
`#(C ∩ D_n) → ∞`, the averages of the `h i` over the coding sites `C ∩ D_n` tend to `0` in
`μ`-measure. -/
theorem tendstoInMeasure_codingAverage_inter (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) {C : Set I} [DecidablePred (· ∈ C)] (hC : G.IsIndepSet C)
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (hcard : Tendsto (fun n ↦ #{i ∈ D n | i ∈ C}) l atTop) (hmeas : ∀ i, Measurable (h i))
    (hloc : ∀ i, DependsOn (h i) (insert i (G.neighborSet i))) (hbdd : ∀ i x, |h i x| ≤ M)
    (hmean : ∀ i ω, ∫ y, h i (update ω i y) ∂Φ.singleSiteLaw ρ i ω = 0)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) :
    TendstoInMeasure μ
      (fun n ω ↦ (#{i ∈ D n | i ∈ C} : ℝ)⁻¹ * ∑ i ∈ D n with i ∈ C, h i ω.val) l 0 :=
  tendstoInMeasure_codingAverage ρ Γ hΦ hnn
    (fun _ ↦ hC.mono fun _ hi ↦ (Finset.mem_filter.1 hi).2) hcard hmeas hloc hbdd hmean hμ

end TauCeti.Potential
