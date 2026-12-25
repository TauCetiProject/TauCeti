/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import TauCeti.Probability.IndependentSeries.LevyEquivalence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Analysis.PositiveDefinite.LocalConvergence
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Cauchy
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Concentration
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Dual

/-!
# Lévy's equivalence theorem for convergence in distribution

For independent summands in a separable real Banach space, convergence in law of the partial
sums implies almost sure convergence. In an arbitrary real Banach space the same holds for
independent, almost everywhere strongly measurable summands, and the almost sure limit then has
the limiting law. The limiting law may be realized on a different probability space. No moment or
symmetry condition is needed.

For independent summands in a finite-dimensional real inner product space it suffices that the
characteristic functions of the partial sums converge to nonzero values on a neighbourhood of
zero. There the
characteristic function of a late block is a quotient of two quantities with the same nonzero
limit. Positive definiteness propagates the limit `1` to every frequency. The concentration
estimate `TauCeti.tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun` then gives
the Cauchy condition in probability used in
`ProbabilityTheory.iIndepFun.ae_exists_tendsto_partialSum_of_tendsto_measure`. This settles
real-valued series.

In a real Banach space, let the summands be independent and almost everywhere strongly
measurable, with partial sums converging in law. All summands take values almost surely in one
closed separable subspace, and so does the limit in law, so the argument runs in a separable
Banach space. There the partial-sum laws form a
convergent sequence of probability measures on a Polish space and are therefore uniformly tight,
and so are the laws of their differences. Each continuous linear functional turns the series into
a real series converging in law, which converges almost surely by the real-valued case.
Tightness upgrades these scalar Cauchy conditions in probability to the norm, and Lévy's
equivalence theorem for convergence in probability concludes. The almost sure limit is strongly
measurable, and it has the limiting law by uniqueness of limits in distribution.

## Main results

* `ProbabilityTheory.iIndepFun.ae_exists_tendsto_partialSum_of_tendsto_charFun`: for independent
  summands in a finite-dimensional real inner product space, local convergence of the
  characteristic functions to nonzero values implies almost sure convergence.
* `ProbabilityTheory.iIndepFun.ae_exists_tendsto_partialSum_of_tendstoInDistribution`: for
  independent summands in a separable real Banach space, convergence in law implies almost sure
  convergence.
* `ProbabilityTheory.iIndepFun.exists_identDistrib_ae_tendsto_partialSum_of_tendstoInDistribution`:
  for independent, almost everywhere strongly measurable summands in a real Banach space,
  convergence in law of the partial sums to the law of `Y` gives a strongly measurable almost sure
  limit with the law of `Y`.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued random
  variables*, Osaka J. Math. 5 (1968), 35–48, Theorem 3.1, pp. 37–39, doi:10.18910/11410.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*, Springer,
  2017, Theorem 6.4.1.
-/

public section

open Filter MeasureTheory Topology Finset
open scoped ENNReal
open TauCeti.Probability (partialSum partialSum_apply partialSum_comp partialSum_succ
  partialSum_sub_partialSum)

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → E}

/-- At a frequency where the partial sums have a nonzero limiting characteristic function,
the characteristic functions of blocks with both endpoints tending to infinity tend to one. -/
private theorem tendsto_charFun_map_partialSum_sub_of_ne_zero [SecondCountableTopology E]
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) {t : E} {z : ℂ} (hz : z ≠ 0)
    (h : Tendsto (fun n ↦ charFun (μ.map (partialSum X n)) t) atTop (𝓝 z)) :
    Tendsto (fun p : ℕ × ℕ ↦ charFun (μ.map (fun ω ↦
      partialSum X (max p.1 p.2) ω - partialSum X (min p.1 p.2) ω)) t) atTop (𝓝 1) := by
  have hmin : Tendsto (fun p : ℕ × ℕ ↦ min p.1 p.2) atTop atTop :=
    tendsto_atTop.2 fun n ↦ eventually_atTop_prod_self.2 ⟨n, fun _ _ ↦ le_min⟩
  have hmax : Tendsto (fun p : ℕ × ℕ ↦ max p.1 p.2) atTop atTop :=
    tendsto_atTop_mono (fun p ↦ min_le_max) hmin
  have hquot := (h.comp hmax).div (h.comp hmin) hz
  rw [div_self hz] at hquot
  refine hquot.congr' ?_
  filter_upwards [(h.comp hmin).eventually_ne hz] with p hp
  have hprod (s : Finset ℕ) := (hind.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ hX i)
  simp only [Pi.div_apply, Function.comp_apply] at hp ⊢
  rw [div_eq_iff hp, mul_comm, ← Pi.mul_apply]
  have hS (n : ℕ) : partialSum X n = fun ω ↦ ∑ i ∈ range n, X i ω :=
    funext (partialSum_apply X n)
  -- The product up to the later endpoint splits into the head and the intervening block.
  simp only [partialSum_sub_partialSum X min_le_max]
  simp only [hS, hprod, prod_range_mul_prod_Ico _ min_le_max]

variable [FiniteDimensional ℝ E]

/-- **Local characteristic-function criterion for independent series.** If the characteristic
functions of the partial sums converge pointwise to nonzero values near the origin, then the
series converges almost surely. No continuity of the pointwise limit is assumed. -/
theorem ae_exists_tendsto_partialSum_of_tendsto_charFun
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (h : ∀ᶠ t in 𝓝 (0 : E), ∃ z : ℂ, z ≠ 0 ∧
      Tendsto (fun n ↦ charFun (μ.map (partialSum X n)) t) atTop (𝓝 z)) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  have := hind.isProbabilityMeasure
  let D (p : ℕ × ℕ) (ω : Ω) :=
    partialSum X (max p.1 p.2) ω - partialSum X (min p.1 p.2) ω
  have hD (p : ℕ × ℕ) : AEMeasurable (D p) μ := by
    simp only [D, partialSum_sub_partialSum X min_le_max]
    exact Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i
  have hlim (t : E) : Tendsto (fun p ↦ charFun (μ.map (D p)) t) atTop (𝓝 1) := by
    refine TauCeti.tendsto_of_eventually_tendsto_of_isPositiveDefiniteSub
      (F := fun p ↦ charFun (μ.map (D p)))
      (.of_forall fun _ ↦ TauCeti.isPositiveDefiniteSub_charFun) ?_ t
    filter_upwards [h] with s hs
    obtain ⟨z, hz, hs⟩ := hs
    exact tendsto_charFun_map_partialSum_sub_of_ne_zero hind hX hz hs
  refine hind.ae_exists_tendsto_partialSum_of_tendsto_measure hX fun ε hε ↦ ?_
  -- Apply the uniform concentration estimate to one law at each pair of indices.
  have htail : Tendsto (fun p ↦ μ.map (D p) {x | ε / 2 < ‖x‖}) atTop (𝓝 0) := by
    simpa only [iSup_unique] using
      TauCeti.tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun
      (ν := fun p (_ : Unit) ↦ μ.map (D p))
      (fun t ↦ by
        simpa only [ciSup_unique, sub_self, norm_zero] using ((hlim t).const_sub 1).norm)
      (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ ↦ bot_le) fun p ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hD p)
    (measurableSet_lt measurable_const continuous_norm.measurable)]
  refine measure_mono fun ω hω ↦ (half_lt_self hε).trans_le ?_
  have heq : ‖D p ω‖ = dist (partialSum X p.1 ω) (partialSum X p.2 ω) := by
    rcases le_total p.1 p.2 with hp | hp <;>
      simp [D, hp, ← dist_eq_norm, dist_comm]
  rw [heq]
  exact hω

/-- The finite-dimensional case of Lévy's equivalence theorem for convergence in distribution:
the characteristic function of the limit law is continuous and equal to `1` at the origin, so the
local characteristic-function criterion applies. The general theorem
`ProbabilityTheory.iIndepFun.ae_exists_tendsto_partialSum_of_tendstoInDistribution` uses its
real-valued case. -/
private theorem ae_exists_tendsto_partialSum_of_tendstoInDistribution_of_finiteDimensional
    [IsProbabilityMeasure μ] (hind : iIndepFun X μ) {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → E}
    (h : TendstoInDistribution (partialSum X) atTop Z (fun _ ↦ μ) μ') :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  refine hind.ae_exists_tendsto_partialSum_of_tendsto_charFun
    (fun i ↦ (h.forall_aemeasurable i).of_partialSum_succ (h.forall_aemeasurable (i + 1))) ?_
  have hc : Continuous (charFun (μ'.map Z)) := by fun_prop
  have hne : ∀ᶠ t in 𝓝 (0 : E), charFun (μ'.map Z) t ≠ 0 :=
    hc.continuousAt.eventually_ne (by simp)
  exact hne.mono fun t ht ↦ ⟨_, ht, h.tendsto_charFun t⟩

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → E}

omit [NormedSpace ℝ E] in
/-- Uniformly tight partial-sum laws give uniformly tight laws of the differences of two partial
sums: the joint laws of two partial sums are tight since their marginals are, and subtraction is
continuous. -/
private theorem isTightMeasureSet_range_map_partialSum_sub [SecondCountableTopology E]
    (hS : ∀ n, AEMeasurable (partialSum X n) μ)
    (ht : IsTightMeasureSet (Set.range fun n ↦ μ.map (partialSum X n))) :
    IsTightMeasureSet (Set.range fun p : ℕ × ℕ ↦
      μ.map (fun ω ↦ partialSum X p.1 ω - partialSum X p.2 ω)) := by
  have hP : IsTightMeasureSet (Set.range fun p : ℕ × ℕ ↦
      μ.map fun ω ↦ (partialSum X p.1 ω, partialSum X p.2 ω)) := by
    refine .prodMk (ht.subset ?_) (ht.subset ?_) <;> rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    · exact ⟨p.1, (Measure.fst_map_prodMk₀ (hS _) (hS _)).symm⟩
    · exact ⟨p.2, (Measure.snd_map_prodMk₀ (hS _) (hS _)).symm⟩
  have hD := hP.map continuous_sub
  rw [← Set.range_comp] at hD
  convert hD using 2
  funext p
  exact (continuous_sub.aemeasurable.map_map_of_aemeasurable ((hS _).prodMk (hS _))).symm

/-- If the partial sums converge in law, the differences of two partial sums tested against a
continuous linear functional tend to zero in probability: the tested real series converges almost
surely by the finite-dimensional theorem. -/
private theorem tendstoInMeasure_dual_partialSum_sub [IsProbabilityMeasure μ]
    (hind : iIndepFun X μ) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Y : Ω' → E}
    (h : TendstoInDistribution (partialSum X) atTop Y (fun _ ↦ μ) μ') (φ : StrongDual ℝ E) :
    TendstoInMeasure μ (fun (p : ℕ × ℕ) ω ↦ φ (partialSum X p.1 ω - partialSum X p.2 ω)) atTop
      fun _ ↦ 0 := by
  have hφ : TendstoInDistribution (partialSum fun i ↦ φ ∘ X i) atTop (φ ∘ Y) (fun _ ↦ μ) μ' := by
    rw [partialSum_comp]
    exact h.continuous_comp φ.continuous
  have hae := ae_exists_tendsto_partialSum_of_tendstoInDistribution_of_finiteDimensional
    (hind.comp (fun _ ↦ φ) fun _ ↦ φ.measurable) hφ
  have hlim := tendstoInMeasure_of_tendsto_ae
    (g := fun ω ↦ limUnder atTop fun n ↦ partialSum (fun i ↦ φ ∘ X i) n ω)
    (fun n ↦ (hφ.forall_aemeasurable n).aestronglyMeasurable)
    (hae.mono fun _ hω ↦ tendsto_nhds_limUnder hω)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simpa [partialSum_comp, ← prod_atTop_atTop_eq, Real.dist_eq] using
    hlim.tendsto_measure_dist_ge_prod hε

/-- **Lévy's equivalence theorem, convergence in distribution.** If the partial sums of
independent random variables in a separable real Banach space converge in law to `Y`, then they
converge almost surely. The random variable `Y` can live on a different probability space.

The partial-sum laws converge in a Polish space and are therefore uniformly tight, and so are the
laws of the differences of two partial sums. Tightness lets continuous linear functionals detect
the Cauchy condition in probability, which gives almost sure convergence. -/
theorem ae_exists_tendsto_partialSum_of_tendstoInDistribution
    [CompleteSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ]
    (hind : iIndepFun X μ) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Y : Ω' → E}
    (h : TendstoInDistribution (partialSum X) atTop Y (fun _ ↦ μ) μ') :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  have hS := h.forall_aemeasurable
  have ht : IsTightMeasureSet (Set.range fun n ↦ μ.map (partialSum X n)) := by
    simpa only [Measure.coe_toProbabilityMeasure] using
      TauCeti.isTightMeasureSet_range_of_tendsto h.tendsto
  have hD := isTightMeasureSet_range_map_partialSum_sub hS ht
  have hconv : TendstoInMeasure μ (fun (p : ℕ × ℕ) ω ↦ partialSum X p.1 ω - partialSum X p.2 ω)
      atTop 0 := by
    have hD0 : IsTightMeasureSet (Set.range fun p : ℕ × ℕ ↦
        μ.map fun ω ↦ partialSum X p.1 ω - partialSum X p.2 ω - (0 : Ω → E) ω) := by
      simpa only [Pi.zero_apply, sub_zero] using hD
    refine (hD0.tendstoInMeasure_iff_dual ℝ
      fun p ↦ ((hS p.1).sub (hS p.2)).sub aemeasurable_const).2 fun φ ↦ ?_
    simpa only [Pi.zero_apply, map_zero] using tendstoInMeasure_dual_partialSum_sub hind h φ
  refine hind.ae_exists_tendsto_partialSum_of_tendsto_measure
    (fun i ↦ (hS i).of_partialSum_succ (hS (i + 1))) fun ε hε ↦ ?_
  simpa [dist_eq_norm] using tendstoInMeasure_iff_norm.1 hconv ε hε

/-- The almost sure convergence in a general Banach space, by reduction to the closed separable
subspace `F` that almost surely contains every summand, and hence the limit in law. -/
private theorem ae_exists_tendsto_partialSum_of_tendstoInDistribution_of_aestronglyMeasurable
    [CompleteSpace E] [IsProbabilityMeasure μ] (hind : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Y : Ω' → E}
    (h : TendstoInDistribution (partialSum X) atTop Y (fun _ ↦ μ) μ') :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  -- A closed separable subspace `F` carrying the summands.
  obtain ⟨F, hFc, hFs, hXF⟩ :=
    exists_isClosed_isSeparable_submodule_ae_mem (R := ℝ) hX
  have : CompleteSpace F := hFc.completeSpace_coe
  have : SecondCountableTopology F :=
    @UniformSpace.secondCountable_of_separable F _ _ hFs.separableSpace
  -- A measurable map onto `F` that fixes `F` pointwise.
  obtain ⟨r, hr, hr_id⟩ : ∃ r : E → F, Measurable r ∧ ∀ x : F, r x = x :=
    hFc.measurableSet.exists_measurable_proj ⟨0, F.zero_mem⟩
  have hrF {x : E} (hx : x ∈ F) : (r x : E) = x := congrArg Subtype.val (hr_id ⟨x, hx⟩)
  have hSF : ∀ᵐ ω ∂μ, ∀ n, ((partialSum (fun i ↦ r ∘ X i) n ω : F) : E) = partialSum X n ω := by
    filter_upwards [ae_all_iff.2 hXF] with ω hω n
    simp only [partialSum_apply, Submodule.coe_sum, Function.comp_apply, hrF (hω _)]
  have hYF : ∀ᵐ ω ∂μ', Y ω ∈ F := h.ae_mem_of_isClosed hFc <| .of_forall fun n ↦ by
    filter_upwards [hSF] with ω hω
    exact hω n ▸ Subtype.prop _
  -- The partial sums of the summands moved into `F` converge in law in `F`.
  have h' : TendstoInDistribution (partialSum fun i ↦ r ∘ X i) atTop (r ∘ Y) (fun _ ↦ μ) μ' := by
    rw [← hFc.isClosedEmbedding_subtypeVal.tendstoInDistribution_comp_iff]
    refine .congr (fun n ↦ ?_) ?_ h
    · filter_upwards [hSF] with ω hω using (hω n).symm
    · filter_upwards [hYF] with ω hω using (hrF hω).symm
  filter_upwards [ae_exists_tendsto_partialSum_of_tendstoInDistribution
    (hind.comp (fun _ ↦ r) fun _ ↦ hr) h', hSF] with ω ⟨l, hl⟩ hω
  exact ⟨l, ((continuous_subtypeVal.tendsto l).comp hl).congr hω⟩

/-- **The Itô–Nisio theorem for convergence in law.** Let `X 0, X 1, …` be independent, almost
everywhere strongly measurable random vectors in a real Banach space. If their partial sums
converge in law to a random vector `Y`, possibly defined on a different probability space, then
the partial sums converge almost surely to a strongly measurable random vector `S` on the original
space, and `S` has the law of `Y`. No moment or symmetry condition is needed, and `E` need not be
separable. -/
theorem exists_identDistrib_ae_tendsto_partialSum_of_tendstoInDistribution [CompleteSpace E]
    [IsProbabilityMeasure μ] (hind : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Y : Ω' → E}
    (h : TendstoInDistribution (partialSum X) atTop Y (fun _ ↦ μ) μ') :
    ∃ S : Ω → E, StronglyMeasurable S ∧ IdentDistrib S Y μ μ' ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 (S ω)) := by
  have hS (n : ℕ) : AEStronglyMeasurable (partialSum X n) μ :=
    TauCeti.Probability.aestronglyMeasurable_partialSum fun i _ ↦ hX i
  obtain ⟨S, hSm, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hS
    (ae_exists_tendsto_partialSum_of_tendstoInDistribution_of_aestronglyMeasurable hind hX h)
  refine ⟨S, hSm, ⟨hSm.aemeasurable, h.aemeasurable_limit, ?_⟩, hlim⟩
  exact tendstoInDistribution_unique _
    (tendstoInDistribution_of_ae_tendsto (fun n ↦ (hS n).aemeasurable) hSm.aemeasurable hlim) h

end ProbabilityTheory.iIndepFun
