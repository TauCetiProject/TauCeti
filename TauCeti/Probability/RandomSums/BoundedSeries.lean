/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.BoundedPartialSums
public import TauCeti.Probability.IndependentSeries.MomentConvergence
public import TauCeti.Probability.RandomSums.CopyOfC0
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.IndependentSeries.LevyEquivalence
import TauCeti.Probability.RandomSums.Symmetry

/-!
# Bounded symmetric series in spaces without a copy of `c₀`

Let `Z₀, Z₁, …` be independent sign-symmetric random vectors in a real or complex Banach space
`E`, with partial sums `S n = ∑ i < n, Z i`. In `c₀` the series `∑ rⱼ eⱼ` of the unit vectors with
independent signs has partial sums of norm one at every outcome but does not converge. This
file proves the theorem of Hoffmann-Jørgensen and Kwapień that this is the only obstruction:

* `ProbabilityTheory.iIndepFun.exists_ae_tendsto_partialSum_of_ae_bounded`: if `E` contains no
  copy of `c₀`, that is admits no bounded-below continuous linear map `C₀(ℕ, 𝕜) →L[𝕜] E`, and the
  partial sums are almost surely bounded, then they converge almost surely to a strongly
  measurable limit;
* `ProbabilityTheory.iIndepFun.exists_ae_tendsto_partialSum_of_isBoundedInProbabilityAlong`: the
  same conclusion when the partial sums are only bounded in probability;
* `ProbabilityTheory.iIndepFun.exists_memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded`: a
  uniform bound on a positive finite moment of the partial sums gives almost sure convergence and
  convergence in that moment;
* `TauCeti.Probability.forall_exists_ae_tendsto_partialSum_iff_forall_not_antilipschitzWith`: on
  any probability space carrying an independent Rademacher sequence, convergence of every almost
  surely bounded independent symmetric series characterizes the Banach spaces containing no copy
  of `c₀`.

All summands are first moved into one closed separable subspace. If the partial sums were not
Cauchy in probability, consecutive blocks of the series would form an independent symmetric
sequence `Yⱼ` with almost surely bounded partial sums whose norms exceed a fixed `ε` with
probability at least a fixed `η > 0`. For every fixed sign sequence `σ` the family `(σⱼ Yⱼ)ⱼ` has
the law of `(Yⱼ)ⱼ`, so after integrating over independent Rademacher signs and applying Fubini's
theorem, almost every realization `y = Y(ω)` is a deterministic sequence whose Rademacher series
has almost surely bounded partial sums. Kwapień's sign test
`TauCeti.Probability.tendsto_zero_of_ae_bounded_rademacher_partialSum` makes `yⱼ → 0`, so the
blocks tend to zero almost surely, which is a contradiction. Lévy's equivalence theorem turns
convergence in probability into almost sure convergence.

## References

* J. Hoffmann-Jørgensen, *Sums of independent Banach space valued random variables*, Studia Math.
  52 (1974), 159–186.
* S. Kwapień, *On Banach spaces containing c₀*, Studia Math. 52 (1974), 187–188.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.10, pp. 40–42.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace ZeroAtInftyContinuousMap
open scoped NNReal ENNReal Topology ZeroAtInfty
open TauCeti.Probability (partialSum partialSum_apply partialSum_sub_partialSum
  aestronglyMeasurable_partialSum)

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [RCLike 𝕜]

namespace TauCeti.Probability

section Separable

/-! ### The separable case -/

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **Terms of a bounded symmetric series tend to zero**, in a separable Banach space without a
copy of `c₀`. -/
private theorem ae_tendsto_zero_of_ae_bounded_of_separable
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    {Y : ℕ → Ω → E} (hi : iIndepFun Y μ) (hY : ∀ k, Measurable (Y k))
    (hs : ∀ k, IdentDistrib (fun ω ↦ -Y k ω) (Y k) μ μ)
    (hb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum Y n ω‖ ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Y k ω) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  -- Independent Rademacher signs on `ℕ → ℝ` randomize the summands without changing their joint
  -- law; Fubini's theorem then reduces the claim to Kwapień's sign test for almost every
  -- realization. First, the signs on the sequence space.
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ rademacherMeasure
  have hlaw (k : ℕ) : HasLaw (fun σ : ℕ → ℝ ↦ σ k) rademacherMeasure ν :=
    (measurePreserving_eval_infinitePi (fun _ ↦ rademacherMeasure) k).hasLaw
  have hind : iIndepFun (fun k (σ : ℕ → ℝ) ↦ σ k) ν :=
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  -- The event that the partial sums of a sequence are bounded.
  let B : Set (ℕ → E) := ⋃ M : ℕ, ⋂ n, {y | ‖∑ k ∈ range n, y k‖ ≤ M}
  have hB : MeasurableSet B :=
    .iUnion fun M ↦ .iInter fun n ↦ measurableSet_le (by fun_prop) measurable_const
  have hYB : ∀ᵐ ω ∂μ, (fun k ↦ Y k ω) ∈ B := by
    filter_upwards [hb] with ω ⟨M, hM⟩
    exact Set.mem_iUnion.2 ⟨⌈M⌉₊, Set.mem_iInter.2 fun n ↦
      (by simpa only [partialSum_apply] using hM n : _ ≤ M).trans (Nat.le_ceil M)⟩
  -- The randomized sequences `(σₖ Yₖ)ₖ`.
  let F (σ : ℕ → ℝ) (ω : Ω) (k : ℕ) : E := (σ k : 𝕜) • Y k ω
  have hF : Measurable fun q : Ω × (ℕ → ℝ) ↦ F q.2 q.1 :=
    Measurable.of_eval fun k ↦ Measurable.smul (f := fun q : Ω × (ℕ → ℝ) ↦ ((q.2 k : ℝ) : 𝕜))
      (g := fun q ↦ Y k q.1)
      (RCLike.continuous_ofReal.measurable.comp ((measurable_pi_apply k).comp measurable_snd))
      ((hY k).comp measurable_fst)
  -- For every sign sequence, the randomized sequence has the law of `(Yₖ)ₖ`.
  have hfix : ∀ᵐ σ ∂ν, ∀ᵐ ω ∂μ, F σ ω ∈ B := by
    filter_upwards [ae_all_iff.2 fun k ↦
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hlaw k).map_eq] with σ hσ
    have hid : IdentDistrib (F σ) (fun ω k ↦ Y k ω) μ μ := by
      refine IdentDistrib.pi (fun k ↦ ?_)
        (hi.comp (fun k y ↦ (σ k : 𝕜) • y) fun k ↦ measurable_const_smul _) hi
      rcases hσ k with h | h
      · simpa only [h, RCLike.ofReal_one, one_smul] using IdentDistrib.refl (hY k).aemeasurable
      · simpa only [h, RCLike.ofReal_neg, RCLike.ofReal_one, neg_smul, one_smul] using hs k
    rw [ae_iff]
    exact (hid.measure_mem_eq hB.compl).trans (ae_iff.1 hYB)
  -- By Fubini, almost every realization has almost surely bounded randomized partial sums.
  have hω : ∀ᵐ ω ∂μ, ∀ᵐ σ ∂ν, F σ ω ∈ B := (Measure.ae_ae_comm (hF hB)).2 hfix
  filter_upwards [hω] with ω hω
  refine tendsto_zero_of_ae_bounded_rademacher_partialSum hX hind hlaw ?_
  filter_upwards [hω] with σ hσ
  obtain ⟨M, hM⟩ := Set.mem_iUnion.1 hσ
  exact ⟨M, fun n ↦ by
    simpa only [partialSum_apply, F, Set.mem_ofPred_eq] using Set.mem_iInter.1 hM n⟩

/-- In a separable Banach space without a copy of `c₀`, every increment of a bounded symmetric
series beyond a suitable time `N` is small in probability. -/
private theorem exists_forall_measure_le_norm_partialSum_sub_le_of_separable
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    {Z : ℕ → Ω → E} (hi : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i))
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum Z n ω‖ ≤ M) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ N, ∀ m, N ≤ m → μ {ω | ε ≤ ‖partialSum Z m ω - partialSum Z N ω‖} ≤ η := by
  have := hi.isProbabilityMeasure
  by_contra! h
  choose m hm hlt using h
  -- Otherwise the consecutive blocks between the times `c j` are all large in probability, but
  -- they are independent and symmetric with bounded partial sums, so they tend to zero.
  let c (j : ℕ) : ℕ := m^[j] 0
  have hc (j : ℕ) : c (j + 1) = m (c j) := Function.iterate_succ_apply' m j 0
  have hmono : Monotone c := monotone_nat_of_le_succ fun j ↦ (hc j).symm ▸ hm (c j)
  let Y (j : ℕ) (ω : Ω) : E := partialSum Z (c (j + 1)) ω - partialSum Z (c j) ω
  have hYsum (j : ℕ) : Y j = fun ω ↦ ∑ i ∈ Ico (c j) (c (j + 1)), Z i ω :=
    funext fun ω ↦ partialSum_sub_partialSum Z (hmono j.le_succ) ω
  have hYm (j : ℕ) : Measurable (Y j) := by
    rw [hYsum j]
    exact Finset.measurable_sum _ fun i _ ↦ hZ i
  -- The blocks read disjoint sets of summands, so they are independent.
  have hYi : iIndepFun Y μ := by
    have hblock := hi.iIndep_blockSigma (fun _ i _ ↦ hZ i)
      (B := fun j ↦ Set.Ico (c j) (c (j + 1))) (Monotone.pairwise_disjoint_on_Ico_succ hmono)
    rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le hblock fun j ↦ Measurable.comap_le ?_
    rw [hYsum j]
    exact Finset.measurable_sum _ fun i hi' ↦
      measurable_blockSigma_of_mem (Finset.coe_Ico (c j) (c (j + 1)) ▸ hi')
  have hYs (j : ℕ) : IdentDistrib (fun ω ↦ -Y j ω) (Y j) μ μ := by
    rw [hYsum j]
    exact hi.identDistrib_neg_finsetSum hs _
  -- The partial sums of the blocks telescope.
  have hYb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum Y n ω‖ ≤ M := by
    filter_upwards [hb] with ω ⟨M, hM⟩
    refine ⟨M + M, fun n ↦ ?_⟩
    have htel : partialSum Y n ω = partialSum Z (c n) ω - partialSum Z (c 0) ω := by
      rw [partialSum_apply]
      exact Finset.sum_range_sub (fun j ↦ partialSum Z (c j) ω) n
    rw [htel]
    exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
  have hconv := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun j ↦ (hYm j).aestronglyMeasurable)
    (ae_tendsto_zero_of_ae_bounded_of_separable hX hYi hYm hYs hYb)) ε hε
  obtain ⟨j, hj⟩ := (hconv.eventually (gt_mem_nhds hη)).exists
  simp only [sub_zero, Y, hc] at hj
  exact lt_asymm (hlt (c j)) hj

/-- **Hoffmann-Jørgensen–Kwapień in a separable Banach space.** -/
private theorem ae_exists_tendsto_partialSum_of_separable
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    {Z : ℕ → Ω → E} (hi : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i))
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum Z n ω‖ ≤ M) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum Z n ω) atTop (𝓝 l) := by
  -- The partial sums are Cauchy in probability, so Lévy's equivalence theorem applies.
  refine hi.ae_exists_tendsto_partialSum_of_tendsto_measure (fun i ↦ (hZ i).aemeasurable)
    fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨N, hN⟩ := exists_forall_measure_le_norm_partialSum_sub_le_of_separable hX hi hZ hs hb
    (half_pos hε) (ENNReal.half_pos hη.ne')
  filter_upwards [eventually_ge_atTop (N, N)] with p hp
  calc μ {ω | ε ≤ dist (partialSum Z p.1 ω) (partialSum Z p.2 ω)}
      ≤ μ ({ω | ε / 2 ≤ ‖partialSum Z p.1 ω - partialSum Z N ω‖} ∪
          {ω | ε / 2 ≤ ‖partialSum Z p.2 ω - partialSum Z N ω‖}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
        by_contra! h
        linarith [h.1, h.2, dist_triangle_right (partialSum Z p.1 ω) (partialSum Z p.2 ω)
          (partialSum Z N ω), dist_eq_norm (partialSum Z p.1 ω) (partialSum Z N ω),
          dist_eq_norm (partialSum Z p.2 ω) (partialSum Z N ω)]
    _ ≤ η / 2 + η / 2 :=
        (measure_union_le _ _).trans (add_le_add (hN _ hp.1) (hN _ hp.2))
    _ = η := ENNReal.add_halves η

end Separable

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] {Z : ℕ → Ω → E}

/-- **Hoffmann-Jørgensen–Kwapień theorem.** In a real or complex Banach space containing no copy
of `c₀`, that is admitting no bounded-below continuous linear map from `C₀(ℕ, 𝕜)`, the partial
sums of independent sign-symmetric a.e. strongly measurable summands that are almost surely
bounded converge almost surely, to a strongly measurable limit. -/
theorem exists_ae_tendsto_partialSum_of_ae_bounded (hi : iIndepFun Z μ)
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum Z n ω‖ ≤ M) :
    ∃ S : Ω → E, StronglyMeasurable S ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum Z n ω) atTop (𝓝 (S ω)) := by
  refine exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n ↦ aestronglyMeasurable_partialSum fun i _ ↦ hZ i) ?_
  -- Move the summands into a closed separable subspace `V` along a measurable retraction.
  obtain ⟨V, hV, hsep, hmem⟩ := exists_isClosed_isSeparable_submodule_ae_mem
    (R := 𝕜) hZ
  have : SecondCountableTopology V := hsep.secondCountableTopology
  have : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨r, hr, hfix⟩ : ∃ r : E → V, Measurable r ∧ ∀ x : V, r x = x :=
    hV.measurableSet.exists_measurable_proj ⟨0, V.zero_mem⟩
  let Z' (i : ℕ) : Ω → V := r ∘ (hZ i).mk (Z i)
  have hZ'm (i : ℕ) : Measurable (Z' i) := hr.comp (hZ i).stronglyMeasurable_mk.measurable
  have hcoe (i : ℕ) : ∀ᵐ ω ∂μ, (Z' i ω : E) = Z i ω := by
    filter_upwards [(hZ i).ae_eq_mk, hmem i] with ω h1 h2
    simp only [Z', Function.comp_apply, ← h1]
    exact congrArg Subtype.val (hfix ⟨Z i ω, h2⟩)
  have hret (i : ℕ) : ∀ᵐ ω ∂μ, r (Z i ω) = Z' i ω := by
    filter_upwards [hcoe i] with ω hω
    rw [← hω, hfix]
  have hretneg (i : ℕ) : ∀ᵐ ω ∂μ, r (-Z i ω) = -Z' i ω := by
    filter_upwards [hcoe i] with ω hω
    rw [← hω, ← Submodule.coe_neg, hfix]
  have hsum : ∀ᵐ ω ∂μ, ∀ n, ((partialSum Z' n ω : V) : E) = partialSum Z n ω := by
    filter_upwards [ae_all_iff.2 hcoe] with ω hω n
    simp only [partialSum_apply, Submodule.coe_sum, hω]
  -- The hypotheses transfer to the `V`-valued summands.
  have hXV : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] V) (K : ℝ≥0), ¬AntilipschitzWith K T := fun T K hT ↦
    hX (V.subtypeL.comp T) K (.of_le_mul_dist fun x y ↦ hT.le_mul_dist x y)
  have hiV : iIndepFun Z' μ :=
    (iIndepFun.congr (fun i ↦ (hZ i).ae_eq_mk) hi).comp (fun _ ↦ r) fun _ ↦ hr
  have hsV (i : ℕ) : IdentDistrib (fun ω ↦ -Z' i ω) (Z' i) μ μ :=
    (IdentDistrib.of_ae_eq (hr.comp_aemeasurable (hZ i).aemeasurable.neg) (hretneg i)).symm.trans
      (((hs i).comp hr).trans
        (IdentDistrib.of_ae_eq (hr.comp_aemeasurable (hZ i).aemeasurable) (hret i)))
  have hbV : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum Z' n ω‖ ≤ M := by
    filter_upwards [hb, hsum] with ω ⟨M, hM⟩ hω
    exact ⟨M, fun n ↦ by rw [← Submodule.norm_coe, hω n]; exact hM n⟩
  filter_upwards [TauCeti.Probability.ae_exists_tendsto_partialSum_of_separable hXV hiV hZ'm hsV
    hbV, hsum] with ω ⟨l, hl⟩ hω
  exact ⟨l, by simpa only [Function.comp_def, hω] using (continuous_subtypeVal.tendsto l).comp hl⟩

/-- **Hoffmann-Jørgensen–Kwapień theorem, bounded in probability.** In a real or complex Banach
space containing no copy of `c₀`, the partial sums of independent sign-symmetric a.e. strongly
measurable summands that are bounded in probability converge almost surely, to a strongly
measurable limit. -/
theorem exists_ae_tendsto_partialSum_of_isBoundedInProbabilityAlong (hi : iIndepFun Z μ)
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hb : TauCeti.IsBoundedInProbabilityAlong (fun _ ↦ μ) (partialSum Z) atTop) :
    ∃ S : Ω → E, StronglyMeasurable S ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum Z n ω) atTop (𝓝 (S ω)) :=
  hi.exists_ae_tendsto_partialSum_of_ae_bounded hX hZ hs
    ((hi.isBoundedInProbabilityAlong_partialSum_iff hZ le_rfl).1 hb)

/-- **Moment bounds force convergence without `c₀`.** In a real or complex Banach space
containing no copy of `c₀`, independent sign-symmetric a.e. strongly measurable partial sums
with a uniform bound on a positive finite moment converge almost surely to a strongly measurable
limit in `Lᵖ`, and they also converge to it in `Lᵖ`. -/
theorem exists_memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded (hi : iIndepFun Z μ)
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ) {p : ℝ≥0∞} (hp : 0 < p) (hf : p ≠ ∞)
    (hbd : (⨆ n, eLpNorm (partialSum Z n) p μ) < ∞) :
    ∃ S : Ω → E, StronglyMeasurable S ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum Z n ω) atTop (𝓝 (S ω))) ∧ MemLp S p μ ∧
        Tendsto (fun n ↦ eLpNorm (fun ω ↦ partialSum Z n ω - S ω) p μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  -- The moment convergence theorem is stated over the real scalars.
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨S, hSm, hS⟩ := hi.exists_ae_tendsto_partialSum_of_isBoundedInProbabilityAlong hX hZ hs
    (TauCeti.isBoundedInProbabilityAlong_of_eLpNorm_le hp.ne' hf hbd.ne
      (.of_forall fun n ↦ le_iSup (fun k ↦ eLpNorm (partialSum Z k) p μ) n))
  exact ⟨S, hSm, hS, hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded hZ hs
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ aestronglyMeasurable_partialSum fun i _ ↦ hZ i) hS)
    hp hf hbd⟩

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] {r : ℕ → Ω → ℝ}

/-- **Bounded symmetric series detect copies of `c₀`.** On a probability space carrying an
independent Rademacher sequence `r`, a real or complex Banach space contains no copy of `c₀`,
that is admits no bounded-below continuous linear map from `C₀(ℕ, 𝕜)`, exactly when the partial
sums of every independent sign-symmetric a.e. strongly measurable family that are almost surely
bounded converge almost surely, to a strongly measurable limit. -/
theorem forall_exists_ae_tendsto_partialSum_iff_forall_not_antilipschitzWith
    (hri : iIndepFun r μ) (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) :
    (∀ Z : ℕ → Ω → E, (∀ i, AEStronglyMeasurable (Z i) μ) → iIndepFun Z μ →
      (∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ) →
      (∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum Z n ω‖ ≤ M) →
        ∃ S : Ω → E, StronglyMeasurable S ∧
          ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum Z n ω) atTop (𝓝 (S ω))) ↔
      ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T := by
  refine ⟨fun h ↦ ?_, fun hX Z hZ hi hs hb ↦
    hi.exists_ae_tendsto_partialSum_of_ae_bounded hX hZ hs hb⟩
  have := hri.isProbabilityMeasure
  refine (forall_tendsto_zero_of_ae_bounded_rademacher_partialSum_iff_forall_not_antilipschitzWith
    hri hr).1 fun x hx ↦ ?_
  -- The Rademacher series `∑ rᵢ xᵢ` is an independent symmetric series with bounded partial sums.
  have hu (i : ℕ) : Continuous fun t : ℝ ↦ (t : 𝕜) • x i :=
    RCLike.continuous_ofReal.smul continuous_const
  have hneg (i : ℕ) : IdentDistrib (fun ω ↦ -r i ω) (r i) μ μ :=
    ⟨(hr i).aemeasurable.neg, (hr i).aemeasurable, by
      rw [← Function.comp_def Neg.neg (r i),
        ← measurable_neg.aemeasurable.map_map_of_aemeasurable (hr i).aemeasurable,
        (hr i).map_eq, rademacherMeasure_map_neg]⟩
  obtain ⟨S, -, hS⟩ := h (fun i ω ↦ (r i ω : 𝕜) • x i)
    (fun i ↦ (hu i).comp_aestronglyMeasurable (hr i).aemeasurable.aestronglyMeasurable)
    (hri.comp (fun i t ↦ (t : 𝕜) • x i) fun i ↦ (hu i).measurable)
    (fun i ↦ by
      simpa only [Function.comp_def, RCLike.ofReal_neg, neg_smul] using
        (hneg i).comp (hu i).measurable)
    hx
  -- Along a convergent path the terms `rᵢ xᵢ` tend to zero, and `|rᵢ| = 1`.
  obtain ⟨ω, hω, hsign⟩ := (hS.and (ae_all_iff.2 fun i ↦
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hr i).map_eq)).exists
  have hterm : Tendsto (fun n ↦ (r n ω : 𝕜) • x n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, partialSum_succ, add_sub_cancel_left, sub_self] using
      ((hω.comp (tendsto_add_atTop_nat 1)).sub hω)
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine (tendsto_zero_iff_norm_tendsto_zero.1 hterm).congr fun n ↦ ?_
  rcases hsign n with h | h <;> simp [h]

end TauCeti.Probability
