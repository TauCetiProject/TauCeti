/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Probability.Gibbs.Potential.Coding.Contrast
public import TauCeti.Probability.Gibbs.Potential.SingleSite.RelativeEntropy
import TauCeti.Algebra.Order.BigOperators.Sum.FiniteSet
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.Probability.Gibbs.Potential.Coding.Frequency
import TauCeti.Probability.Gibbs.Potential.WeakLaw
import TauCeti.Statistics.Estimation.MinContrast

/-!
# Consistency of the coding and maximum pseudolikelihood estimators

Let `Φ θ`, `θ ∈ Θ`, be admissible nearest-neighbour potentials for a graph `G` on countably many
sites, with a σ-finite a priori measure `ρ` on the spin space and a compact parameter set `Θ`. One
configuration `ω` of a finite Gibbs measure `μ` of `Φ θ₀`, `θ₀ ∈ Θ`, is given.
The windows `D_n` index the sums. Evaluating the likelihoods also requires the spins at
neighbouring sites, which may lie outside the windows.
This file proves that the maximizers over `Θ` of the coding log-likelihood
(`TauCeti.Potential.codingLogLik`) and of the log-pseudolikelihood
(`TauCeti.Potential.pseudoLogLik`) tend to `θ₀` in `μ`-measure. Uniqueness of the Gibbs measure and
ergodicity are not assumed.

Both are cases of one theorem, `TauCeti.Potential.tendstoInMeasure_of_codingLogLik_le`, for the sum
of the logarithmic single-site densities over the sites of a set `S`, when each `S ∩ D_n` admits a
proper colouring with a common finite palette. One colour suffices for a coding set, and `S` is the
set of all sites for the pseudolikelihood. The assumptions are as follows.

* The number of sites in `S ∩ D_n` tends to infinity, and a set `C ⊆ S` of sites has a positive
  share in it. The sites `i ∈ C` have pairwise disjoint finite blocks of sites; in the applications
  the block of `i` is its neighbourhood.
* For `μ`-almost every configuration, the single-site densities at the observed spins in `S` lie
  in `[c, M]` with `c > 0`. For each `ε > 0`, one `δ > 0` works for continuity in the parameter
  simultaneously at all sites in `S` for `μ`-almost every configuration.
* For each measurable block event `A` and each `i ∈ C`, the Gibbs distribution of `Φ θ₀` in the
  block of `i` assigns `A` at least `b ρ^β(A)` for `μ`-almost every boundary condition, with a
  common `b > 0`. For the pseudolikelihood this follows from the single-site lower bound at all
  sites when each block is enumerated without repetition.
* Identifiability: the relative entropies of the single-site laws at the sites of `C` for `θ₀` and
  `α ∈ Θ` are at least a function of the block configuration, the same for all `i ∈ C`, whose
  integral is not zero unless `α = θ₀`.

The proof applies `TauCeti.tendstoInMeasure_of_isMinContrast`. The difference between the
normalised contrasts at `α` and `θ₀` is the sum of a centred average, which tends to zero by the
conditional weak law, and the average of the relative entropies of the single-site laws, which is
asymptotically bounded below because the block configurations for which they are bounded below
appear with a positive frequency.

## Main results

* `TauCeti.Potential.tendstoInMeasure_of_codingLogLik_le`: consistency for a properly coloured
  set `S` of sites.
* `TauCeti.Potential.tendstoInMeasure_codingEstimator`: consistency of the coding estimator.
* `TauCeti.Potential.tendstoInMeasure_pseudoLikelihoodEstimator`: consistency of the maximum
  pseudolikelihood estimator.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), Theorem 5.4 and its
  proof, pp. 193–195.
* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1, p. 211.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Function Topology
open scoped ENNReal NNReal Finset

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] [Countable I]
  {ρ : Measure E}

variable {Φ Ψ : Potential I E} {G : SimpleGraph I} {S C : Set I} [DecidablePred (· ∈ S)]
  [DecidablePred (· ∈ C)]

/-- Let `μ` be a finite Gibbs measure of `Φ`, where `Φ` and `Ψ` are admissible nearest-neighbour
potentials. Suppose that for `μ`-almost every configuration both single-site densities at the
observed spins in `S` lie in `[c, M]` with `c > 0`. If the sets `S ∩ D_n` admit proper colourings
with a common finite palette and their sizes tend to infinity, the average over `S ∩ D_n` of the
log density ratios minus their conditional means tends to zero in `μ`-measure. These means are
the relative entropies of the single-site laws. -/
private theorem tendstoInMeasure_average_log_sub_log_sub_klDiv [SigmaFinite ρ] [NeZero ρ]
    (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E] (hΦ : Φ.IsAdmissible ρ)
    (hΨ : Ψ.IsAdmissible ρ)
    (hΦG : Φ.IsNearestNeighbour G) (hΨG : Ψ.IsNearestNeighbour G) {κ : Type*} [Finite κ]
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (col : ι → I → κ)
    (hcol : ∀ n, ∀ i ∈ (D n).filter (· ∈ S), ∀ j ∈ (D n).filter (· ∈ S),
      G.Adj i j → col n i ≠ col n j) {c M : ℝ} (hc : 0 < c)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hΦb : ∀ᵐ ω ∂μ, ∀ i ∈ S, Φ.singleSiteDensity ρ i ω.val (ω.val i) ∈ Icc c M)
    (hΨb : ∀ᵐ ω ∂μ, ∀ i ∈ S, Ψ.singleSiteDensity ρ i ω.val (ω.val i) ∈ Icc c M)
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop)
    [IsFiniteMeasure μ] (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) :
    TendstoInMeasure μ (fun n ω ↦ (#{i ∈ D n | i ∈ S} : ℝ)⁻¹ * ∑ i ∈ D n with i ∈ S,
      (Real.log (Φ.singleSiteDensity ρ i ω.val (ω.val i)) -
        Real.log (Ψ.singleSiteDensity ρ i ω.val (ω.val i)) -
        (klDiv (Φ.singleSiteLaw ρ i ω.val) (Ψ.singleSiteLaw ρ i ω.val)).toReal)) l 0 := by
  have hS {n : ι} {i : I} (hi : i ∈ (D n).filter (· ∈ S)) : i ∈ S := (Finset.mem_filter.1 hi).2
  have hm {Φ : Potential I E} (hΦ : Φ.IsAdmissible ρ) (i : I) :
      Measurable fun ω : I → E ↦ Real.log (Φ.singleSiteDensity ρ i ω (ω i)) :=
    Real.measurable_log.comp ((hΦ.measurable_uncurry_singleSiteDensity i).comp
      (measurable_id.prodMk (measurable_pi_apply i)))
  have h := tendstoInMeasure_average_sub_integral_singleSiteLaw ρ Γ hΦ hΦG col hcol hD
    (f := fun i ω ↦ Real.log (Φ.singleSiteDensity ρ i ω (ω i)) -
      Real.log (Ψ.singleSiteDensity ρ i ω (ω i)))
    (fun n i _ ↦ ((hm hΦ i).sub (hm hΨ i)).aemeasurable)
    (fun n i _ ω η h ↦ by
      have hη (j : I) (hj : G.Adj i j) : ω j = η j := h j (mem_insert_of_mem i hj)
      simp only [h i (mem_insert i _), singleSiteDensity_eq_of_eqOn_neighborSet ρ hΦG i hη,
        singleSiteDensity_eq_of_eqOn_neighborSet ρ hΨG i hη])
    (fun n i hi ↦ (hΦb.and hΨb).mono fun ω hω ↦
      Real.abs_log_sub_log_le_log_of_mem_Icc hc (hω.1 i (hS hi)) (hω.2 i (hS hi))) hμ
  simpa only [singleSiteDensity_update_self, update_self, ← hΦ.toReal_klDiv_singleSiteLaw hΨ]
    using h

/-- **Asymptotic separation of the contrasts.** Retain the assumptions on `Φ`, `Ψ`, `μ`, the
density bounds and the growing coloured sets of `tendstoInMeasure_average_log_sub_log_sub_klDiv`.
Suppose `C ⊆ S` eventually occupies at least a fixed positive share of `S ∩ D_n` and its finite
blocks are pairwise disjoint. Assume the block lower bound of
`TauCeti.Potential.tendstoInMeasure_of_codingLogLik_le`. At each site in `C`, suppose the relative
entropy of the single-site laws of `Φ` and `Ψ` is bounded below `μ`-a.e. by a function `m` of the
block configuration with nonzero lower integral under the block product measure. Then there is
`k > 0` such that for every `ε > 0`, the average log density ratio over `S ∩ D_n` exceeds `k - ε`
outside a set whose `μ`-measure tends to zero. -/
private theorem exists_pos_tendsto_measure_average_log_sub_log_le [SigmaFinite ρ] [NeZero ρ]
    (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E] (hΦ : Φ.IsAdmissible ρ)
    (hΨ : Ψ.IsAdmissible ρ)
    (hΦG : Φ.IsNearestNeighbour G) (hΨG : Ψ.IsNearestNeighbour G) {κ : Type*} [Finite κ]
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (col : ι → I → κ)
    (hcol : ∀ n, ∀ i ∈ (D n).filter (· ∈ S), ∀ j ∈ (D n).filter (· ∈ S),
      G.Adj i j → col n i ≠ col n j) {c M : ℝ} (hc : 0 < c)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hΦb : ∀ᵐ ω ∂μ, ∀ i ∈ S, Φ.singleSiteDensity ρ i ω.val (ω.val i) ∈ Icc c M)
    (hΨb : ∀ᵐ ω ∂μ, ∀ i ∈ S, Ψ.singleSiteDensity ρ i ω.val (ω.val i) ∈ Icc c M)
    {β : Type*} [Fintype β] (nb : I → β → I) (hCS : C ⊆ S)
    (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop) {r : ℝ} (hr : 0 < r)
    (hdens : ∀ᶠ n in l, r * #{i ∈ D n | i ∈ S} ≤ #{i ∈ D n | i ∈ C})
    [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) {b : ℝ} (hb : 0 < b)
    (hblock : ∀ A : Set (β → E), MeasurableSet A → ∀ i ∈ C, ∀ᵐ ω ∂μ,
      ENNReal.ofReal b * (Measure.pi fun _ : β ↦ ρ) A ≤
        Φ.gibbsDistributionWith ρ (Finset.univ.image (nb i)) ω.val {x | (fun k ↦ x (nb i k)) ∈ A})
    {m : (β → E) → ℝ≥0∞} (hm : ∀ i ∈ C, ∀ᵐ ω ∂μ, m (fun k ↦ ω.val (nb i k)) ≤
      klDiv (Φ.singleSiteLaw ρ i ω.val) (Ψ.singleSiteLaw ρ i ω.val))
    (hm0 : ∫⁻ z, m z ∂Measure.pi (fun _ : β ↦ ρ) ≠ 0) :
    ∃ k > 0, ∀ ε > 0, Tendsto (fun n ↦ μ {ω | (#{i ∈ D n | i ∈ S} : ℝ)⁻¹ *
      ∑ i ∈ D n with i ∈ S, (Real.log (Φ.singleSiteDensity ρ i ω.val (ω.val i)) -
        Real.log (Ψ.singleSiteDensity ρ i ω.val (ω.val i))) ≤ k - ε}) l (𝓝 0) := by
  classical
  obtain ⟨A, hA, hA0, hAtop, t, ht, htm⟩ :=
    exists_measurableSet_forall_le_of_lintegral_ne_zero
      (fun _ hs ↦ Measure.exists_subset_measure_lt_top hs) hm0
  have hρA : 0 < (Measure.pi fun _ : β ↦ ρ).real A := ENNReal.toReal_pos hA0.ne' hAtop.ne
  have hrt : 0 < r * t := mul_pos hr ht
  refine ⟨r * t * (b * (Measure.pi fun _ : β ↦ ρ).real A), by positivity, fun ε hε ↦ ?_⟩
  have hD' : Tendsto (fun n ↦ #{i ∈ D n | i ∈ C}) l atTop :=
    tendsto_natCast_atTop_iff.1 <| tendsto_atTop_mono' l hdens
      ((tendsto_natCast_atTop_atTop.comp hD).const_mul_atTop hr)
  -- the frequency of `A` is asymptotically at least `b ρ^β(A)`, and the centred average is small
  have hfreq := tendsto_measure_codingFrequency_le ρ Γ hΦ nb hnb hμ hA (hblock A hA) hD'
    (ε := ε / (2 * (r * t))) (by positivity)
  have havg := (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_average_log_sub_log_sub_klDiv Γ hΦ hΨ
    hΦG hΨG col hcol hc hΦb hΨb hD hμ)) (ε / 2) (half_pos hε)
  have hle : ∀ᵐ ω ∂μ, ∀ i ∈ C, (fun k ↦ ω.val (nb i k)) ∈ A →
      t ≤ (klDiv (Φ.singleSiteLaw ρ i ω.val) (Ψ.singleSiteLaw ρ i ω.val)).toReal := by
    refine (ae_all_iff.2 fun i ↦ ?_)
    by_cases hi : i ∈ C
    · have hbounds := ae_ae_update_of_isGibbs Γ hμ i
        (p := fun x ↦ Φ.singleSiteDensity ρ i x (x i) ≤ M ∧ c ≤ Ψ.singleSiteDensity ρ i x (x i))
        ((hΦb.and hΨb).mono fun _ h ↦ ⟨(h.1 i (hCS hi)).2, (h.2 i (hCS hi)).1⟩)
      simp only [singleSiteDensity_update_self, update_self] at hbounds
      filter_upwards [hm i hi, hbounds] with ω hω hωb _ hωA
      exact (ENNReal.toReal_mono (klDiv_singleSiteLaw_ne_top hc
        (hωb.mono fun _ h ↦ h.1) (hωb.mono fun _ h ↦ h.2))
        ((htm _ hωA).trans hω)).trans' (by simp)
    · exact ae_of_all _ fun ω h ↦ absurd h hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hfreq.add havg) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hdens] with n hn
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hle] with ω hω hωk
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, Pi.zero_apply, sub_zero,
    Real.norm_eq_abs, Finset.sum_sub_distrib, mul_sub] at hωk hnot
  have hkl := mul_frequency_le_average (Finset.monotone_filter_right (D n)
    (fun _ _ hi ↦ hCS hi)) (fun i ↦ (fun k ↦ ω.val (nb i k)) ∈ A)
    t.coe_nonneg hn (fun i _ ↦ ENNReal.toReal_nonneg) (fun i hi ↦ hω i (Finset.mem_filter.1 hi).2)
  rw [Finset.filter_filter] at hkl
  have hfr := mul_lt_mul_of_pos_left hnot.1 hrt
  have hε' : r * t * (ε / (2 * (r * t))) = ε / 2 := by field_simp
  rw [mul_sub, hε'] at hfr
  linarith [(abs_lt.1 hnot.2).1]

/-! ### Consistency -/

variable {P : Type*} [PseudoMetricSpace P] {Φ : P → Potential I E} {Θ : Set P} {θ₀ : P}

variable [SigmaFinite ρ] [NeZero ρ] (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- **Consistency on a properly coloured set of sites.** Let `Φ θ`, `θ ∈ Θ`, be admissible
nearest-neighbour potentials with `Θ` compact, let `col n` properly colour `S ∩ D_n` using a
common finite palette, with `#(S ∩ D_n) → ∞`, and let the sites `i` of a subset `C` of
`S`, which has at least the share `r > 0` in `S ∩ D_n`, have pairwise disjoint finite blocks
`nb i`. Assume that

* for `μ`-almost every configuration, the single-site densities at the observed spins in `S` lie
  in `[c, M]` with `c > 0`. For each `ε > 0`, there is a `δ > 0` such that for `μ`-almost every
  configuration, any two parameters in `Θ` less than `δ` apart give densities differing by at most
  `ε` at the observed spins simultaneously at all sites in `S`.
* for each measurable block event `A` and each `i ∈ C`, the Gibbs distribution of `Φ θ₀` in the
  block of `i` assigns `A` at least `b ρ^β(A)` for `μ`-almost every boundary condition, with a
  common `b > 0`.
* the relative entropy of the single-site laws at `i ∈ C` for `θ₀` and `α` is almost everywhere at
  least the function `m α` of the block configuration, whose lower integral vanishes only
  if `α = θ₀`.

Let `μ` be a finite Gibbs measure of `Φ θ₀`. Then all random parameters `θhat n` in `Θ` whose
log-pseudolikelihood `∑_{i ∈ S ∩ D_n} log π_i(ω_i | ω; θ)` is at least that of `θ₀`, including
its maximizers over `Θ`, tend to `θ₀` in `μ`-measure. No measurability of `θhat n` is assumed. -/
theorem tendstoInMeasure_of_codingLogLik_le (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ)
    (hadm : ∀ θ ∈ Θ, (Φ θ).IsAdmissible ρ) (hnn : ∀ θ ∈ Θ, (Φ θ).IsNearestNeighbour G)
    {κ : Type*} [Finite κ]
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (col : ι → I → κ)
    (hcol : ∀ n, ∀ i ∈ (D n).filter (· ∈ S), ∀ j ∈ (D n).filter (· ∈ S),
      G.Adj i j → col n i ≠ col n j)
    {β : Type*} [Fintype β] (nb : I → β → I) (hCS : C ⊆ S)
    (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop) {r : ℝ} (hr : 0 < r)
    (hdens : ∀ᶠ n in l, r * #{i ∈ D n | i ∈ S} ≤ #{i ∈ D n | i ∈ C})
    {c M : ℝ} (hc : 0 < c)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hbdd : ∀ᵐ ω ∂μ, ∀ α ∈ Θ, ∀ i ∈ S,
      (Φ α).singleSiteDensity ρ i ω.val (ω.val i) ∈ Icc c M)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᵐ ω ∂μ, ∀ α ∈ Θ, ∀ α' ∈ Θ,
      dist α α' < δ → ∀ i ∈ S,
        |(Φ α).singleSiteDensity ρ i ω.val (ω.val i) -
          (Φ α').singleSiteDensity ρ i ω.val (ω.val i)| ≤ ε)
    [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ (hadm θ₀ hθ₀)).IsGibbs μ) {b : ℝ} (hb : 0 < b)
    (hblock : ∀ A : Set (β → E), MeasurableSet A → ∀ i ∈ C, ∀ᵐ ω ∂μ,
      ENNReal.ofReal b * (Measure.pi fun _ : β ↦ ρ) A ≤ (Φ θ₀).gibbsDistributionWith ρ
        (Finset.univ.image (nb i)) ω.val {x | (fun k ↦ x (nb i k)) ∈ A})
    (m : P → (β → E) → ℝ≥0∞) (hm : ∀ α ∈ Θ, ∀ i ∈ C, ∀ᵐ ω ∂μ, m α (fun k ↦ ω.val (nb i k)) ≤
      klDiv ((Φ θ₀).singleSiteLaw ρ i ω.val) ((Φ α).singleSiteLaw ρ i ω.val))
    (hm0 : ∀ α ∈ Θ, ∫⁻ z, m α z ∂Measure.pi (fun _ : β ↦ ρ) = 0 → α = θ₀)
    {θhat : ι → (⊤ : Subshift Γ I E) → P}
    (hmax : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ ∧
      codingLogLik Φ ρ S (D n) θ₀ ω.val ≤ codingLogLik Φ ρ S (D n) (θhat n ω) ω.val) :
    TendstoInMeasure μ θhat l fun _ ↦ θ₀ := by
  have hsep (α : P) (hα : α ∈ Θ) (hne : α ≠ θ₀) :=
    exists_pos_tendsto_measure_average_log_sub_log_le Γ (hadm θ₀ hθ₀) (hadm α hα) (hnn θ₀ hθ₀)
      (hnn α hα) col hcol hc (hbdd.mono fun _ h ↦ h θ₀ hθ₀) (hbdd.mono fun _ h ↦ h α hα)
      nb hCS hnb hD hr hdens hμ hb hblock (hm α hα) fun h ↦ hne (hm0 α hα h)
  choose! K hK0 hK using hsep
  -- the contrast is minus the normalised coding log-likelihood
  refine tendstoInMeasure_of_isMinContrast hΘ
    (fun n α ω ↦ -((#{i ∈ D n | i ∈ S} : ℝ)⁻¹ * codingLogLik Φ ρ S (D n) α ω.val)) K hK0
    (fun α hα hne ε hε ↦ ?_) (fun δ hδ ↦ ?_) θhat fun n ↦ (hmax n).mono fun ω hω ↦
      ⟨hω.1, neg_le_neg (mul_le_mul_of_nonneg_left hω.2 (by positivity))⟩
  · refine (hK α hα hne ε hε).congr fun n ↦ ?_
    simp only [neg_sub_neg, ← mul_sub, codingLogLik_def, ← Finset.sum_sub_distrib]
  · -- the modulus of continuity is eventually smaller than `δ` almost everywhere
    obtain ⟨η, hη, h⟩ := hcont (c * (δ / 2)) (by positivity)
    refine ⟨η, hη, tendsto_const_nhds.congr fun n ↦ (measure_mono_null_ae ?_ measure_empty).symm⟩
    filter_upwards [hbdd, h] with ω hbω hω
    rintro ⟨α, hα, α', hα', hdist, hle⟩
    rw [neg_sub_neg, abs_sub_comm] at hle
    exact absurd (hle.trans (abs_inv_mul_codingLogLik_sub_le (c := c) (half_pos hδ).le
      (fun i _ hi ↦ (hbω α hα i hi).1) (fun i _ hi ↦ (hbω α' hα' i hi).1)
      fun i _ hi ↦ hω α hα α' hα' hdist i hi)) (half_lt_self hδ).not_ge

/-- **Consistency of the coding estimator.** Let `Φ θ`, `θ ∈ Θ`, be admissible nearest-neighbour
potentials with `Θ` compact, let `S` be a coding set (an independent set of the graph) with
`#(S ∩ D_n) → ∞`, and let the sites of a subset `C` of `S` with a positive share in `S ∩ D_n` have
pairwise disjoint finite blocks. Fix `θ₀ ∈ Θ` and a finite Gibbs measure `μ` of `Φ θ₀`.
Under the assumptions on the single-site densities, the block
configurations and identifiability of `TauCeti.Potential.tendstoInMeasure_of_codingLogLik_le`,
random parameters in `Θ` whose coding log-likelihood over `S ∩ D_n` is at least that of `θ₀`, in
particular its maximizers over `Θ`, tend to `θ₀` in `μ`-measure. -/
theorem tendstoInMeasure_codingEstimator (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ)
    (hadm : ∀ θ ∈ Θ, (Φ θ).IsAdmissible ρ) (hnn : ∀ θ ∈ Θ, (Φ θ).IsNearestNeighbour G)
    (hS : G.IsIndepSet S) {β : Type*} [Fintype β] (nb : I → β → I) (hCS : C ⊆ S)
    (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop) {r : ℝ} (hr : 0 < r)
    (hdens : ∀ᶠ n in l, r * #{i ∈ D n | i ∈ S} ≤ #{i ∈ D n | i ∈ C})
    {c M : ℝ} (hc : 0 < c)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hbdd : ∀ᵐ ω ∂μ, ∀ α ∈ Θ, ∀ i ∈ S,
      (Φ α).singleSiteDensity ρ i ω.val (ω.val i) ∈ Icc c M)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᵐ ω ∂μ, ∀ α ∈ Θ, ∀ α' ∈ Θ,
      dist α α' < δ → ∀ i ∈ S,
        |(Φ α).singleSiteDensity ρ i ω.val (ω.val i) -
          (Φ α').singleSiteDensity ρ i ω.val (ω.val i)| ≤ ε)
    [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ (hadm θ₀ hθ₀)).IsGibbs μ) {b : ℝ} (hb : 0 < b)
    (hblock : ∀ A : Set (β → E), MeasurableSet A → ∀ i ∈ C, ∀ᵐ ω ∂μ,
      ENNReal.ofReal b * (Measure.pi fun _ : β ↦ ρ) A ≤ (Φ θ₀).gibbsDistributionWith ρ
        (Finset.univ.image (nb i)) ω.val {x | (fun k ↦ x (nb i k)) ∈ A})
    (m : P → (β → E) → ℝ≥0∞) (hm : ∀ α ∈ Θ, ∀ i ∈ C, ∀ᵐ ω ∂μ, m α (fun k ↦ ω.val (nb i k)) ≤
      klDiv ((Φ θ₀).singleSiteLaw ρ i ω.val) ((Φ α).singleSiteLaw ρ i ω.val))
    (hm0 : ∀ α ∈ Θ, ∫⁻ z, m α z ∂Measure.pi (fun _ : β ↦ ρ) = 0 → α = θ₀)
    {θhat : ι → (⊤ : Subshift Γ I E) → P}
    (hmax : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ ∧
      codingLogLik Φ ρ S (D n) θ₀ ω.val ≤ codingLogLik Φ ρ S (D n) (θhat n ω) ω.val) :
    TendstoInMeasure μ θhat l fun _ ↦ θ₀ :=
  tendstoInMeasure_of_codingLogLik_le Γ hΘ hθ₀ hadm hnn (fun _ _ ↦ ())
    (fun _ _ hi _ hj hij ↦ absurd hij
      (hS (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij.ne))
    nb hCS hnb hD hr hdens hc hbdd hcont hμ hb
    hblock m hm hm0 hmax

/-- **Consistency of the maximum pseudolikelihood estimator.** Let `Φ θ`, `θ ∈ Θ`, be admissible
nearest-neighbour potentials with `Θ` compact, for a graph that has a proper colouring with finitely
many colours, and let `#D_n → ∞`. Let the sites `i` of a set `C` with at least the share `r > 0` in
`D_n` have pairwise disjoint finite blocks, enumerated without repetition by `nb i`.
Fix `θ₀ ∈ Θ` and a finite Gibbs measure `μ` of `Φ θ₀`. Assume that for all parameters in `Θ` the
single-site densities at the observed spins at all sites lie in `[c, M]` with `c > 0` for
`μ`-almost every configuration. For each `ε > 0`, assume that one `δ > 0` works for continuity
in the parameter simultaneously at all sites for `μ`-almost every configuration. Assume that the
relative entropy of the single-site laws at `i ∈ C` for `θ₀` and `α` is almost everywhere at least
the function `m α` of the block configuration, whose lower integral vanishes only if
`α = θ₀`. Then random parameters in `Θ` whose pseudolikelihood over `D_n` is
at least that of `θ₀`, in particular its maximizers over `Θ`, tend to `θ₀` in `μ`-measure. -/
theorem tendstoInMeasure_pseudoLikelihoodEstimator (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ)
    (hadm : ∀ θ ∈ Θ, (Φ θ).IsAdmissible ρ) (hnn : ∀ θ ∈ Θ, (Φ θ).IsNearestNeighbour G)
    {κ : Type*} [Finite κ] (col : G.Coloring κ) {β : Type*} [Fintype β] (nb : I → β → I)
    (hinj : ∀ i ∈ C, Injective (nb i)) (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    {ι : Type*} {l : Filter ι} {D : ι → Finset I} (hD : Tendsto (fun n ↦ #(D n)) l atTop)
    {r : ℝ} (hr : 0 < r) (hdens : ∀ᶠ n in l, r * #(D n) ≤ #{i ∈ D n | i ∈ C})
    {c M : ℝ} (hc : 0 < c)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hbdd : ∀ᵐ ω ∂μ, ∀ α ∈ Θ, ∀ i, (Φ α).singleSiteDensity ρ i ω.val (ω.val i) ∈ Icc c M)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᵐ ω ∂μ, ∀ α ∈ Θ, ∀ α' ∈ Θ,
      dist α α' < δ → ∀ i,
        |(Φ α).singleSiteDensity ρ i ω.val (ω.val i) -
          (Φ α').singleSiteDensity ρ i ω.val (ω.val i)| ≤ ε)
    [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ (hadm θ₀ hθ₀)).IsGibbs μ)
    (m : P → (β → E) → ℝ≥0∞) (hm : ∀ α ∈ Θ, ∀ i ∈ C, ∀ᵐ ω ∂μ, m α (fun k ↦ ω.val (nb i k)) ≤
      klDiv ((Φ θ₀).singleSiteLaw ρ i ω.val) ((Φ α).singleSiteLaw ρ i ω.val))
    (hm0 : ∀ α ∈ Θ, ∫⁻ z, m α z ∂Measure.pi (fun _ : β ↦ ρ) = 0 → α = θ₀)
    {θhat : ι → (⊤ : Subshift Γ I E) → P}
    (hmax : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ ∧
      pseudoLogLik Φ ρ (D n) θ₀ ω.val ≤ pseudoLogLik Φ ρ (D n) (θhat n ω) ω.val) :
    TendstoInMeasure μ θhat l fun _ ↦ θ₀ := by
  -- the lower bound for the single-site densities at every site gives one for the blocks
  have hlaw : ∀ᵐ ω ∂μ, ∀ i, ENNReal.ofReal c • ρ ≤ (Φ θ₀).singleSiteLaw ρ i ω.val := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [ae_ae_update_of_isGibbs Γ hμ i
      (p := fun x ↦ c ≤ (Φ θ₀).singleSiteDensity ρ i x (x i))
      (hbdd.mono fun _ h ↦ (h θ₀ hθ₀ i).1)] with ω hω
    simp only [singleSiteDensity_update_self, update_self] at hω
    rw [singleSiteLaw_def, ← withDensity_const]
    exact withDensity_mono (hω.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
  refine tendstoInMeasure_of_codingLogLik_le (S := univ) Γ hΘ hθ₀ hadm hnn (fun _ ↦ col)
    (fun _ _ _ _ _ hij ↦ col.valid hij) nb (subset_univ C) hnb (by simpa using hD) hr
    (by simpa using hdens) hc (by simpa using hbdd) (by simpa using hcont)
    hμ (pow_pos hc (Fintype.card β)) (fun A _ i hi ↦ ?_) m hm hm0
    (by simpa only [codingLogLik_univ] using hmax)
  filter_upwards [ae_ae_gibbsDistributionWith_of_isGibbs Γ hμ (Finset.univ.image (nb i))
    (p := fun x ↦ ∀ j, ENNReal.ofReal c • ρ ≤ (Φ θ₀).singleSiteLaw ρ j x) hlaw] with ω hω
  rw [ENNReal.ofReal_pow hc.le]
  exact pow_card_mul_pi_le_gibbsDistributionWith_image (hadm θ₀ hθ₀) (hinj i hi)
    ω.val (fun k ↦ hω.mono fun _ hx ↦ hx (nb i k)) A

end TauCeti.Potential
