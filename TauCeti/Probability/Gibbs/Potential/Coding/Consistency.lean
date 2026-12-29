/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Gibbs.Potential.Coding.Contrast
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.Probability.Gibbs.Potential.Coding.Frequency
import TauCeti.Probability.Gibbs.Potential.WeakLaw
import TauCeti.Statistics.Estimation.MinContrast

/-!
# Consistency of the coding and maximum pseudolikelihood estimators

Let `Φ θ`, `θ ∈ Θ`, be admissible nearest-neighbour potentials for a graph `G` on countably many
sites, with a σ-finite a priori measure `ρ` on the spin space and a compact parameter set `Θ`. One
configuration `ω` of a finite Gibbs measure `μ` of `Φ θ₀`, `θ₀ ∈ Θ`, is observed in windows `D_n`.
This file proves that the maximizers over `Θ` of the coding log-likelihood
(`TauCeti.Potential.codingLogLik`) and of the log-pseudolikelihood
(`TauCeti.Potential.pseudoLogLik`) tend to `θ₀` in `μ`-measure. Uniqueness of the Gibbs measure and
ergodicity are not assumed.

Both are cases of one theorem, `TauCeti.Potential.tendstoInMeasure_of_codingLogLik_le`, for the sum
of the logarithmic single-site densities over the sites of a set `S`, when the sites of `S` have a
proper colouring with finitely many colours: one colour suffices for a coding set, and `S` is the
set of all sites for the pseudolikelihood. The assumptions are as follows.

* The number of sites in `S ∩ D_n` tends to infinity, and a set `C ⊆ S` of sites has a positive
  share in it. The sites `i ∈ C` have pairwise disjoint finite blocks of sites; in the applications
  the block of `i` is its neighbourhood.
* The single-site densities at the sites of `S` take values in an interval `[c, M]` with `c > 0`,
  and are uniformly continuous in the parameter.
* Under the Gibbs distributions of `Φ θ₀` the block configurations have a density with a positive
  lower bound. For the pseudolikelihood this follows from the bounds on the single-site densities.
* Identifiability: the relative entropies of the single-site laws at the sites of `C` for `θ₀` and
  `α ∈ Θ` are at least a function of the block configuration, the same for all `i ∈ C`, whose
  integral is not zero unless `α = θ₀`.

The proof applies `TauCeti.tendstoInMeasure_of_isMinContrast`. The difference between the
normalised contrasts at `α` and `θ₀` is the sum of a centred average, which tends to zero by the
conditional weak law, and the average of the relative entropies of the single-site laws, which is
asymptotically bounded below because the block configurations for which they are bounded below
appear with a positive frequency.

## Main results

* `TauCeti.Potential.IsAdmissible.absolutelyContinuous_singleSiteLaw`,
  `TauCeti.Potential.IsAdmissible.llr_singleSiteLaw_ae_eq`,
  `TauCeti.Potential.IsAdmissible.toReal_klDiv_singleSiteLaw`: absolute continuity, log-likelihood
  ratio and relative entropy of the single-site laws of admissible potentials.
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

section KullbackLeibler

variable {Φ Ψ : Potential I E}

/-- The single-site laws of any potential are absolutely continuous with respect to those of an
admissible potential, whatever the sites and the boundary conditions. -/
theorem IsAdmissible.absolutelyContinuous_singleSiteLaw (hΨ : Ψ.IsAdmissible ρ)
    (Φ : Potential I E) (i j : I) (ω η : I → E) :
    Φ.singleSiteLaw ρ i ω ≪ Ψ.singleSiteLaw ρ j η := by
  have := hΨ.sigmaFinite j
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [singleSiteLaw_def, withDensity_zero_left]
    exact Measure.AbsolutelyContinuous.zero _
  rw [singleSiteLaw_def, singleSiteLaw_def]
  refine (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    (measurable_singleSiteDensity Ψ ρ (hΨ.measurable_hamiltonian {j}) η).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.2 (Ψ.singleSiteDensity_pos ρ y
      (hΨ.partitionFunctionWith_ne_zero _ _) (hΨ.partitionFunctionWith_ne_top _ _))).ne'))

/-- The log-likelihood ratio of the single-site laws of two admissible potentials with the same
boundary condition is the difference of the logarithms of the single-site densities. -/
theorem IsAdmissible.llr_singleSiteLaw_ae_eq (hΦ : Φ.IsAdmissible ρ) (hΨ : Ψ.IsAdmissible ρ)
    (i : I) (ω : I → E) :
    llr (Φ.singleSiteLaw ρ i ω) (Ψ.singleSiteLaw ρ i ω) =ᵐ[Φ.singleSiteLaw ρ i ω]
      fun y ↦ Real.log (Φ.singleSiteDensity ρ i ω y) - Real.log (Ψ.singleSiteDensity ρ i ω y) := by
  have hac := hΨ.absolutelyContinuous_singleSiteLaw Φ i i ω ω
  have hσ : SigmaFinite (Ψ.singleSiteLaw ρ i ω) := inferInstance
  rw [singleSiteLaw_def Ψ] at hσ hac ⊢
  rw [singleSiteLaw_def Φ] at hac ⊢
  exact llr_withDensity_ofReal_ae_eq
    (measurable_singleSiteDensity Φ ρ (hΦ.measurable_hamiltonian {i}) ω).aemeasurable
    (measurable_singleSiteDensity Ψ ρ (hΨ.measurable_hamiltonian {i}) ω).aemeasurable hac

/-- The relative entropy of the single-site laws of two admissible potentials with the same
boundary condition is the mean of the logarithm of the ratio of the single-site densities. If
the relative entropy is infinite, the logarithm is not integrable and both sides are zero. -/
theorem IsAdmissible.toReal_klDiv_singleSiteLaw (hΦ : Φ.IsAdmissible ρ) (hΨ : Ψ.IsAdmissible ρ)
    (i : I) (ω : I → E) :
    (klDiv (Φ.singleSiteLaw ρ i ω) (Ψ.singleSiteLaw ρ i ω)).toReal =
      ∫ y, (Real.log (Φ.singleSiteDensity ρ i ω y) - Real.log (Ψ.singleSiteDensity ρ i ω y))
        ∂Φ.singleSiteLaw ρ i ω := by
  have := hΦ.sigmaFinite i
  rcases eq_zero_or_neZero ρ with rfl | _
  · simp [singleSiteLaw_def]
  have := Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero {i} ω)
    (hΦ.partitionFunctionWith_ne_top {i} ω)
  have := Ψ.isProbabilityMeasure_singleSiteLaw ρ (hΨ.partitionFunctionWith_ne_zero {i} ω)
    (hΨ.partitionFunctionWith_ne_top {i} ω)
  rw [toReal_klDiv_of_measure_eq (hΨ.absolutelyContinuous_singleSiteLaw Φ i i ω ω)
    (by simp only [measure_univ])]
  exact integral_congr_ae (hΦ.llr_singleSiteLaw_ae_eq hΨ i ω)

end KullbackLeibler

variable {Φ Ψ : Potential I E} {G : SimpleGraph I} {S C : Set I} [DecidablePred (· ∈ S)]
  [DecidablePred (· ∈ C)]

omit [Countable I] in
/-- If two single-site densities at `i` take values in `[c, M]` at `y`, with `c > 0`, their
logarithms there differ by at most `log (M / c)`. -/
private theorem abs_log_singleSiteDensity_sub_le {c M : ℝ} (hc : 0 < c) {i : I} {ω : I → E} {y : E}
    (hΦb : Φ.singleSiteDensity ρ i ω y ∈ Icc c M) (hΨb : Ψ.singleSiteDensity ρ i ω y ∈ Icc c M) :
    |Real.log (Φ.singleSiteDensity ρ i ω y) - Real.log (Ψ.singleSiteDensity ρ i ω y)| ≤
      Real.log (M / c) := by
  -- an upper bound `M` for one value is at most `M / c` times any other value
  have h {p q : ℝ} (hp : p ∈ Icc c M) (hq : q ∈ Icc c M) : p ≤ M / c * q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul hp.2 hq.1 hc.le (hc.le.trans (hp.1.trans hp.2))
  exact Real.abs_log_sub_log_le_log (hc.trans_le hΦb.1) (hc.trans_le hΨb.1) (h hΦb hΨb) (h hΨb hΦb)

omit [Countable I] in
/-- If the single-site densities of two potentials at `i` lie in `[c, M]` with `c > 0`, the relative
entropy of the single-site laws at `i` is finite. -/
private theorem klDiv_singleSiteLaw_ne_top {c M : ℝ} (hc : 0 < c) {i : I} {ω : I → E}
    (hΦb : ∀ y, Φ.singleSiteDensity ρ i ω y ∈ Icc c M)
    (hΨb : ∀ y, Ψ.singleSiteDensity ρ i ω y ∈ Icc c M) :
    klDiv (Φ.singleSiteLaw ρ i ω) (Ψ.singleSiteLaw ρ i ω) ≠ ∞ := by
  -- a positive density forces a positive finite partition function, so the laws are finite
  have hfin {Φ : Potential I E} (hb : ∀ y, Φ.singleSiteDensity ρ i ω y ∈ Icc c M) :
      IsFiniteMeasure (Φ.singleSiteLaw ρ i ω) := by
    rcases isEmpty_or_nonempty E with hE | ⟨⟨y⟩⟩
    · rw [Measure.eq_zero_of_isEmpty (Φ.singleSiteLaw ρ i ω)]
      infer_instance
    · have hZ : (Φ.partitionFunctionWith ρ {i} ω).toReal ≠ 0 := fun h ↦ by
        have := (hb y).1
        rw [singleSiteDensity_def, h, div_zero] at this
        exact this.not_gt hc
      have := Φ.isProbabilityMeasure_singleSiteLaw ρ (ENNReal.toReal_ne_zero.1 hZ).1
        (ENNReal.toReal_ne_zero.1 hZ).2
      infer_instance
  have := hfin hΦb
  have := hfin hΨb
  refine klDiv_ne_top_of_le_smul (c := (M / c).toNNReal) ?_
  rw [singleSiteLaw_def, singleSiteLaw_def]
  refine (withDensity_mono (ae_of_all _ fun y ↦ ?_)).trans_eq
    (withDensity_smul' ((M / c).toNNReal : ℝ≥0∞) _ ENNReal.coe_ne_top)
  have hM : 0 ≤ M := hc.le.trans ((hΦb y).1.trans (hΦb y).2)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (div_nonneg hM hc.le)]
  refine ENNReal.ofReal_le_ofReal ((hΦb y).2.trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (hΨb y).1 hM

/-- The average over the sites of `S ∩ D` of the logarithmic ratios of the single-site densities
of two potentials, minus their conditional means, tends to zero in measure under every finite Gibbs
measure of the first potential. The conditional means are the relative entropies of the single-site
laws. -/
private theorem tendstoInMeasure_average_log_sub_log_sub_klDiv [SigmaFinite ρ] [NeZero ρ]
    (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E] (hΦ : Φ.IsAdmissible ρ)
    (hΨ : Ψ.IsAdmissible ρ)
    (hΦG : Φ.IsNearestNeighbour G) (hΨG : Ψ.IsNearestNeighbour G) {κ : Type*} [Finite κ]
    (col : I → κ) (hcol : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → col i ≠ col j) {c M : ℝ} (hc : 0 < c)
    (hΦb : ∀ i ∈ S, ∀ ω y, Φ.singleSiteDensity ρ i ω y ∈ Icc c M)
    (hΨb : ∀ i ∈ S, ∀ ω y, Ψ.singleSiteDensity ρ i ω y ∈ Icc c M)
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop) {μ : Measure (⊤ : Subshift Γ I E)}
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
  have h := tendstoInMeasure_average_sub_integral_singleSiteLaw ρ Γ hΦ hΦG col
    (fun n i hi j hj ↦ hcol i (hS hi) j (hS hj)) hD
    (f := fun i ω ↦ Real.log (Φ.singleSiteDensity ρ i ω (ω i)) -
      Real.log (Ψ.singleSiteDensity ρ i ω (ω i)))
    (fun n i _ ↦ (hm hΦ i).sub (hm hΨ i))
    (fun n i _ ω η h ↦ by
      have hη (j : I) (hj : G.Adj i j) : ω j = η j := h j (mem_insert_of_mem i hj)
      simp only [h i (mem_insert i _), singleSiteDensity_eq_of_eqOn_neighborSet ρ hΦG i hη,
        singleSiteDensity_eq_of_eqOn_neighborSet ρ hΨG i hη])
    (fun n i hi ω ↦ abs_log_singleSiteDensity_sub_le hc (hΦb i (hS hi) ω _) (hΨb i (hS hi) ω _)) hμ
  simpa only [singleSiteDensity_update_self, update_self, ← hΦ.toReal_klDiv_singleSiteLaw hΨ]
    using h

omit [MeasurableSpace E] [DecidableEq I] [Countable I] in
/-- Let `t` be a lower bound for the relative entropies of the single-site laws at the sites
`i ∈ C ⊆ S` whose block configuration lies in `A`. If the sites of `C` make up at least the
proportion `r` of `S ∩ D`, then the average relative entropy over `S ∩ D` is at least `r * t` times
the proportion of the sites of `C ∩ D` whose block configuration lies in `A`. -/
private theorem mul_frequency_le_average {β : Type*} (nb : I → β → I) (hCS : C ⊆ S)
    {D : Finset I} {r t : ℝ} (ht : 0 ≤ t)
    (hr : r * #{i ∈ D | i ∈ S} ≤ #{i ∈ D | i ∈ C}) {A : Set (β → E)} [DecidablePred (· ∈ A)]
    {ω : I → E} {g : I → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ i ∈ C, (fun k ↦ ω (nb i k)) ∈ A → t ≤ g i) :
    r * t * ((#{i ∈ D | i ∈ C} : ℝ)⁻¹ * #{i ∈ D | i ∈ C ∧ (fun k ↦ ω (nb i k)) ∈ A}) ≤
      (#{i ∈ D | i ∈ S} : ℝ)⁻¹ * ∑ i ∈ D with i ∈ S, g i := by
  set N : ℝ := (#{i ∈ D | i ∈ S} : ℝ)
  set N₁ : ℝ := (#{i ∈ D | i ∈ C} : ℝ)
  set NA : ℝ := (#{i ∈ D | i ∈ C ∧ (fun k ↦ ω (nb i k)) ∈ A} : ℝ)
  have hsum : t * NA ≤ ∑ i ∈ D with i ∈ S, g i := by
    calc t * NA = ∑ i ∈ D with i ∈ C ∧ (fun k ↦ ω (nb i k)) ∈ A, t := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ D with i ∈ C ∧ (fun k ↦ ω (nb i k)) ∈ A, g i :=
          Finset.sum_le_sum fun i hi ↦
            hg i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.monotone_filter_right D fun _ _ h ↦ hCS h.1) fun i _ _ ↦ hg0 i
  have hfreq : r * (N₁⁻¹ * NA) ≤ N⁻¹ * NA := by
    have hN₁ : 0 ≤ N₁ := Nat.cast_nonneg _
    rcases hN₁.eq_or_lt' with h0 | h0
    · rw [h0, inv_zero, zero_mul, mul_zero]
      positivity
    · have hN : 0 < N := h0.trans_le <| Nat.cast_le.2 <|
        Finset.card_le_card (Finset.monotone_filter_right D fun _ _ h ↦ hCS h)
      rw [← mul_assoc]
      gcongr
      rwa [← div_eq_mul_inv, div_le_iff₀ h0, inv_mul_eq_div, le_div_iff₀ hN]
  calc r * t * (N₁⁻¹ * NA) = t * (r * (N₁⁻¹ * NA)) := by ring
    _ ≤ t * (N⁻¹ * NA) := by gcongr
    _ = N⁻¹ * (t * NA) := by ring
    _ ≤ _ := by gcongr

/-- **Asymptotic separation of the contrasts.** Suppose that the relative entropies of the
single-site laws of `Φ` and `Ψ` at the sites of `C` are bounded below by a function `m` of the block
configuration that is not almost everywhere zero. Then there is `k > 0` such that under a finite
Gibbs measure of `Φ`, the average over `S ∩ D_n` of the logarithmic ratios of the single-site
densities of `Φ` and `Ψ` is larger than `k - ε` off a set whose measure tends to zero, for every
`ε > 0`. -/
private theorem exists_pos_tendsto_measure_average_log_sub_log_le [SigmaFinite ρ] [NeZero ρ]
    (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E] (hΦ : Φ.IsAdmissible ρ)
    (hΨ : Ψ.IsAdmissible ρ)
    (hΦG : Φ.IsNearestNeighbour G) (hΨG : Ψ.IsNearestNeighbour G) {κ : Type*} [Finite κ]
    (col : I → κ) (hcol : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → col i ≠ col j) {c M : ℝ} (hc : 0 < c)
    (hΦb : ∀ i ∈ S, ∀ ω y, Φ.singleSiteDensity ρ i ω y ∈ Icc c M)
    (hΨb : ∀ i ∈ S, ∀ ω y, Ψ.singleSiteDensity ρ i ω y ∈ Icc c M)
    {β : Type*} [Fintype β] (nb : I → β → I) (hCS : C ⊆ S)
    (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop) {r : ℝ} (hr : 0 < r)
    (hdens : ∀ᶠ n in l, r * #{i ∈ D n | i ∈ S} ≤ #{i ∈ D n | i ∈ C})
    {μ : Measure (⊤ : Subshift Γ I E)} [IsFiniteMeasure μ]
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
  obtain ⟨A, hA, hA0, hAtop, t, ht, htm⟩ := exists_measurableSet_forall_le_of_lintegral_ne_zero hm0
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
    · filter_upwards [hm i hi] with ω hω _ hωA
      exact (ENNReal.toReal_mono (klDiv_singleSiteLaw_ne_top hc (hΦb i (hCS hi) _)
        (hΨb i (hCS hi) _)) ((htm _ hωA).trans hω)).trans' (by simp)
    · exact ae_of_all _ fun ω h ↦ absurd h hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hfreq.add havg) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hdens] with n hn
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hle] with ω hω hωk
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, Pi.zero_apply, sub_zero,
    Real.norm_eq_abs, Finset.sum_sub_distrib, mul_sub] at hωk hnot
  have hkl := mul_frequency_le_average (nb := nb) hCS t.coe_nonneg hn
    (fun i ↦ ENNReal.toReal_nonneg) hω
  have hfr := mul_lt_mul_of_pos_left hnot.1 hrt
  have hε' : r * t * (ε / (2 * (r * t))) = ε / 2 := by field_simp
  rw [mul_sub, hε'] at hfr
  linarith [(abs_lt.1 hnot.2).1]

/-! ### Consistency -/

variable {P : Type*} [PseudoMetricSpace P] {Φ : P → Potential I E} {Θ : Set P} {θ₀ : P}

omit [Countable I] [PseudoMetricSpace P] in
/-- If the single-site densities at the sites of `S` for the parameters `α` and `α'` are at least
`c` and differ by at most `c * δ`, then the normalised coding log-likelihoods of `α` and `α'`
differ by at most `δ`. -/
private theorem abs_inv_mul_codingLogLik_sub_le {D : Finset I} {α α' : P} {ω : I → E} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 ≤ δ) (hα : ∀ i ∈ S, ∀ y, c ≤ (Φ α).singleSiteDensity ρ i ω y)
    (hα' : ∀ i ∈ S, ∀ y, c ≤ (Φ α').singleSiteDensity ρ i ω y)
    (h : ∀ i ∈ S, ∀ y,
      |(Φ α).singleSiteDensity ρ i ω y - (Φ α').singleSiteDensity ρ i ω y| ≤ c * δ) :
    |(#{i ∈ D | i ∈ S} : ℝ)⁻¹ * codingLogLik Φ ρ S D α ω -
      (#{i ∈ D | i ∈ S} : ℝ)⁻¹ * codingLogLik Φ ρ S D α' ω| ≤ δ := by
  have hsum : |codingLogLik Φ ρ S D α ω - codingLogLik Φ ρ S D α' ω| ≤ #{i ∈ D | i ∈ S} * δ := by
    rw [codingLogLik_def, codingLogLik_def, ← Finset.sum_sub_distrib, ← nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_)
    have hi := (Finset.mem_filter.1 hi).2
    exact le_of_mul_le_mul_left ((Real.mul_abs_log_sub_log_le (hα i hi _) (hα' i hi _)).trans
      (h i hi _)) hc
  rw [← mul_sub, abs_mul, abs_inv, Nat.abs_cast]
  exact inv_mul_le_of_le_mul₀ (Nat.cast_nonneg _) hδ hsum

variable [SigmaFinite ρ] [NeZero ρ] (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- **Consistency on a properly coloured set of sites.** Let `Φ θ`, `θ ∈ Θ`, be admissible
nearest-neighbour potentials with `Θ` compact, let `S` be a set of sites properly coloured by the
finitely many colours of `col`, with `#(S ∩ D_n) → ∞`, and let the sites `i` of a subset `C` of
`S`, which has at least the share `r > 0` in `S ∩ D_n`, have pairwise disjoint finite blocks
`nb i`. Assume that

* the single-site densities at the sites of `S` lie in `[c, M]`, with `c > 0`, and are uniformly
  continuous in the parameter;
* the Gibbs distributions of `Φ θ₀` in the blocks give every measurable set `A` of block
  configurations at least `b ρ^β(A)`, with `b > 0`, for `μ`-almost every boundary condition;
* the relative entropy of the single-site laws at `i ∈ C` for `θ₀` and `α` is almost everywhere at
  least the function `m α` of the block configuration, whose lower integral vanishes only
  if `α = θ₀`.

Let `μ` be a finite Gibbs measure of `Φ θ₀`. Then all random parameters `θhat n` in `Θ` whose log
likelihood `∑_{i ∈ S ∩ D_n} log π_i(ω_i | ω; θ)` is at least that of `θ₀`, in particular its
maximizers over `Θ`, tend to `θ₀` in `μ`-measure. No measurability of `θhat n` is assumed. -/
theorem tendstoInMeasure_of_codingLogLik_le (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ)
    (hadm : ∀ θ ∈ Θ, (Φ θ).IsAdmissible ρ) (hnn : ∀ θ ∈ Θ, (Φ θ).IsNearestNeighbour G)
    {κ : Type*} [Finite κ] (col : I → κ) (hcol : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → col i ≠ col j)
    {β : Type*} [Fintype β] (nb : I → β → I) (hCS : C ⊆ S)
    (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop) {r : ℝ} (hr : 0 < r)
    (hdens : ∀ᶠ n in l, r * #{i ∈ D n | i ∈ S} ≤ #{i ∈ D n | i ∈ C})
    {c M : ℝ} (hc : 0 < c)
    (hbdd : ∀ α ∈ Θ, ∀ i ∈ S, ∀ ω y, (Φ α).singleSiteDensity ρ i ω y ∈ Icc c M)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ α ∈ Θ, ∀ α' ∈ Θ, dist α α' < δ → ∀ i ∈ S, ∀ ω y,
      |(Φ α).singleSiteDensity ρ i ω y - (Φ α').singleSiteDensity ρ i ω y| ≤ ε)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsFiniteMeasure μ]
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
      (hnn α hα) col hcol hc (hbdd θ₀ hθ₀) (hbdd α hα) nb hCS hnb hD hr hdens hμ hb hblock (hm α hα)
      fun h ↦ hne (hm0 α hα h)
  choose! K hK0 hK using hsep
  -- the contrast is minus the normalised coding log-likelihood
  refine tendstoInMeasure_of_isMinContrast hΘ
    (fun n α ω ↦ -((#{i ∈ D n | i ∈ S} : ℝ)⁻¹ * codingLogLik Φ ρ S (D n) α ω.val)) K hK0
    (fun α hα hne ε hε ↦ ?_) (fun δ hδ ↦ ?_) θhat fun n ↦ (hmax n).mono fun ω hω ↦
      ⟨hω.1, neg_le_neg (mul_le_mul_of_nonneg_left hω.2 (by positivity))⟩
  · refine (hK α hα hne ε hε).congr fun n ↦ ?_
    simp only [neg_sub_neg, ← mul_sub, codingLogLik_def, ← Finset.sum_sub_distrib]
  · -- the modulus of continuity is eventually smaller than `δ` everywhere
    obtain ⟨η, hη, h⟩ := hcont (c * (δ / 2)) (by positivity)
    refine ⟨η, hη, tendsto_const_nhds.congr fun n ↦ (measure_mono_null ?_ measure_empty).symm⟩
    rintro ω ⟨α, hα, α', hα', hdist, hle⟩
    rw [neg_sub_neg, abs_sub_comm] at hle
    exact absurd (hle.trans (abs_inv_mul_codingLogLik_sub_le hc (half_pos hδ).le
      (fun i hi y ↦ (hbdd α hα i hi _ y).1) (fun i hi y ↦ (hbdd α' hα' i hi _ y).1)
      fun i hi y ↦ h α hα α' hα' hdist i hi _ y)) (half_lt_self hδ).not_ge

/-- **Consistency of the coding estimator.** Let `Φ θ`, `θ ∈ Θ`, be admissible nearest-neighbour
potentials with `Θ` compact, let `S` be a coding set (an independent set of the graph) with
`#(S ∩ D_n) → ∞`, and let the sites of a subset `C` of `S` with a positive share in `S ∩ D_n` have
pairwise disjoint finite blocks. Under the assumptions on the single-site densities, the block
configurations and identifiability of `TauCeti.Potential.tendstoInMeasure_of_codingLogLik_le`,
random parameters in `Θ` whose coding log-likelihood over `S ∩ D_n` is at least that of `θ₀`, in
particular its maximizers over `Θ`, tend to `θ₀` in measure under every finite Gibbs measure
of `Φ θ₀`. -/
theorem tendstoInMeasure_codingEstimator (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ)
    (hadm : ∀ θ ∈ Θ, (Φ θ).IsAdmissible ρ) (hnn : ∀ θ ∈ Θ, (Φ θ).IsNearestNeighbour G)
    (hS : G.IsIndepSet S) {β : Type*} [Fintype β] (nb : I → β → I) (hCS : C ⊆ S)
    (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ S}) l atTop) {r : ℝ} (hr : 0 < r)
    (hdens : ∀ᶠ n in l, r * #{i ∈ D n | i ∈ S} ≤ #{i ∈ D n | i ∈ C})
    {c M : ℝ} (hc : 0 < c)
    (hbdd : ∀ α ∈ Θ, ∀ i ∈ S, ∀ ω y, (Φ α).singleSiteDensity ρ i ω y ∈ Icc c M)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ α ∈ Θ, ∀ α' ∈ Θ, dist α α' < δ → ∀ i ∈ S, ∀ ω y,
      |(Φ α).singleSiteDensity ρ i ω y - (Φ α').singleSiteDensity ρ i ω y| ≤ ε)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsFiniteMeasure μ]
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
  tendstoInMeasure_of_codingLogLik_le Γ hΘ hθ₀ hadm hnn (fun _ ↦ ())
    (fun _ hi _ hj hij ↦ absurd hij (hS hi hj hij.ne)) nb hCS hnb hD hr hdens hc hbdd hcont hμ hb
    hblock m hm hm0 hmax

/-- **Consistency of the maximum pseudolikelihood estimator.** Let `Φ θ`, `θ ∈ Θ`, be admissible
nearest-neighbour potentials with `Θ` compact, for a graph that has a proper colouring with finitely
many colours, and let `#D_n → ∞`. Let the sites `i` of a set `C` with at least the share `r > 0` in
`D_n` have pairwise disjoint finite blocks, enumerated without repetition by `nb i`. Assume that the
single-site densities at all sites lie in `[c, M]`, with `c > 0`, and are uniformly continuous in
the parameter, and that the relative entropy of the single-site laws at `i ∈ C` for `θ₀` and `α` is
almost everywhere at least the function `m α` of the block configuration, whose lower integral
vanishes only if `α = θ₀`. Then random parameters in `Θ` whose pseudolikelihood over `D_n` is
at least that of `θ₀`, in particular its maximizers over `Θ`, tend to `θ₀` in measure under every
finite Gibbs measure of `Φ θ₀`. -/
theorem tendstoInMeasure_pseudoLikelihoodEstimator (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ)
    (hadm : ∀ θ ∈ Θ, (Φ θ).IsAdmissible ρ) (hnn : ∀ θ ∈ Θ, (Φ θ).IsNearestNeighbour G)
    {κ : Type*} [Finite κ] (col : G.Coloring κ) {β : Type*} [Fintype β] (nb : I → β → I)
    (hinj : ∀ i ∈ C, Injective (nb i)) (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    {ι : Type*} {l : Filter ι} {D : ι → Finset I} (hD : Tendsto (fun n ↦ #(D n)) l atTop)
    {r : ℝ} (hr : 0 < r) (hdens : ∀ᶠ n in l, r * #(D n) ≤ #{i ∈ D n | i ∈ C})
    {c M : ℝ} (hc : 0 < c)
    (hbdd : ∀ α ∈ Θ, ∀ i ω y, (Φ α).singleSiteDensity ρ i ω y ∈ Icc c M)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ α ∈ Θ, ∀ α' ∈ Θ, dist α α' < δ → ∀ i ω y,
      |(Φ α).singleSiteDensity ρ i ω y - (Φ α').singleSiteDensity ρ i ω y| ≤ ε)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ (hadm θ₀ hθ₀)).IsGibbs μ)
    (m : P → (β → E) → ℝ≥0∞) (hm : ∀ α ∈ Θ, ∀ i ∈ C, ∀ᵐ ω ∂μ, m α (fun k ↦ ω.val (nb i k)) ≤
      klDiv ((Φ θ₀).singleSiteLaw ρ i ω.val) ((Φ α).singleSiteLaw ρ i ω.val))
    (hm0 : ∀ α ∈ Θ, ∫⁻ z, m α z ∂Measure.pi (fun _ : β ↦ ρ) = 0 → α = θ₀)
    {θhat : ι → (⊤ : Subshift Γ I E) → P}
    (hmax : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ ∧
      pseudoLogLik Φ ρ (D n) θ₀ ω.val ≤ pseudoLogLik Φ ρ (D n) (θhat n ω) ω.val) :
    TendstoInMeasure μ θhat l fun _ ↦ θ₀ := by
  -- the lower bound for the single-site densities at every site gives one for the blocks
  have hlaw (i : I) (ω : I → E) : ENNReal.ofReal c • ρ ≤ (Φ θ₀).singleSiteLaw ρ i ω := by
    rw [singleSiteLaw_def, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun y ↦ ENNReal.ofReal_le_ofReal (hbdd θ₀ hθ₀ i ω y).1)
  refine tendstoInMeasure_of_codingLogLik_le (S := univ) Γ hΘ hθ₀ hadm hnn col
    (fun _ _ _ _ hij ↦ col.valid hij) nb (subset_univ C) hnb (by simpa using hD) hr
    (by simpa using hdens) hc (fun α hα i _ ↦ hbdd α hα i)
    (fun ε hε ↦ (hcont ε hε).imp fun δ h ↦ ⟨h.1, fun α hα α' hα' hd i _ ↦ h.2 α hα α' hα' hd i⟩)
    hμ (pow_pos hc (Fintype.card β)) (fun A _ i hi ↦ ae_of_all _ fun ω ↦ ?_) m hm hm0
    (by simpa only [codingLogLik_univ] using hmax)
  rw [ENNReal.ofReal_pow hc.le]
  exact pow_card_mul_pi_le_gibbsDistributionWith_image (hadm θ₀ hθ₀) (hinj i hi)
    (fun k ↦ hlaw (nb i k)) ω.val A

end TauCeti.Potential
