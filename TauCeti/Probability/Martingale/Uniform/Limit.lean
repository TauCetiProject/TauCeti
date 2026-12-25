/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.TendstoUcp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Martingale.Uniform.Approximation
import TauCeti.Probability.Process.UniformLimit
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

/-!
# Limits of martingales with regular paths

Let `M n` be martingales with values in a Banach space which are Cauchy in `Lᵖ` at each time, for
`1 ≤ p ≤ ∞`. If their paths are almost surely right-continuous, there is one martingale `Y`, also
with almost surely right-continuous paths, to which they converge in `Lᵖ` at each time, uniformly in
probability on every interval `(-∞, T]`, and, along a subsequence, uniformly on every `(-∞, T]`
outside a single null set
(`exists_isRightContinuous_martingale_of_cauchySeq_Lp`). If the paths of the `M n` are almost
surely càdlàg, so are those of `Y` (`exists_isCadlag_martingale_of_cauchySeq_Lp`).

The time index is any linear order whose order topology is second countable, so discrete time,
`ℝ≥0`, intervals of `ℝ` and finite chains are covered by one statement. The filtration is arbitrary:
it need not be complete or right-continuous, and `Y` is adapted to it. The exceptional null set is
common to all times, but on it the paths of `Y` need not be regular.

This is the completeness statement behind stochastic integrals defined as limits of elementary
integrals. The proof combines fixed-time `Lᵖ` completion, Doob's weak maximal inequality along a
fast subsequence, and the selection of an adapted limit under summable uniform errors.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second
  edition, Springer, 1991, §3.2.B.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ENNReal NNReal

namespace MeasureTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} {M : ℕ → ι → Ω → E}

/-- Martingales with almost surely right-continuous paths whose values are Cauchy in `Lᵖ` at each
time, `1 ≤ p ≤ ∞`, have a martingale limit with almost surely right-continuous paths: convergence
holds in `Lᵖ` at each time and uniformly on compacts in probability, that is, uniformly in outer
probability on each interval `(-∞, T]` (`TauCeti.TendstoUcp`), and one subsequence converges
uniformly on every `(-∞, T]` outside a single null set. The filtration need not be complete or
right-continuous. -/
theorem exists_isRightContinuous_martingale_of_cauchySeq_Lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hM : ∀ n, Martingale (M n) ℱ μ)
    (hc : ∀ n, ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ M n t ω))
    (hmem : ∀ n t, MemLp (M n t) p μ)
    (hcau : ∀ t, CauchySeq (fun n ↦ (hmem n t).toLp (M n t))) :
    ∃ Y : ι → Ω → E, Martingale Y ℱ μ ∧ (∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ Y t ω)) ∧
      (∀ t, MemLp (Y t) p μ ∧ Tendsto (fun n ↦ eLpNorm (M n t - Y t) p μ) atTop (𝓝 0)) ∧
      TauCeti.TendstoUcp μ M Y ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∀ T,
        TendstoUniformlyOn (fun n t ↦ M (φ n) t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨M 0, hM 0, hc 0, isEmptyElim, TauCeti.tendstoUcp_iff.2 isEmptyElim, id, strictMono_id,
      Eventually.of_forall fun _ ↦ isEmptyElim⟩
  -- First construct the fixed-time limit, then extract summably small path increments.
  obtain ⟨Z, hZ, hZlim⟩ := exists_martingale_of_cauchySeq_Lp hM hmem hcau
  have hL1 (t : ι) : Tendsto (fun n ↦ eLpNorm (M n t - Z t) 1 μ) atTop (𝓝 0) :=
    TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp.out (hZlim t).2
  have hcau₁ (t : ι) : CauchySeq (fun n ↦ ((hM n).integrable t).toL1 (M n t)) := by
    apply Tendsto.cauchySeq (x := (hZ.integrable t).toL1 (Z t))
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
      (fun n ↦ memLp_one_iff_integrable.mpr ((hM n).integrable t)) _
      (memLp_one_iff_integrable.mpr (hZ.integrable t))).2 (hL1 t)
  obtain ⟨S, hSmono, hS⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  obtain ⟨φ, hφ, -, hsum⟩ :=
    exists_strictMono_summable_uniform_errors hM hSmono
      (fun n _ ↦ (hc n).mono fun ω hω t _ ↦ hω t) fun k ↦ hcau₁ (S k)
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hmeasure (t : ι) : TendstoInMeasure μ (fun n ↦ M (φ n) t) atTop (Z t) :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hL1 t)).comp hφ.tendsto_atTop
  -- Select on the raw filtration an adapted version of the limit with uniform convergence.
  obtain ⟨Y, hY, hYZ, hYlim⟩ :=
    TauCeti.Probability.exists_stronglyAdapted_version_of_summable
      (fun n ↦ (hM (φ n)).stronglyAdapted) hgeom
      (fun t ↦ by
        obtain ⟨k, hk⟩ := (hS.eventually_ge_atTop t).exists
        simpa only [dist_eq_norm] using (hsum t k hk).ne) hmeasure
  have hYm : Martingale Y ℱ μ := hZ.congr hY fun t ↦ (hYZ t).symm
  have heq (q : ℝ≥0∞) (n : ℕ) (t : ι) : eLpNorm (M n t - Y t) q μ = eLpNorm (M n t - Z t) q μ :=
    eLpNorm_congr_ae (EventuallyEq.rfl.sub (hYZ t))
  have hYc : ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ Y t ω) := by
    filter_upwards [hYlim, ae_all_iff.2 hc] with ω hω hcω
    exact (TauCeti.tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic hω).isRightContinuous
      (Frequently.of_forall fun n ↦ hcω (φ n))
  refine ⟨Y, hYm, hYc, fun t ↦ ⟨(hZlim t).1.ae_eq (hYZ t).symm, ?_⟩,
    TauCeti.tendstoUcp_iff_tendsto_measure_exists_lt_norm.2 fun T ε hε ↦ ?_, φ, hφ, hYlim⟩
  · simpa only [heq] using (hZlim t).2
  · lift ε to ℝ≥0 using hε.le
    exact hYm.tendsto_measure_exists_le_norm_sub_lt hM (hYc.mono fun ω hω t _ ↦ hω t)
      (fun n ↦ (hc n).mono fun ω hω t _ ↦ hω t) (by simpa only [heq] using hL1 T) hε

/-- **Limits of càdlàg martingales.** Martingales with almost surely càdlàg paths whose values are
Cauchy in `Lᵖ` at each time, `1 ≤ p ≤ ∞`, have a martingale limit with almost surely càdlàg paths:
convergence holds in `Lᵖ` at each time and uniformly on compacts in probability
(`TauCeti.TendstoUcp`), and one subsequence converges uniformly on every `(-∞, T]` outside a single
null set. The filtration need not be complete or right-continuous. -/
theorem exists_isCadlag_martingale_of_cauchySeq_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hM : ∀ n, Martingale (M n) ℱ μ)
    (hc : ∀ n, ∀ᵐ ω ∂μ, IsCadlag (fun t ↦ M n t ω))
    (hmem : ∀ n t, MemLp (M n t) p μ)
    (hcau : ∀ t, CauchySeq (fun n ↦ (hmem n t).toLp (M n t))) :
    ∃ Y : ι → Ω → E, Martingale Y ℱ μ ∧ (∀ᵐ ω ∂μ, IsCadlag (fun t ↦ Y t ω)) ∧
      (∀ t, MemLp (Y t) p μ ∧ Tendsto (fun n ↦ eLpNorm (M n t - Y t) p μ) atTop (𝓝 0)) ∧
      TauCeti.TendstoUcp μ M Y ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∀ T,
        TendstoUniformlyOn (fun n t ↦ M (φ n) t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  obtain ⟨Y, hY, -, hlim, hunif, φ, hφ, hpath⟩ :=
    exists_isRightContinuous_martingale_of_cauchySeq_Lp hM
      (fun n ↦ (hc n).mono fun _ hω ↦ hω.isRightContinuous) hmem hcau
  refine ⟨Y, hY, ?_, hlim, hunif, φ, hφ, hpath⟩
  filter_upwards [hpath, ae_all_iff.2 hc] with ω hω hcω
  exact (TauCeti.tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic hω).isCadlag
    (Frequently.of_forall fun n ↦ hcω (φ n))

end MeasureTheory
