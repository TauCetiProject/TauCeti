/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Martingale.UniformLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

/-!
# Continuous martingale completion on raw filtrations

Continuous martingale approximants which are Cauchy in Lᵖ at each date, for
`1 ≤ p ≤ ∞`, admit a predictable continuous martingale limit. Convergence is in Lᵖ
at each date and uniformly in probability on each finite horizon. A single
subsequence converges almost surely uniformly on every finite horizon. Continuity always
means continuity outside one common null set; the selected process need not be continuous
on exceptional paths.

The limit is that of `exists_martingale_tendstoUniformlyOn_of_cauchySeq_Lp`, which holds for
right-continuous paths on a general time index; for continuous paths and time `ℝ≥0` it has a
predictable version. In particular, this supplies the continuous-process completion
step for elementary stochastic integrals without assuming usual filtration conditions
or identifying separate-time versions with indistinguishable processes.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second
  edition, Springer, 1991, §3.2.B.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ENNReal NNReal

namespace MeasureTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ]

variable {ℱ : Filtration ℝ≥0 mΩ} {M : ℕ → ℝ≥0 → Ω → E}

/-- Continuous martingales with fixed-time Lᵖ-Cauchy values have a predictable martingale
limit with almost surely continuous paths, fixed-time Lᵖ convergence, and uniform
convergence in outer probability on each finite horizon. One subsequence
converges uniformly on every finite horizon outside a single null set. This includes
`p = 1` and `p = ∞`, and requires neither completeness nor right continuity of the filtration. -/
theorem exists_continuous_martingale_of_cauchySeq_Lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hM : ∀ n, Martingale (M n) ℱ μ)
    (hc : ∀ n, ∀ᵐ ω ∂μ, Continuous (fun t ↦ M n t ω))
    (hmem : ∀ n t, MemLp (M n t) p μ)
    (hcau : ∀ t, CauchySeq (fun n ↦ (hmem n t).toLp (M n t))) :
    ∃ Y : ℝ≥0 → Ω → E, Martingale Y ℱ μ ∧ IsStronglyPredictable ℱ Y ∧
      (∀ t, MemLp (Y t) p μ ∧
        Tendsto (fun n ↦ eLpNorm (M n t - Y t) p μ) atTop (𝓝 0)) ∧
      (∀ (T : ℝ≥0) (ε : ℝ≥0), 0 < ε →
        Tendsto (fun n ↦ μ {ω | ∃ t ≤ T, (ε : ℝ) < ‖M n t ω - Y t ω‖}) atTop (𝓝 0)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ,
        Continuous (fun t ↦ Y t ω) ∧ ∀ T : ℝ≥0,
          TendstoUniformlyOn (fun n t ↦ M (φ n) t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  obtain ⟨U, hU, -, hUlim, hUunif, φ, hφ, hUpath⟩ :=
    exists_martingale_tendstoUniformlyOn_of_cauchySeq_Lp hM
      (fun n ↦ (hc n).mono fun _ hω ↦ hω.isRightContinuous) hmem hcau
  have hUc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ U t ω) := by
    filter_upwards [hUpath, ae_all_iff.2 hc] with ω hω hcω
    exact (TauCeti.tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic hω).continuous
      (Frequently.of_forall fun n ↦ hcω (φ n))
  -- Replace the limit by a predictable version, on the raw filtration.
  obtain ⟨Y, hY, hYU⟩ :=
    hU.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hUc.mono fun _ hω ↦ hω.isLeftContinuous)
  have hYt (t : ℝ≥0) : U t =ᵐ[μ] Y t := (hYU.ae_eq_eval t).symm
  refine ⟨Y, hU.congr hY.isStronglyProgressive.stronglyAdapted hYt, hY, fun t ↦ ?_, fun T ε hε ↦ ?_,
    φ, hφ, ?_⟩
  · refine ⟨(hUlim t).1.ae_eq (hYt t), (hUlim t).2.congr fun n ↦ ?_⟩
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (hYt t))
  · refine (hUunif T ε hε).congr fun n ↦ measure_congr ?_
    filter_upwards [hYU] with ω hω
    simp only [hω]
  · filter_upwards [hYU, hUc, hUpath] with ω hω hcω hpath
    simpa only [hω] using And.intro hcω hpath

end MeasureTheory
