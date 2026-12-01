/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Probability.BrownianMotion.Integral.Stopping
import TauCeti.Probability.Finance.SimpleStrategy.Stopping
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Instances.ENNReal

/-!
# Optional stopping and stochastic-interval restriction for the Brownian Itô integral

For any continuous Itô integral `I` of `H` against a filtered pre-Brownian motion `W` on a raw
filtration, stopping `I` at a stopping time `σ` gives a continuous Itô integral of
`H · 1_{[0, σ]}` (`TauCeti.Probability.IsItoIntegral.stoppedProcess`), without path continuity of
`W` or moment bounds. As a consequence, `stoppedProcess I σ` is indistinguishable from any Itô
integral of `H · 1_{[0, σ]}` (`TauCeti.Probability.IsItoIntegral.stoppedProcess_indist`), and for
stopping times `σ ≤ τ`, `stoppedProcess I τ - stoppedProcess I σ` is an Itô integral of
`H · 1_{(σ, τ]}` (`TauCeti.Probability.IsItoIntegral.ite_Ioc`), with general `(σ, τ]` restriction
(`ite_Ioc_inf`), concatenation (`ite_le`, `ite_Ioc_add`), predictable `ℱ s`-multipliers
(`ite_Ioc_mul`), and local congruence (`stoppedProcess_indist_of_ae_eq`). Under a finite measure,
agreement of the stopped slices along measurable random times tending almost surely to `⊤` with
Itô integrals of eventually-equal integrands suffices to identify the Itô integral, without
requiring monotonicity or the stopping-time property
(`TauCeti.Probability.IsItoIntegral.of_stoppedProcess`).

## Main results

* `TauCeti.Probability.IsItoIntegral.stoppedProcess`,
  `TauCeti.Probability.IsItoIntegral.stoppedProcess_indist`: stopping a continuous Itô integral at a
  stopping time `σ` integrates `H · 1_{[0, σ]}`.
* `TauCeti.Probability.IsItoIntegral.ite_Ioc`, `ite_Ioc_inf`: restricting an integrand to
  `(σ, τ]` integrates to `stoppedProcess I τ - stoppedProcess I σ` (for `σ ≤ τ`) or
  `stoppedProcess I τ - stoppedProcess I (σ ⊓ τ)` (in general).
* `TauCeti.Probability.IsItoIntegral.ite_le`, `ite_Ioc_add`, `ite_Ioc_mul`,
  `stoppedProcess_indist_of_ae_eq`: concatenation at a stopping time or adjacent intervals,
  predictable `ℱ s`-multiplier on `(s, τ]`, and local congruence.
* `TauCeti.Probability.IsItoIntegral.of_stoppedProcess`: stability of `IsItoIntegral` under
  localization by measurable random times tending almost surely to `⊤`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W H K I J : ℝ≥0 → Ω → ℝ}

namespace IsItoIntegral

section

variable {σ : Ω → WithTop ℝ≥0}

private theorem tendstoInMeasure_stoppedProcess_simpleGains_dyadicCeilTime
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {T : ℝ≥0} (k : ℕ)
    {n : ℕ → ℕ} {τ₀ : ℕ → ℕ → ℝ≥0} {a : ℕ → ℕ → Ω → ℝ}
    (hτ₀ : ∀ m, MonotoneOn (τ₀ m) (Iic (n m)))
    (ha : ∀ m i, i < n m → StronglyMeasurable[ℱ (τ₀ m i)] (a m i))
    (henergy : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun m ↦ P {ω | ε ≤
      ∫⁻ s, ‖Finance.simpleHolding (τ₀ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2
        ∂timeMeasure T}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ↦ MeasureTheory.stoppedProcess (Finance.simpleGains (τ₀ m) (n m) (a m) W)
        (fun ω ↦ dyadicCeilTime k (σ ω)) T)
      atTop (MeasureTheory.stoppedProcess I (fun ω ↦ dyadicCeilTime k (σ ω)) T) := by
  let hfin := finite_range_untopA_min_dyadicCeilTime σ k T
  let S : Finset ℝ≥0 := hfin.toFinset
  have hsT {s : ℝ≥0} (hs : s ∈ S) : s ≤ T := by
    obtain ⟨ω, rfl⟩ := hfin.mem_toFinset.mp hs
    exact WithTop.untopA_le (min_le_left _ _)
  have hrange (ω : Ω) : (min (T : WithTop ℝ≥0) (dyadicCeilTime k (σ ω))).untopA ∈ S :=
    hfin.mem_toFinset.mpr ⟨ω, rfl⟩
  have hgains_s {s : ℝ≥0} (hs : s ∈ S) :
      TendstoInMeasure P (fun m ↦ Finance.simpleGains (τ₀ m) (n m) (a m) W s) atTop (I s) :=
    hI.tendstoInMeasure_simpleGains hW hτ₀ ha fun ε hε ↦
      MeasureTheory.tendsto_measure_lintegral_mono (timeMeasure_mono (hsT hs)) henergy hε
  exact fun ε hε ↦ tendsto_measure_of_subset_biUnion_finset S (fun s hs ↦ hgains_s hs ε hε)
    (Eventually.of_forall fun m ω hω ↦ by
      let s := (min (T : WithTop ℝ≥0) (dyadicCeilTime k (σ ω))).untopA
      have hs : s ∈ S := hrange ω
      dsimp only at hω
      rw [Set.mem_ofPred_eq, MeasureTheory.stoppedProcess_apply,
        MeasureTheory.stoppedProcess_apply] at hω
      exact mem_biUnion hs hω)

private theorem tendstoInMeasure_stoppedProcess_diag
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hσ : IsStoppingTime ℱ σ) (hI : IsItoIntegral ℱ P W H I) {T : ℝ≥0}
    {N : ℕ → ℕ} {γ : ℕ → ℕ → ℝ≥0} {c : ℕ → ℕ → Ω → ℝ}
    {n : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0} {a : ℕ → ℕ → Ω → ℝ} {m : ℕ → ℕ}
    (hstep : ∀ k, TendstoInMeasure P
      (fun j ↦ MeasureTheory.stoppedProcess (Finance.simpleGains (τ j) (n j) (a j) W)
        (fun ω ↦ dyadicCeilTime k (σ ω)) T)
      atTop (MeasureTheory.stoppedProcess I (fun ω ↦ dyadicCeilTime k (σ ω)) T))
    (hτ : ∀ j, MonotoneOn (τ j) (Iic (n j)))
    (ha : ∀ j i, i < n j → StronglyMeasurable[ℱ (τ j i)] (a j i))
    (hgains_eq : ∀ k ω, Finance.simpleGains (γ k) (N k) (c k) W T ω =
      MeasureTheory.stoppedProcess (Finance.simpleGains (τ (m k)) (n (m k)) (a (m k)) W)
        (fun ω ↦ dyadicCeilTime k (σ ω)) T ω)
    (hm_gain : ∀ k : ℕ, P {ω | ((k : ℝ≥0∞) + 1)⁻¹ ≤ edist
      (MeasureTheory.stoppedProcess (Finance.simpleGains (τ (m k)) (n (m k)) (a (m k)) W)
        (fun ω ↦ dyadicCeilTime k (σ ω)) T ω)
      (MeasureTheory.stoppedProcess I (fun ω ↦ dyadicCeilTime k (σ ω)) T ω)} <
        ((k : ℝ≥0∞) + 1)⁻¹) :
    TendstoInMeasure P (fun k ↦ Finance.simpleGains (γ k) (N k) (c k) W T) atTop
      (MeasureTheory.stoppedProcess I σ T) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hI_lim : TendstoInMeasure P
      (fun k ↦ MeasureTheory.stoppedProcess I (fun ω ↦ dyadicCeilTime k (σ ω)) T)
      atTop (MeasureTheory.stoppedProcess I σ T) :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (hstep k).aestronglyMeasurable fun j ↦
      (((Finance.stronglyAdapted_simpleGains (hτ j) (ha j) hW.adapted.stronglyAdapted)
        |>.stoppedProcess_of_countable_range (hσ.dyadicCeilTime k)
          (countable_range_dyadicCeilTime σ k) T).mono (ℱ.le T)).aestronglyMeasurable)
      (hI.ae_continuous.mono fun ω hω ↦
        tendsto_stoppedProcess_dyadicCeilTime I σ T ω hω.continuousAt.continuousWithinAt)
  have hdiff : TendstoInMeasure P
      (fun k ω ↦ Finance.simpleGains (γ k) (N k) (c k) W T ω -
        MeasureTheory.stoppedProcess I (fun ω ↦ dyadicCeilTime k (σ ω)) T ω) atTop 0 :=
    tendstoInMeasure_of_tendsto_measure_rate_lt_edist
      (ENNReal.tendsto_inv_natCast_add_nhds_zero 1) <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_inv_natCast_add_nhds_zero 1)
        (fun _ ↦ zero_le) fun k ↦ (measure_mono fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Pi.zero_apply, hgains_eq k ω, eDist_eq_eNorm_sub,
            sub_zero] at hω ⊢
          exact hω.le).trans (hm_gain k).le
  exact (hdiff.add hI_lim).congr (fun _ ↦ .of_forall fun _ ↦ sub_add_cancel _ _)
    (.of_forall fun _ ↦ zero_add _)

private theorem tendsto_measure_lintegral_stoppedProcess_diag [IsFiniteMeasure P]
    (hH : LocallyBrownianIntegrable ℱ P H) (hσ : IsStoppingTime ℱ σ) {T : ℝ≥0}
    {N : ℕ → ℕ} {γ : ℕ → ℕ → ℝ≥0} {c : ℕ → ℕ → Ω → ℝ}
    {n : ℕ → ℕ} {τ₀ : ℕ → ℕ → ℝ≥0} {a : ℕ → ℕ → Ω → ℝ} {m : ℕ → ℕ}
    (hcm : ∀ k j, j < N k → StronglyMeasurable[ℱ (γ k j)] (c k j))
    (hhold : ∀ k, ∀ s ∈ Ioc 0 T, ∀ ω, Finance.simpleHolding (γ k) (N k) (c k) s ω =
      if (s : WithTop ℝ≥0) ≤ dyadicCeilTime k (σ ω) then
        Finance.simpleHolding (τ₀ (m k)) (n (m k)) (a (m k)) s ω else 0)
    (hm_hold : ∀ k : ℕ, P {ω | ((k : ℝ≥0∞) + 1)⁻¹ ≤ ∫⁻ s,
      ‖Finance.simpleHolding (τ₀ (m k)) (n (m k)) (a (m k)) s ω - H s ω‖ₑ ^ 2
        ∂timeMeasure T} < ((k : ℝ≥0∞) + 1)⁻¹)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ ∫⁻ s,
      ‖Finance.simpleHolding (γ k) (N k) (c k) s ω -
        if (s : WithTop ℝ≥0) ≤ σ ω then H s ω else 0‖ₑ ^ 2
      ∂timeMeasure T}) atTop (𝓝 0) := by
  have he₁ (δ : ℝ≥0∞) (hδ : 0 < δ) : Tendsto (fun k ↦ P {ω | δ ≤ ∫⁻ s,
      ‖Finance.simpleHolding (γ k) (N k) (c k) s ω -
        if (s : WithTop ℝ≥0) ≤ dyadicCeilTime k (σ ω) then H s ω else 0‖ₑ ^ 2
      ∂timeMeasure T}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_inv_natCast_add_nhds_zero 1) (.of_forall fun _ ↦ zero_le)
      (((ENNReal.tendsto_inv_natCast_add_nhds_zero 1).eventually_lt_const hδ).mono fun k hk ↦
        (measure_mono fun ω hω ↦ (hk.le.trans hω).trans <| lintegral_mono_ae
          ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ by
            rw [hhold k s hs ω]; split_ifs <;> simp)).trans (hm_hold k).le)
  simpa only [Function.comp_apply, id_eq, Pi.sub_apply, Function.uncurry_apply_pair,
      sub_add_sub_cancel] using MeasureTheory.tendsto_measure_lintegral_enorm_add_sq
    (.of_forall fun k ω ↦
      (IsStronglyPredictable.measurable_enorm_sq_path
        (H := fun s ω ↦ Finance.simpleHolding (γ k) (N k) (c k) s ω -
          if (s : WithTop ℝ≥0) ≤ dyadicCeilTime k (σ ω) then H s ω else 0)
        ((Finance.isStronglyPredictable_simpleHolding (hcm k)).sub
          (hH.ite_le (hσ.dyadicCeilTime k)).isStronglyPredictable)).aemeasurable)
    he₁ (fun _ hδ ↦ hH.tendsto_measure_lintegral_dyadicCeilTime hσ T hδ) hε

/-- **Optional stopping for the continuous Brownian Itô integral**: stopping `I` at a stopping time
`σ` yields an Itô integral of `H · 1_{[0, σ]}`, without path continuity of `W` or moment bounds. -/
theorem stoppedProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hσ : IsStoppingTime ℱ σ) (hI : IsItoIntegral ℱ P W H I) :
    IsItoIntegral ℱ P W (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0)
      (MeasureTheory.stoppedProcess I σ) where
  isStronglyPredictable := (hI.locallyBrownianIntegrable.ite_le hσ).isStronglyPredictable
  ae_continuous := hI.ae_continuous.mono fun _ hω ↦ hω.stoppedProcess
  exists_approx T := by
    let := (hW.hasLaw_eval 0).isProbabilityMeasure
    obtain ⟨n, τ₀, a, hτ₀, ha, henergy, -⟩ := hI.exists_approx T
    have hstep (k : ℕ) :=
      tendstoInMeasure_stoppedProcess_simpleGains_dyadicCeilTime (σ := σ) hW hI k hτ₀ ha henergy
    have hr (k : ℕ) : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (by simp [ENNReal.natCast_ne_top])
    choose m hm_hold hm_gain using fun k ↦
      (((henergy _ (hr k)).eventually (gt_mem_nhds (hr k))).and
        ((hstep k _ (hr k)).eventually (gt_mem_nhds (hr k)))).exists
    choose N γ c _ hγ hcm _ hhold hgains using fun k ↦
      Finance.exists_simpleHolding_simpleGains_dyadicCeilTime hσ k T (hτ₀ (m k)) (ha (m k))
    exact ⟨N, γ, c, fun k ↦ (hγ k).monotoneOn, hcm,
      tendsto_measure_lintegral_stoppedProcess_diag hI.locallyBrownianIntegrable hσ hcm hhold
        hm_hold,
      tendstoInMeasure_stoppedProcess_diag hW hσ hI hstep hτ₀ ha
        (fun k ω ↦ hgains k W le_rfl ω) hm_gain⟩

/-- Stopping an Itô integral `I` at `σ` is indistinguishable from any Itô integral `J` of
`H · 1_{[0, σ]}`, without assuming path continuity of `W`. -/
theorem stoppedProcess_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hσ : IsStoppingTime ℱ σ) (hI : IsItoIntegral ℱ P W H I)
    (hJ : IsItoIntegral ℱ P W (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) J) :
    MeasureTheory.stoppedProcess I σ ≡ᵐ[P] J :=
  isItoIntegral_unique hW (hI.stoppedProcess hW hσ) hJ

end

/-- **Stochastic-interval restriction for the continuous Brownian Itô integral**: for stopping
times `σ ≤ τ`, restricting `H` to `(σ, τ]` yields an Itô integral equal to
`stoppedProcess I τ - stoppedProcess I σ`, without path continuity of `W` or moment bounds. -/
theorem ite_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : σ ≤ τ) (hI : IsItoIntegral ℱ P W H I) :
    IsItoIntegral ℱ P W (fun t ω ↦ if σ ω < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0)
      (MeasureTheory.stoppedProcess I τ - MeasureTheory.stoppedProcess I σ) := by
  have heq :
      (fun (t : ℝ≥0) ω ↦ if σ ω < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) =
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) -
          fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0 := by
    ext t ω
    exact TauCeti.ite_Ioc_eq_sub_ite_le (hστ ω) (H t ω)
  rw [heq]
  exact (hI.stoppedProcess hW hτ).sub (hI.stoppedProcess hW hσ)

/-- **Restricting an Itô integral to `(σ, τ]` without `σ ≤ τ`.** Against a filtered pre-Brownian
motion, restricting an integrand `H` to `(σ, τ]` yields
`stoppedProcess I τ - stoppedProcess I (σ ⊓ τ)`. -/
theorem ite_Ioc_inf (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) :
    IsItoIntegral ℱ P W
      (fun t ω ↦ if σ ω < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0)
      (MeasureTheory.stoppedProcess I τ - MeasureTheory.stoppedProcess I (σ ⊓ τ)) := by
  convert (hI.stoppedProcess hW hτ).sub (hI.stoppedProcess hW (hσ.min hτ)) using 1
  ext t ω; simp only [Pi.sub_apply, le_inf_iff, ← not_le (a := (t : WithTop ℝ≥0))]
  split_ifs <;> simp_all

/-- **Concatenating Itô integrals at a stopping time.** Against a filtered pre-Brownian motion,
switching from integrand `H` on `[0, τ]` to `K` after a stopping time `τ` yields
`stoppedProcess I τ + J - stoppedProcess J τ`. -/
theorem ite_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsItoIntegral ℱ P W (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else K t ω)
      (MeasureTheory.stoppedProcess I τ + J - MeasureTheory.stoppedProcess J τ) := by
  convert (hI.stoppedProcess hW hτ).add (hJ.sub (hJ.stoppedProcess hW hτ)) using 1
  · ext t ω; simp only [Pi.add_apply, Pi.sub_apply]; split_ifs <;> simp
  · ext t ω; dsimp only [Pi.add_apply, Pi.sub_apply]; ring

/-- **Predictable `ℱ s`-multiplier rule on `(s, τ]`.** Against a filtered pre-Brownian motion,
multiplying `H` on `(s, τ]` by an `ℱ s`-measurable `ξ` yields the Itô integral
`t ↦ ξ * (stoppedProcess I τ t - stoppedProcess I τ (min s t))`. -/
theorem ite_Ioc_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (s : ℝ≥0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) :
    IsItoIntegral ℱ P W
      (fun t ω ↦ if s < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then ξ ω * H t ω else 0)
      (fun t ω ↦ ξ ω * (MeasureTheory.stoppedProcess I τ t ω -
        MeasureTheory.stoppedProcess I τ (min s t) ω)) := by
  convert (hI.ite_lt_mul hW s hξ).stoppedProcess hW hτ using 1
  · ext t ω; split_ifs <;> simp_all
  · ext t ω; rw [← congr_fun₂ (MeasureTheory.stoppedProcess_comp_min_left I τ s) t ω]
    simp only [MeasureTheory.stoppedProcess]

/-- **Local congruence of Itô integrals.** Against a filtered pre-Brownian motion and at a stopping
time `τ`, two Itô integrals whose integrands agree `(timeMeasure T).prod P`-almost everywhere on
`[0, τ]` for every finite horizon `T` have indistinguishable stopped processes. -/
theorem stoppedProcess_indist_of_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hHK : ∀ T : ℝ≥0, ∀ᵐ p ∂(timeMeasure T).prod P,
      (p.1 : WithTop ℝ≥0) ≤ τ p.2 → H p.1 p.2 = K p.1 p.2) :
    MeasureTheory.stoppedProcess I τ ≡ᵐ[P] MeasureTheory.stoppedProcess J τ :=
  (hI.stoppedProcess hW hτ).indist_of_ae_eq hW (fun T ↦ (hHK T).mono fun _ hp ↦ by
    dsimp only [Function.uncurry]; split_ifs with h <;> [exact hp h; rfl])
    (hJ.stoppedProcess hW hτ)

/-- **Adjacent stochastic-interval concatenation for Itô integrals.** For ordered random times
`σ ≤ τ ≤ ρ`, summing Itô integrals of the restrictions `1_{(σ, τ]} H` and `1_{(τ, ρ]} H` yields
an Itô integral of `1_{(σ, ρ]} H`. Neither stopping-time properties nor path continuity of `W` is
needed. -/
theorem ite_Ioc_add {σ τ ρ : Ω → WithTop ℝ≥0} (hστ : σ ≤ τ) (hτρ : τ ≤ ρ)
    {J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (hJ₁ : IsItoIntegral ℱ P W
      (fun t ω ↦ if σ ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) J₁)
    (hJ₂ : IsItoIntegral ℱ P W
      (fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ ρ ω then H t ω else 0) J₂) :
    IsItoIntegral ℱ P W
      (fun t ω ↦ if σ ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ ρ ω then H t ω else 0)
      (fun t ω ↦ J₁ t ω + J₂ t ω) := by
  have hadd :
      (fun (t : ℝ≥0) ω ↦ if σ ω < t ∧ (t : WithTop ℝ≥0) ≤ ρ ω then H t ω else 0) =
        (fun (t : ℝ≥0) ω ↦ if σ ω < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) +
          fun (t : ℝ≥0) ω ↦ if τ ω < t ∧ (t : WithTop ℝ≥0) ≤ ρ ω then H t ω else 0 := by
    ext t ω
    have h := congrFun
      ((Set.Ioc_union_Ioc_eq_Ioc (hστ ω) (hτρ ω)) ▸
        Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)
          (fun _ ↦ H t ω)) (t : WithTop ℝ≥0)
    simpa only [Set.indicator_apply, Set.mem_Ioc, Pi.add_apply] using h
  rw [hadd]
  exact hJ₁.add hJ₂

end IsItoIntegral

private def goodEvent {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0)
    (Hseq : ℕ → ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) : Set Ω :=
  {ω | (t : WithTop ℝ≥0) < τ m ω} ∩
    {ω | ∫⁻ s, ‖Hseq m s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t = 0}

private theorem tendsto_measure_compl_goodEvent [IsFiniteMeasure P]
    {τ : ℕ → Ω → WithTop ℝ≥0} {Hseq : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hτ_meas : ∀ n, Measurable (τ n))
    (hHseq_meas : ∀ n, Measurable (fun p : ℝ≥0 × Ω ↦ Hseq n p.1 p.2 - H p.1 p.2))
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hHeq : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (fun s ↦ Hseq n s ω) =ᵐ[timeMeasure T] fun s ↦ H s ω)
    (t : ℝ≥0) :
    Tendsto (fun m ↦ P (goodEvent τ Hseq H t m)ᶜ) atTop (𝓝 0) := by
  refine MeasureTheory.tendsto_measure_compl_of_ae_eventually_mem (fun m ↦ ?_) ?_
  · have hE2 : Measurable (fun p : ℝ≥0 × Ω ↦ ‖Hseq m p.1 p.2 - H p.1 p.2‖ₑ ^ 2) :=
      (hHseq_meas m).eNorm.pow_const 2
    exact (measurableSet_lt measurable_const (hτ_meas m)).inter
      (hE2.lintegral_prod_left' (measurableSet_singleton 0))
  · filter_upwards [hτ, hHeq t] with ω hτω hHω
    exact (hτω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).and
      (hHω.mono fun m hm ↦ lintegral_eq_zero_of_ae_eq_zero (hm.mono fun s hs ↦ by simp [hs]))

private theorem exists_simpleHolding_stage_approx
    {Hseq U : ℕ → ℝ≥0 → Ω → ℝ}
    (hU : ∀ n, IsItoIntegral ℱ P W (Hseq n) (U n)) {t : ℝ≥0}
    {G : ℕ → Set Ω} (hG_lim : Tendsto (fun m ↦ P (G m)ᶜ) atTop (𝓝 0)) :
    ∃ (m n : ℕ → ℕ) (σ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ k, MonotoneOn (σ k) (Iic (n k))) ∧
      (∀ k j, j < n k → StronglyMeasurable[ℱ (σ k j)] (a k j)) ∧
      Tendsto (fun k : ℕ ↦ P (G (m k))ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ P {ω | ((k : ℝ≥0∞) + 1)⁻¹ ≤
        ∫⁻ s, ‖Finance.simpleHolding (σ k) (n k) (a k) s ω - Hseq (m k) s ω‖ₑ ^ 2
          ∂timeMeasure t}) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ P {ω | ((k : ℝ≥0∞) + 1)⁻¹ ≤
        edist (Finance.simpleGains (σ k) (n k) (a k) W t ω) (U (m k) t ω)}) atTop (𝓝 0) := by
  have hstep (k : ℕ) : ∃ m n σ a,
      MonotoneOn σ (Iic n) ∧ (∀ j < n, StronglyMeasurable[ℱ (σ j)] (a j)) ∧
      P (G m)ᶜ < ((k : ℝ≥0∞) + 1)⁻¹ ∧
      P {ω | ((k : ℝ≥0∞) + 1)⁻¹ ≤ ∫⁻ s, ‖Finance.simpleHolding σ n a s ω - Hseq m s ω‖ₑ ^ 2
          ∂timeMeasure t} < ((k : ℝ≥0∞) + 1)⁻¹ ∧
      P {ω | ((k : ℝ≥0∞) + 1)⁻¹ ≤ edist (Finance.simpleGains σ n a W t ω) (U m t ω)} <
        ((k : ℝ≥0∞) + 1)⁻¹ := by
    have hδ : 0 < ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    obtain ⟨m, hm⟩ := (hG_lim.eventually (gt_mem_nhds hδ)).exists
    obtain ⟨n', σ', a', hσ', ha', hE', hM'⟩ := (hU m).exists_approx t
    obtain ⟨j, hj1, hj2⟩ :=
      (((hE' _ hδ).eventually (gt_mem_nhds hδ)).and
        ((hM' _ hδ).eventually (gt_mem_nhds hδ))).exists
    exact ⟨m, n' j, σ' j, a' j, hσ' j, ha' j, hm, hj1, hj2⟩
  choose m n σ a hσ ha hGm hEk hMk using hstep
  have hsqueeze {f : ℕ → ℝ≥0∞} (hf : ∀ k, f k < ((k : ℝ≥0∞) + 1)⁻¹) :
      Tendsto f atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_natCast_add_nhds_zero 1) (fun _ ↦ zero_le) fun k ↦ (hf k).le
  exact ⟨m, n, σ, a, hσ, ha, hsqueeze hGm, hsqueeze hEk, hsqueeze hMk⟩

/-- If `I` is almost surely continuous and, along measurable random times `τ n → ⊤` almost surely,
each stopped slice `stoppedProcess I (τ n) t` agrees almost surely at each time `t` with an Itô
integral of a process `Hseq n` that on each fixed horizon `T` eventually agrees `timeMeasure T`-a.e.
with `H` almost surely, then `I` is an Itô integral of `H`. Neither monotonicity nor the
stopping-time property of `τ n` is required. -/
theorem IsItoIntegral.of_stoppedProcess [IsFiniteMeasure P]
    {τ : ℕ → Ω → WithTop ℝ≥0} {Hseq U : ℕ → ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H)
    (hIcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω))
    (hτ_meas : ∀ n, Measurable (τ n))
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hU : ∀ n, IsItoIntegral ℱ P W (Hseq n) (U n))
    (hstop : ∀ n t, MeasureTheory.stoppedProcess I (τ n) t =ᵐ[P] U n t)
    (hHeq : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (fun s ↦ Hseq n s ω) =ᵐ[timeMeasure T] fun s ↦ H s ω) :
    IsItoIntegral ℱ P W H I := by
  refine ⟨hH, hIcont, fun t ↦ ?_⟩
  have hdiff_meas (m : ℕ) : Measurable (fun p : ℝ≥0 × Ω ↦ Hseq m p.1 p.2 - H p.1 p.2) :=
    (((hU m).isStronglyPredictable.sub hH).mono ℱ.predictable_le_prod).measurable
  have hG_lim := tendsto_measure_compl_goodEvent hτ_meas hdiff_meas hτ hHeq t
  obtain ⟨m, n, σ, a, hσ, ha, hGm', hEk', hMk'⟩ := exists_simpleHolding_stage_approx hU hG_lim
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_natCast_add_nhds_zero 1
  refine ⟨n, σ, a, hσ, ha, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  -- Energy branch: on `goodEvent`, `Hseq (m k)` agrees `timeMeasure t`-a.e. with `H`.
  · refine MeasureTheory.tendsto_measure_ge_of_eventually_le
      ((hinv.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le) hGm' hEk'
      (.of_forall fun k ω hω ↦ ?_)
    have hGω : ω ∈ goodEvent τ Hseq H t (m k) := not_not.mp hω
    have hHeq_ae : (fun s ↦ Hseq (m k) s ω) =ᵐ[timeMeasure t] fun s ↦ H s ω :=
      (TauCeti.ae_eq_iff_lintegral_enorm_sub_sq_eq_zero
        (IsStronglyPredictable.measurable_enorm_sq_path
          (H := fun s ω ↦ Hseq (m k) s ω - H s ω)
          ((hU (m k)).isStronglyPredictable.sub hH)).aemeasurable).mpr
        hGω.2
    exact (lintegral_congr_ae (hHeq_ae.mono fun _ hs ↦ by dsimp only at hs ⊢; rw [hs])).le
  -- Gains branch: outside `N ∪ (goodEvent τ Hseq H t (m k))ᶜ`, `U (m k) t` agrees with `I t`.
  · let N : Set Ω := {ω | ¬ ∀ j, MeasureTheory.stoppedProcess I (τ j) t ω = U j t ω}
    have hN : P N = 0 := ae_iff.mp ((ae_all_iff.mpr fun j ↦ hstop j t).mono fun _ hω j ↦ hω j)
    have hB : Tendsto (fun k ↦ P (N ∪ (goodEvent τ Hseq H t (m k))ᶜ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGm' (fun _ ↦ zero_le)
        fun k ↦ (measure_union_le _ _).trans_eq (by rw [hN, zero_add])
    refine MeasureTheory.tendsto_measure_ge_of_eventually_le
      ((hinv.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le) hB hMk'
      (.of_forall fun k ω hω ↦ ?_)
    have hωN : ∀ j, MeasureTheory.stoppedProcess I (τ j) t ω = U j t ω :=
      not_not.mp fun h ↦ hω (Or.inl h)
    have hωG : ω ∈ goodEvent τ Hseq H t (m k) := not_not.mp fun h ↦ hω (Or.inr h)
    have h1 := hωN (m k)
    rw [MeasureTheory.stoppedProcess_eq_of_le hωG.1.le] at h1
    exact le_of_eq (congrArg (edist (Finance.simpleGains (σ k) (n k) (a k) W t ω)) h1)

end TauCeti.Probability
