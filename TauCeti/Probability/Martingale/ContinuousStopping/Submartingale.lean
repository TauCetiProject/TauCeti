/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.StopIndicator
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Data.Real.Truncation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.CountableStopping.Submartingale
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.SupremumProcess

/-!
# Optional sampling for right-continuous submartingales

Let `X` be a real submartingale with almost surely right-continuous paths, indexed by a
second-countable linear order, for a raw filtration (neither complete nor right-continuous). This
file proves the optional sampling inequality `X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` at stopping times of
arbitrary range, with `τ` almost surely bounded and `X_τ` integrable, and its consequences.
`TauCeti.Probability.Martingale.CountableStopping.Submartingale` treats stopping times with
countable range, where nothing is assumed of the paths, and
`TauCeti.Probability.Martingale.ContinuousStopping` treats right-continuous martingales.

## Main statements

For a σ-finite filtration:

* `MeasureTheory.Submartingale.integrable_stoppedValue_of_ae_isRightContinuous` and
  `MeasureTheory.Submartingale.integral_abs_stoppedValue_le_of_ae_isRightContinuous`: if `r ≤ τ ≤ t`
  almost surely, then `X_τ` is integrable and `E|X_τ| ≤ 2 E[X_t⁺] - E[X_r]`.
* `MeasureTheory.Submartingale.ae_biSup_eNorm_lt_top`: on an index with a least element, almost
  every path has a finite running supremum `⨆ s ≤ t, |X s|` at every time.

For a finite measure:

* `MeasureTheory.Submartingale.setIntegral_stoppedValue_le_of_ae_isRightContinuous` and
  `MeasureTheory.Submartingale.expected_stoppedValue_mono_of_ae_isRightContinuous`: integrals of `X`
  over an event known at `σ`, and expected values, do not decrease from `σ` to `τ ≥ σ`, if `τ` is
  almost surely bounded and the stopped values are integrable.

For a finite measure and a strongly progressive `X`:

* `MeasureTheory.Submartingale.stoppedValue_min_ae_le_condExp` and
  `MeasureTheory.Supermartingale.condExp_ae_le_stoppedValue_min`: optional sampling,
  `X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` for a submartingale and the reverse inequality for a supermartingale,
  if `τ` is almost surely bounded and `X_τ` is integrable. The integrability is automatic when `τ`
  is also almost surely bounded below.
* `MeasureTheory.Submartingale.stoppedValue_ae_le_condExp_of_le_const` and
  `MeasureTheory.Supermartingale.condExp_ae_le_stoppedValue_of_le_const`: `X_τ ≤ E[X_t | ℱ_τ]` for a
  submartingale if `τ ≤ t`, and the reverse inequality for a supermartingale.
* `MeasureTheory.Submartingale.stoppedProcess_of_ae_isRightContinuous`,
  `MeasureTheory.Supermartingale.stoppedProcess_of_ae_isRightContinuous` and
  `MeasureTheory.Submartingale.stopIndicator_of_ae_isRightContinuous`: on an index with a least
  element, the stopped process is again a submartingale, respectively a supermartingale, and the
  former also holds with the indicator of `{⊥ < τ}` (`MeasureTheory.stopIndicator`).

Strong progressivity makes `X_τ` known at time `τ`. It is automatic for a submartingale all of whose
paths are right-continuous
(`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`), but not when only
almost all of them are, since the filtration need not contain the null sets.

## Implementation notes

A bounded stopping time is the decreasing limit of stopping times with finitely many values.
At these, the values of a martingale are the conditional expectations of `X_t`, which are uniformly
integrable, but for a submartingale the conditional expectations are only an upper bound. This is
enough when `X` is also bounded below, so the inequality is proved first for the submartingales
`X ∨ (-n)`, and then `n` tends to infinity.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §3.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter II.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {r t : ι}

namespace Submartingale

section Integrability

variable [Nonempty ι] [SigmaFiniteFiltration μ ℱ]

/-- Integrability of a submartingale at a stopping time and the `L¹` bound there, proved together
because both come from the same approximation. -/
private theorem integrable_stoppedValue_and_integral_abs_le (hX : Submartingale X ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hτ : IsStoppingTime ℱ τ)
    (hr : ∀ᵐ ω ∂μ, r ≤ τ ω) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t) :
    Integrable (stoppedValue X τ) μ ∧
      ∫ ω, |stoppedValue X τ ω| ∂μ ≤ 2 * ∫ ω, (X t ω)⁺ ∂μ - ∫ ω, X r ω ∂μ := by
  obtain ⟨ρ, hρ, hfin, -, hle, hρt, hlim⟩ :=
    (hτ.min_const t).exists_seq_antitone_finite_range_tendsto_of_le_const
      fun ω ↦ min_le_right _ _
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue X (ρ n) ω) atTop
      (𝓝 (stoppedValue X τ ω)) := by
    filter_upwards [TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le (μ := μ) (X := X)
      (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (τ ω) t))
      (.of_forall hlim) (.of_forall fun ω ↦ .of_forall fun n ↦ hle n ω) hcont,
      stoppedValue_min_const_ae_eq (u := X) hb] with ω h₁ h₂
    rwa [h₂] at h₁
  have hrρ (n : ℕ) : ∀ᵐ ω ∂μ, r ≤ ρ n ω := by
    filter_upwards [hr, hb] with ω h₁ h₂
    exact (le_min h₁ (h₁.trans h₂)).trans (hle n ω)
  have hρt' (n : ℕ) : ∀ᵐ ω ∂μ, ρ n ω ≤ t := .of_forall (hρt n)
  have hint (n : ℕ) := hX.integrable_stoppedValue_of_countable_range (hρ n) (hfin n).countable
    (hrρ n) (hρt' n)
  have hbound (n : ℕ) := hX.integral_abs_stoppedValue_le_of_countable_range (hρ n)
    (hfin n).countable (hrρ n) (hρt' n)
  have hae_abs := hae.mono fun ω h ↦ h.abs
  have habs := TauCeti.integrable_of_tendsto_of_integral_le (.of_forall fun n ↦ (hint n).abs)
    (.of_forall fun n ↦ .of_forall fun ω ↦ abs_nonneg _) hae_abs (.of_forall hbound)
  refine ⟨(integrable_norm_iff (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hint n).aestronglyMeasurable) hae)).1 habs, ?_⟩
  exact TauCeti.integral_le_of_tendsto_of_integral_le (.of_forall fun n ↦ (hint n).abs)
    (.of_forall fun n ↦ .of_forall fun ω ↦ abs_nonneg _) hae_abs (.of_forall hbound)

/-- A real submartingale with almost surely right-continuous paths is integrable at a stopping time
which is almost surely bounded below by `r` and above by `t`. If the index has a least element, the
lower bound holds with `r = ⊥`. Neither progressivity nor a finite measure is needed. -/
theorem integrable_stoppedValue_of_ae_isRightContinuous (hX : Submartingale X ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hτ : IsStoppingTime ℱ τ)
    (hr : ∀ᵐ ω ∂μ, r ≤ τ ω) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t) : Integrable (stoppedValue X τ) μ :=
  (hX.integrable_stoppedValue_and_integral_abs_le hcont hτ hr hb).1

/-- For a real submartingale `X` with almost surely right-continuous paths and a stopping time `τ`
almost surely bounded below by `r` and above by `t`, `E|X_τ| ≤ 2 E[X_t⁺] - E[X_r]`. If the index has
a least element, the lower bound holds with `r = ⊥`. -/
theorem integral_abs_stoppedValue_le_of_ae_isRightContinuous (hX : Submartingale X ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hτ : IsStoppingTime ℱ τ)
    (hr : ∀ᵐ ω ∂μ, r ≤ τ ω) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t) :
    ∫ ω, |stoppedValue X τ ω| ∂μ ≤ 2 * ∫ ω, (X t ω)⁺ ∂μ - ∫ ω, X r ω ∂μ :=
  (hX.integrable_stoppedValue_and_integral_abs_le hcont hτ hr hb).2

omit [Nonempty ι] in
/-- Almost every path of a real submartingale with almost surely right-continuous paths, on an index
with a least element, has a finite running supremum `⨆ s ≤ t, ‖X s ω‖ₑ` at every time. The paths
need no left limits, and the filtration need be neither right-continuous nor complete. -/
theorem ae_biSup_eNorm_lt_top [OrderBot ι] (hX : Submartingale X ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂μ, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ < ∞ := by
  refine hX.stronglyAdapted.ae_biSup_eNorm_lt_top_of_lintegral_stoppedValue_le hcont fun T ↦
    ⟨(2 * (∫ ω, (X T ω)⁺ ∂μ) - ∫ ω, X ⊥ ω ∂μ).toNNReal, fun τ hτ hτT _ ↦ ?_⟩
  have hbot : ∀ᵐ ω ∂μ, ((⊥ : ι) : WithTop ι) ≤ τ ω := .of_forall fun _ ↦ bot_le
  rw [← ofReal_integral_norm_eq_lintegral_eNorm
    (hX.integrable_stoppedValue_of_ae_isRightContinuous hcont hτ hbot (.of_forall hτT)),
    ENNReal.ofNNReal_toNNReal]
  simp only [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal <|
    hX.integral_abs_stoppedValue_le_of_ae_isRightContinuous hcont hτ hbot (.of_forall hτT)

end Integrability

variable [IsFiniteMeasure μ]

section Nonempty

variable [Nonempty ι]

/-- Optional sampling in integrated form, for a submartingale bounded below by a constant and
ordered stopping times bounded by `t`. -/
private theorem setIntegral_stoppedValue_le_of_const_le (hX : Submartingale X ℱ μ) {c : ℝ}
    (hc : ∀ i, (fun _ ↦ c) ≤ᵐ[μ] X i) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) (hle : ∀ ω, σ ω ≤ τ ω)
    (hb : ∀ ω, τ ω ≤ t) :
    Integrable (stoppedValue X σ) μ ∧ Integrable (stoppedValue X τ) μ ∧
      ∀ A, MeasurableSet[hσ.measurableSpace] A →
        ∫ ω in A, stoppedValue X σ ω ∂μ ≤ ∫ ω in A, stoppedValue X τ ω ∂μ := by
  -- Approximate `τ` from above by `ρ n`, and `σ` by the minimum of its approximations and `ρ n`.
  obtain ⟨ρ, hρ, hfin, -, hτρ, hρt, hlim⟩ :=
    hτ.exists_seq_antitone_finite_range_tendsto_of_le_const hb
  obtain ⟨π, hπ, hfinπ, -, hσπ, hπt, hlimπ⟩ :=
    hσ.exists_seq_antitone_finite_range_tendsto_of_le_const fun ω ↦ (hle ω).trans (hb ω)
  have hσmin (n : ℕ) (ω : Ω) : σ ω ≤ min (π n ω) (ρ n ω) :=
    le_min (hσπ n ω) ((hle ω).trans (hτρ n ω))
  have hcmin (n : ℕ) : (range fun ω ↦ min (π n ω) (ρ n ω)).Countable :=
    (hfinπ n).countable.range_comp₂ (hfin n).countable min
  have haeτ := TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le (μ := μ)
    (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)) (.of_forall hlim)
    (.of_forall fun ω ↦ .of_forall fun n ↦ hτρ n ω) hcont
  have haeσ := TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le (μ := μ)
    (σ := fun n ω ↦ min (π n ω) (ρ n ω))
    (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top ((hle ω).trans (hb ω)))
    (.of_forall fun ω ↦ by simpa only [min_eq_left (hle ω)] using (hlimπ ω).min (hlim ω))
    (.of_forall fun ω ↦ .of_forall fun n ↦ hσmin n ω) hcont
  -- The values of `X` at the approximating times converge in `L¹`.
  have hL1 {κ : ℕ → Ω → WithTop ι} (hκ : ∀ n, IsStoppingTime ℱ (κ n))
      (hκc : ∀ n, (range (κ n)).Countable) (hκt : ∀ n ω, κ n ω ≤ t) {g : Ω → ℝ}
      (hg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue X (κ n) ω) atTop (𝓝 (g ω))) :
      (∀ n, Integrable (stoppedValue X (κ n)) μ) ∧ Integrable g μ ∧ ∀ A,
        Tendsto (fun n ↦ ∫ ω in A, stoppedValue X (κ n) ω ∂μ) atTop (𝓝 (∫ ω in A, g ω ∂μ)) := by
    have hκt' (n : ℕ) : ∀ᵐ ω ∂μ, κ n ω ≤ t := .of_forall (hκt n)
    have hui := hX.uniformIntegrable_stoppedValue_of_countable_range hκ hκc hκt' le_rfl
      ENNReal.one_ne_top (uniformIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 (hX.integrable t))) (memLp_const c) fun _ i _ ↦ hc i
    have hint (n : ℕ) := memLp_one_iff_integrable.1 (hui.memLp one_ne_zero n)
    exact ⟨hint, memLp_one_iff_integrable.1 (hui.memLp_of_ae_tendsto hg one_ne_zero),
      tendsto_setIntegral_of_L1' g (.of_forall hint)
        (hX.tendsto_eLpNorm_stoppedValue_of_countable_range hκ hκc hκt' (integrable_const c)
          (fun i _ ↦ hc i) hg)⟩
  obtain ⟨hintρ, hτi, hτA⟩ := hL1 hρ (fun n ↦ (hfin n).countable) hρt haeτ
  obtain ⟨hintπ, hσi, hσA⟩ := hL1 (fun n ↦ (hπ n).min (hρ n)) hcmin
    (fun n ω ↦ (min_le_left _ _).trans (hπt n ω)) haeσ
  refine ⟨hσi, hτi, fun A hA ↦ le_of_tendsto_of_tendsto' (hσA A) (hτA A) fun n ↦ ?_⟩
  exact hX.setIntegral_stoppedValue_le_of_countable_range ((hπ n).min (hρ n)) (hρ n) (hcmin n)
    (hfin n).countable (.of_forall (hρt n))
    (hσ.measurableSpace_mono ((hπ n).min (hρ n)) (hσmin n) A hA) (hintπ n).integrableOn (hintρ n)
    (.of_forall fun ω _ ↦ min_le_right _ _)

/-- **Optional sampling in integrated form.** Let `X` be a real submartingale with almost surely
right-continuous paths. The integral of `X` over an event `A` known at the stopping time `σ` does
not decrease from `σ` to an almost surely bounded stopping time `τ` which is almost surely at least
`σ` on `A`, provided that `X_σ` and `X_τ` are integrable on `A`. Progressivity of `X` is not needed.
-/
theorem setIntegral_stoppedValue_le_of_ae_isRightContinuous (hX : Submartingale X ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) (hintσ : IntegrableOn (stoppedValue X σ) A μ)
    (hintτ : IntegrableOn (stoppedValue X τ) A μ) (hle : ∀ᵐ ω ∂μ, ω ∈ A → σ ω ≤ τ ω) :
    ∫ ω in A, stoppedValue X σ ω ∂μ ≤ ∫ ω in A, stoppedValue X τ ω ∂μ := by
  have hτt := hτ.min_const t
  have hAm := hσ.measurableSpace_le A hA
  -- Up to a null set, `A` is an event known at the ordered times `min σ (min τ t) ≤ min τ t`.
  have hA' := hσ.measurableSet_inter_le hτt A hA
  have hAA' : (A ∩ {ω | σ ω ≤ min (τ ω) t} : Set Ω) =ᵐ[μ] A := by
    filter_upwards [hle, hb] with ω h₁ h₂
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_min (h₁ h) ((h₁ h).trans h₂)⟩⟩
  have key (n : ℕ) : ∫ ω in A, stoppedValue X σ ω ⊔ -(n : ℝ) ∂μ ≤
      ∫ ω in A, stoppedValue X τ ω ⊔ -(n : ℝ) ∂μ := by
    have h := ((hX.sup
        (martingale_const ℱ μ (-(n : ℝ))).submartingale).setIntegral_stoppedValue_le_of_const_le
      (fun i ↦ .of_forall fun ω ↦ le_sup_right)
      (hcont.mono fun ω h a ↦ (h a).sup continuousWithinAt_const) (hσ.min hτt) hτt
      (fun ω ↦ min_le_right _ _) (fun ω ↦ min_le_right _ _)).2.2 _ hA'
    rw [setIntegral_congr_set hAA', setIntegral_congr_set hAA'] at h
    refine (setIntegral_congr_ae hAm ?_).trans_le (h.trans_eq (setIntegral_congr_ae hAm ?_))
    · filter_upwards [hle, hb] with ω h₁ h₂ hω
      simp only [stoppedValue, Pi.sup_apply, min_eq_left h₂, min_eq_left (h₁ hω)]
    · filter_upwards [hb] with ω h₂ _
      simp only [stoppedValue, Pi.sup_apply, min_eq_left h₂]
  -- Let the truncation level tend to infinity.
  have hlim {f : Ω → ℝ} (hf : IntegrableOn f A μ) :
      Tendsto (fun n : ℕ ↦ ∫ ω in A, f ω ⊔ -(n : ℝ) ∂μ) atTop (𝓝 (∫ ω in A, f ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
      (fun n ↦ hf.aestronglyMeasurable.sup aestronglyMeasurable_const) hf.norm
      (fun n ↦ .of_forall fun ω ↦ TauCeti.abs_max_neg_le_abs n.cast_nonneg _)
      (.of_forall fun ω ↦ tendsto_nhds_of_eventually_eq (Real.eventually_max_neg_eq _))
  exact le_of_tendsto_of_tendsto' (hlim hintσ) (hlim hintτ) key

/-- The expected value of a real submartingale with almost surely right-continuous paths does not
decrease from a stopping time `σ` to an almost surely bounded stopping time `τ ≥ σ`, provided that
`X_σ` and `X_τ` are integrable. By `integrable_stoppedValue_of_ae_isRightContinuous`, they are if
`σ` is almost surely bounded below, in particular on an index with a least element. -/
theorem expected_stoppedValue_mono_of_ae_isRightContinuous (hX : Submartingale X ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t) (hintσ : Integrable (stoppedValue X σ) μ)
    (hintτ : Integrable (stoppedValue X τ) μ) (hle : σ ≤ᵐ[μ] τ) :
    ∫ ω, stoppedValue X σ ω ∂μ ≤ ∫ ω, stoppedValue X τ ω ∂μ := by
  simpa only [setIntegral_univ] using hX.setIntegral_stoppedValue_le_of_ae_isRightContinuous hcont
    hσ hτ hb MeasurableSet.univ hintσ.integrableOn hintτ.integrableOn (hle.mono fun _ h _ ↦ h)

variable [MeasurableSpace ι] [BorelSpace ι]

/-- **Optional sampling for right-continuous submartingales.** Let `X` be a strongly progressive
real submartingale with almost surely right-continuous paths, and let `σ` and `τ` be stopping times,
`τ` almost surely bounded. If `X_τ` is integrable, then `X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` almost surely. By
`integrable_stoppedValue_of_ae_isRightContinuous`, `X_τ` is integrable if `τ` is almost surely
bounded below, in particular on an index with a least element. -/
theorem stoppedValue_min_ae_le_condExp (hX : Submartingale X ℱ μ)
    (hprog : IsStronglyProgressive ℱ X) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t)
    (hint : Integrable (stoppedValue X τ) μ) :
    stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[μ] μ[stoppedValue X τ | hσ.measurableSpace] := by
  have hτt := hτ.min_const t
  -- Truncate `X` from below, and let the truncation level tend to infinity.
  refine ae_le_condExp_of_dominated_convergence
    (f := fun n ω ↦ stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ω ⊔ -(n : ℝ))
    (g := fun n ω ↦ stoppedValue X τ ω ⊔ -(n : ℝ)) (fun ω ↦ ‖stoppedValue X τ ω‖)
    (fun n ↦ hint.aestronglyMeasurable.sup aestronglyMeasurable_const) hint.norm
    (fun n ↦ .of_forall fun ω ↦ TauCeti.abs_max_neg_le_abs n.cast_nonneg _)
    (.of_forall fun ω ↦ tendsto_nhds_of_eventually_eq (Real.eventually_max_neg_eq _))
    (.of_forall fun ω ↦ tendsto_nhds_of_eventually_eq (Real.eventually_max_neg_eq _))
    fun n ↦ ?_
  have hY := hX.sup (martingale_const ℱ μ (-(n : ℝ))).submartingale
  have hsup (ρ : Ω → WithTop ι) : stoppedValue (X ⊔ fun _ _ ↦ -(n : ℝ)) ρ =
      fun ω ↦ stoppedValue X ρ ω ⊔ -(n : ℝ) := stoppedValue_sup
  have hYprog : IsStronglyProgressive ℱ (X ⊔ fun _ _ ↦ -(n : ℝ)) := fun i ↦
    (continuous_id.sup continuous_const).comp_stronglyMeasurable (hprog i)
  obtain ⟨hi₁, hi₂, hle⟩ := hY.setIntegral_stoppedValue_le_of_const_le
    (fun i ↦ .of_forall fun ω ↦ le_sup_right)
    (hcont.mono fun ω h a ↦ (h a).sup continuousWithinAt_const) (hσ.min hτt) hτt
    (fun ω ↦ min_le_right _ _) (fun ω ↦ min_le_right _ _)
  filter_upwards [ae_le_condExp_of_forall_setIntegral_le (hσ.min hτt).measurableSpace_le
      hi₂ (fun _ _ _ ↦ hi₁.integrableOn) (fun s hs _ ↦ hle s hs)
      (hYprog.stronglyMeasurable_stoppedValue (hσ.min hτt)).aestronglyMeasurable,
    condExp_min_stopping_time_ae_eq_of_stronglyMeasurable (μ := μ) hσ hτt
      (hYprog.stronglyMeasurable_stoppedValue hτt),
    condExp_congr_ae (m := hσ.measurableSpace)
      (stoppedValue_min_const_ae_eq (u := X ⊔ fun _ _ ↦ -(n : ℝ)) hb), hb] with ω h₁ h₂ h₃ h₄
  rw [h₂, h₃, hsup, hsup] at h₁
  simpa only [stoppedValue, min_eq_left h₄] using h₁

/-- A strongly progressive real submartingale with almost surely right-continuous paths, evaluated
at a stopping time `τ` almost surely bounded by `t`, satisfies `X_τ ≤ E[X_t | ℱ_τ]` almost surely.
Integrability of `X_τ` is not needed. -/
theorem stoppedValue_ae_le_condExp_of_le_const (hX : Submartingale X ℱ μ)
    (hprog : IsStronglyProgressive ℱ X) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t) :
    stoppedValue X τ ≤ᵐ[μ] μ[X t | hτ.measurableSpace] := by
  have hle := hX.stoppedValue_min_ae_le_condExp hprog hcont (isStoppingTime_const ℱ t) hτ
    (.of_forall fun _ ↦ le_rfl) (by simpa only [stoppedValue_const] using hX.integrable t)
  rw [stoppedValue_const] at hle
  exact (stoppedValue_min_const_ae_eq hb).symm.le.trans hle

end Nonempty

section OrderBot

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ} {τ : Ω → WithTop ι}

/-- Stopping a strongly progressive real submartingale with almost surely right-continuous paths, at
an arbitrary stopping time, gives a submartingale. -/
theorem stoppedProcess_of_ae_isRightContinuous (hX : Submartingale X ℱ μ)
    (hprog : IsStronglyProgressive ℱ X) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime ℱ τ) : Submartingale (MeasureTheory.stoppedProcess X τ) ℱ μ := by
  have hint (i : ι) : Integrable (stoppedValue X fun ω ↦ min (i : WithTop ι) (τ ω)) μ :=
    hX.integrable_stoppedValue_of_ae_isRightContinuous hcont ((isStoppingTime_const ℱ i).min hτ)
      (.of_forall fun _ ↦ bot_le) (.of_forall fun _ ↦ min_le_left _ _)
  refine ⟨(hprog.stoppedProcess hτ).stronglyAdapted, fun {i j} hij ↦ ?_, fun i ↦ ?_⟩
  · have h := hX.stoppedValue_min_ae_le_condExp hprog hcont ((isStoppingTime_const ℱ j).min hτ)
      (isStoppingTime_const ℱ i) (.of_forall fun _ ↦ min_le_left _ _) (hint j)
    rw [IsStoppingTime.measurableSpace_const] at h
    simpa only [stoppedProcess_eq_stoppedValue, ← min_assoc,
      min_eq_left (WithTop.coe_le_coe.2 hij)] using h
  · simpa only [stoppedProcess_eq_stoppedValue] using hint i

/-- A strongly progressive real submartingale with almost surely right-continuous paths, stopped at
an arbitrary stopping time `τ` and multiplied by the indicator of `{⊥ < τ}`
(`MeasureTheory.stopIndicator`, the form used by `ProbabilityTheory.IsStable` and
`ProbabilityTheory.Locally`), is a submartingale. -/
theorem stopIndicator_of_ae_isRightContinuous (hX : Submartingale X ℱ μ)
    (hprog : IsStronglyProgressive ℱ X) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime ℱ τ) : Submartingale (MeasureTheory.stopIndicator τ X) ℱ μ := by
  rw [stopIndicator_eq_indicator']
  exact (hX.stoppedProcess_of_ae_isRightContinuous hprog hcont hτ).indicator
    fun i ↦ ℱ.mono bot_le _ (hτ.measurableSet_gt ⊥)

end OrderBot

end Submartingale

namespace Supermartingale

variable [IsFiniteMeasure μ] [MeasurableSpace ι] [BorelSpace ι]

/-- **Optional sampling for right-continuous supermartingales.** Let `X` be a strongly progressive
real supermartingale with almost surely right-continuous paths, and let `σ` and `τ` be stopping
times, `τ` almost surely bounded. If `X_τ` is integrable, then `E[X_τ | ℱ_σ] ≤ X_{σ ∧ τ}` almost
surely. -/
theorem condExp_ae_le_stoppedValue_min [Nonempty ι] (hX : Supermartingale X ℱ μ)
    (hprog : IsStronglyProgressive ℱ X) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t)
    (hint : Integrable (stoppedValue X τ) μ) :
    μ[stoppedValue X τ | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue X fun ω ↦ min (σ ω) (τ ω) := by
  have hle := hX.neg.stoppedValue_min_ae_le_condExp (fun i ↦ (hprog i).neg)
    (hcont.mono fun ω h a ↦ (h a).neg) hτ hσ hb (by simpa only [stoppedValue_neg] using hint.neg)
  simp only [stoppedValue_neg] at hle
  filter_upwards [hle, condExp_neg (stoppedValue X τ) hσ.measurableSpace (μ := μ)] with ω h h'
  exact neg_le_neg_iff.1 (h.trans_eq h')

/-- A strongly progressive real supermartingale with almost surely right-continuous paths, evaluated
at a stopping time `τ` almost surely bounded by `t`, satisfies `E[X_t | ℱ_τ] ≤ X_τ` almost surely.
Integrability of `X_τ` is not needed. -/
theorem condExp_ae_le_stoppedValue_of_le_const [Nonempty ι] (hX : Supermartingale X ℱ μ)
    (hprog : IsStronglyProgressive ℱ X) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ᵐ ω ∂μ, τ ω ≤ t) :
    μ[X t | hτ.measurableSpace] ≤ᵐ[μ] stoppedValue X τ := by
  have hle := hX.neg.stoppedValue_ae_le_condExp_of_le_const (fun i ↦ (hprog i).neg)
    (hcont.mono fun ω h a ↦ (h a).neg) hτ hb
  rw [stoppedValue_neg] at hle
  filter_upwards [hle, condExp_neg (X t) hτ.measurableSpace (μ := μ)] with ω h h'
  exact neg_le_neg_iff.1 (h.trans_eq h')

/-- Stopping a strongly progressive real supermartingale with almost surely right-continuous paths,
at an arbitrary stopping time, gives a supermartingale. -/
theorem stoppedProcess_of_ae_isRightContinuous [OrderBot ι] (hX : Supermartingale X ℱ μ)
    (hprog : IsStronglyProgressive ℱ X) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime ℱ τ) : Supermartingale (MeasureTheory.stoppedProcess X τ) ℱ μ := by
  simpa only [stoppedProcess_neg, neg_neg] using
    (hX.neg.stoppedProcess_of_ae_isRightContinuous (fun i ↦ (hprog i).neg)
      (hcont.mono fun ω h a ↦ (h a).neg) hτ).neg

end Supermartingale

end MeasureTheory
