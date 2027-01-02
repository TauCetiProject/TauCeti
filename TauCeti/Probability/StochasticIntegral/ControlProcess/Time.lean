/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.LevelLocalizer
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.SqNorm.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.Probability.Process.HittingTime.Monotone

/-!
# Localizing times of a control process

In Métivier's construction of the stochastic integral, an increasing right-continuous process `A`
controls the elementary integrals against a semimartingale, and a strongly predictable process `V`
is integrable when `∫_{(⊥, t]} ‖V‖² dA` is finite for every `t`. The integral is built separately
before each of the times

`τ_k = inf {t | k ≤ max (A_t) (∫_{(⊥, t]} ‖V‖² dA)}`,

strictly before which both `A` and the integral of `‖V‖²` are less than `k`. This file defines these
times and proves that they localize. They increase with `k`. If `A` has increasing paths and the
integrals above are finite, every time is strictly before `τ_k` for `k` large enough. If moreover
`A` is adapted with right-continuous paths and `V` is strongly progressive, which is weaker than
strongly predictable, the `τ_k` are stopping times for the original filtration.

The bounds may fail at `τ_k` itself, where `A` and the integral can jump above `k`. This is
why the inequality defining control processes, and `TauCeti.setLIntegral_controlTime_le` here,
concern the open interval `(⊥, τ_k)`.

## Main definitions

* `TauCeti.controlBound A V`: the process `t ↦ max (A_t) (∫_{(⊥, t]} ‖V‖² dA)`, with values in
  `[0, ∞]`.
* `TauCeti.controlTime A V k`: the first time `τ_k` at which `controlBound A V` reaches `k`.

## Main statements

* `TauCeti.controlTime_le_iff`: `τ_k ≤ t` if and only if `k ≤ controlBound A V t`.
* `TauCeti.isStoppingTime_controlTime`: `τ_k` is a stopping time.
* `TauCeti.monotone_controlTime`, `TauCeti.eventually_lt_controlTime`,
  `TauCeti.isLocalizingSequence_controlTime`: the times `τ_k` increase to `⊤`, and form a localizing
  sequence for every measure.
* `TauCeti.ofReal_lt_of_lt_controlTime`, `TauCeti.setLIntegral_controlTime_le`: `A_t < k` for
  `t < τ_k`, and `∫_{(⊥, τ_k)} ‖V‖² dA ≤ k`. They need no hypothesis on `A` and `V`.
* `TauCeti.leftValue_controlTime_le`, `MeasureTheory.Measure.controlNormSq_controlTime_le`: hence
  `A_{τ_k-} ≤ k`, and the squared control seminorm of `V` at `τ_k` is at most `k² P(Ω)`.

## Implementation notes

All the time indices of the general theory are allowed, including those with gaps: no density of the
index is assumed. The finiteness of `∫_{(⊥, t]} ‖V‖² dA` is assumed for every `ω` where the
right-continuity of its path is used, since an integral which becomes infinite immediately after a
time is not right-continuous there.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/Integral/ControlMeasure.lean` by Rémy Degenne: the definitions of `controlBound` and
`controlTime` and the statements about them.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 24.1,
  Lemma 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

section Bound

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {A : ι → Ω → ℝ} {V : ι → Ω → E} {W : ι → Ω → F} {t : ι} {ω : Ω}

/-- The process `t ↦ max (A_t) (∫_{(⊥, t]} ‖V‖² dA)`, with values in `[0, ∞]`. -/
def controlBound (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) : ℝ≥0∞ :=
  max (ENNReal.ofReal (A t ω)) (∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)))

theorem controlBound_def (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) :
    controlBound A V t ω = max (ENNReal.ofReal (A t ω))
      (∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))) := (rfl)

theorem ofReal_le_controlBound (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) :
    ENNReal.ofReal (A t ω) ≤ controlBound A V t ω := le_max_left _ _

theorem setLIntegral_le_controlBound (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) :
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≤ controlBound A V t ω :=
  le_max_right _ _

/-- The value of `controlBound` is finite exactly when the integral of `‖V‖²` is. -/
@[simp]
theorem controlBound_ne_top_iff :
    controlBound A V t ω ≠ ∞ ↔
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞ := by
  simp [controlBound_def]

/-- Where the integral of `‖V‖²` is finite, `controlBound` is the maximum of the real processes `A`
and `sqNormIntegral A V`. -/
theorem controlBound_eq_ofReal_max
    (hV : ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) :
    controlBound A V t ω = ENNReal.ofReal (max (A t ω) (sqNormIntegral A V t ω)) := by
  rw [controlBound_def, ENNReal.ofReal_max, ofReal_sqNormIntegral hV]

@[simp]
theorem controlBound_bot (A : ι → Ω → ℝ) (V : ι → Ω → E) (ω : Ω) :
    controlBound A V ⊥ ω = ENNReal.ofReal (A ⊥ ω) := by
  simp [controlBound_def]

@[simp]
theorem controlBound_zero_right (A : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    controlBound A (0 : ι → Ω → E) t ω = ENNReal.ofReal (A t ω) := by
  simp [controlBound_def]

/-- `controlBound A V` increases with the norm of `V`. -/
theorem controlBound_mono_right (h : ∀ s, ‖V s ω‖ₑ ≤ ‖W s ω‖ₑ) :
    controlBound A V t ω ≤ controlBound A W t ω :=
  max_le_max le_rfl (lintegral_mono fun s ↦ by gcongr; exact h s)

/-- The paths of `controlBound A V` are increasing if those of `A` are. -/
theorem monotone_controlBound (hA : Monotone (A · ω)) : Monotone (controlBound A V · ω) :=
  fun _ _ hst ↦ max_le_max (ENNReal.ofReal_le_ofReal (hA hst)) (monotone_setLIntegral_Ioc _ ⊥ hst)

/-- The paths of `controlBound A V` are right-continuous if those of `A` are and `‖V‖²` has a
finite integral on every `(⊥, t]`. -/
theorem isRightContinuous_controlBound (hA : IsRightContinuous (A · ω))
    (hV : ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) :
    IsRightContinuous (controlBound A V · ω) := by
  simp_rw [controlBound_eq_ofReal_max (hV _)]
  exact (hA.continuous_comp₂ (isRightContinuous_sqNormIntegral hV) continuous_max).continuous_comp
    ENNReal.continuous_ofReal

/-- `controlBound A V` is adapted if `V` is strongly progressive and `A` is adapted, with increasing
right-continuous paths. -/
theorem adapted_controlBound [CompactIccSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
    (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 (controlBound A V) :=
  fun t ↦ (hA t).ennreal_ofReal.max
    (adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono hA hA_mono hA_rc hV t)

end Bound

section Time

variable {ι Ω E F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {A : ι → Ω → ℝ} {V : ι → Ω → E} {W : ι → Ω → F} {k : ℕ} {t : ι} {ω : Ω}

/-- The localizing time `τ_k = inf {t | k ≤ max (A_t) (∫_{(⊥, t]} ‖V‖² dA)}` of a control process
`A` and a process `V`: the first time at which `controlBound A V` reaches `k`, or `⊤` if it does
not. -/
def controlTime (A : ι → Ω → ℝ) (V : ι → Ω → E) (k : ℕ) (ω : Ω) : WithTop ι :=
  Function.hittingAfter (controlBound A V · ω) (Ici (k : ℝ≥0∞)) ⊥

theorem controlTime_def (A : ι → Ω → ℝ) (V : ι → Ω → E) (k : ℕ) (ω : Ω) :
    controlTime A V k ω = Function.hittingAfter (controlBound A V · ω) (Ici (k : ℝ≥0∞)) ⊥ := (rfl)

/-- The localizing times increase with the level. -/
theorem monotone_controlTime (A : ι → Ω → ℝ) (V : ι → Ω → E) (ω : Ω) :
    Monotone (controlTime A V · ω) :=
  fun _ _ hkl ↦ Function.hittingAfter_set_antitone _ _ (Ici_subset_Ici.2 (by exact_mod_cast hkl))

@[simp]
theorem controlTime_zero (A : ι → Ω → ℝ) (V : ι → Ω → E) (ω : Ω) : controlTime A V 0 ω = ⊥ :=
  le_bot_iff.1 (Function.hittingAfter_le_of_mem le_rfl (by simp))

/-- A process with larger norm has earlier localizing times. -/
theorem controlTime_anti_right (h : ∀ s, ‖V s ω‖ₑ ≤ ‖W s ω‖ₑ) :
    controlTime A W k ω ≤ controlTime A V k ω :=
  Function.le_hittingAfter fun _ hs hk ↦
    Function.hittingAfter_le_of_mem hs (le_trans hk (controlBound_mono_right h))

/-- The localizing times only depend on the norm of the process. -/
theorem controlTime_congr_enorm (h : ∀ t ω, ‖V t ω‖ₑ = ‖W t ω‖ₑ) :
    controlTime A V = controlTime A W := by
  ext k ω : 2
  exact le_antisymm (controlTime_anti_right fun s ↦ (h s ω).ge)
    (controlTime_anti_right fun s ↦ (h s ω).le)

/-! ### Bounds strictly before the localizing times -/

theorem controlBound_lt_of_lt_controlTime (ht : (t : WithTop ι) < controlTime A V k ω) :
    controlBound A V t ω < k :=
  not_le.1 (Function.notMem_of_lt_hittingAfter bot_le ht)

/-- The control process is less than `k` strictly before `τ_k`. -/
theorem ofReal_lt_of_lt_controlTime (ht : (t : WithTop ι) < controlTime A V k ω) :
    ENNReal.ofReal (A t ω) < k :=
  (ofReal_le_controlBound A V t ω).trans_lt (controlBound_lt_of_lt_controlTime ht)

/-- The integral of `‖V‖²` against `dA` over the open interval `(⊥, τ_k)` is at most `k`. -/
theorem setLIntegral_controlTime_le (A : ι → Ω → ℝ) (V : ι → Ω → E) (k : ℕ) (ω : Ω) :
    ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < controlTime A V k ω}, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (A · ω)) ≤ k := by
  rw [Measure.setLIntegral_setOf_lt_coe_lt_eq_iSup]
  exact iSup₂_le fun t ht ↦
    (setLIntegral_le_controlBound A V t ω).trans (controlBound_lt_of_lt_controlTime ht).le

/-- The left value of `A` at its localizing time of level `k` is at most `k`. -/
theorem leftValue_controlTime_le (A : ι → Ω → ℝ) (V : ι → Ω → E) (k : ℕ) (ω : Ω) :
    leftValue A (controlTime A V k) ω ≤ k :=
  leftValue_le_iff.2 fun _ ht ↦ (ofReal_lt_of_lt_controlTime ht).le

/-- The squared control seminorm of `V` at its localizing time of level `k` is at most
`k ^ 2 * P univ`. No regularity of `A` and `V` is needed. -/
theorem _root_.MeasureTheory.Measure.controlNormSq_controlTime_le {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (A : ι → Ω → ℝ) (V : ι → Ω → E) (k : ℕ) :
    P.controlNormSq A (controlTime A V k) V ≤ k ^ 2 * P univ := by
  rw [Measure.controlNormSq_def, ← lintegral_const, sq]
  exact lintegral_mono fun ω ↦
    mul_le_mul' (leftValue_controlTime_le A V k ω) (setLIntegral_controlTime_le A V k ω)

/-! ### The localizing times are stopping times tending to `⊤` -/

section Paths

variable (hA_mono : Monotone (A · ω)) (hA_rc : IsRightContinuous (A · ω))
  (hV : ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)

include hA_mono hA_rc hV

/-- `τ_k ≤ t` if and only if `max (A_t) (∫_{(⊥, t]} ‖V‖² dA)` is at least `k`. -/
theorem controlTime_le_iff : controlTime A V k ω ≤ t ↔ k ≤ controlBound A V t ω := by
  rw [controlTime_def, (monotone_controlBound hA_mono).hittingAfter_le_iff
    (isRightContinuous_controlBound hA_rc hV) isClosed_Ici (IsUpperSet.Ici _)]
  simp

/-- `t < τ_k` if and only if `max (A_t) (∫_{(⊥, t]} ‖V‖² dA)` is less than `k`. -/
theorem lt_controlTime_iff : t < controlTime A V k ω ↔ controlBound A V t ω < k := by
  rw [← not_le, controlTime_le_iff hA_mono hA_rc hV, not_le]

end Paths

/-- Every time is strictly before `τ_k` for `k` large enough. The path of `A` need not be
right-continuous. -/
theorem eventually_lt_controlTime (hA_mono : Monotone (A · ω))
    (hV : ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) (t : ι) :
    ∀ᶠ k in atTop, t < controlTime A V k ω := by
  -- it suffices that the path is less than `k` at a time `b > t`, or at `t` if `t` is maximal
  obtain ⟨b, hb⟩ : ∃ b, t < b ∨ b = t ∧ IsMax t := by
    by_cases ht : IsMax t
    · exact ⟨t, .inr ⟨rfl, ht⟩⟩
    · exact (not_isMax_iff.1 ht).imp fun _ ↦ .inl
  filter_upwards [ENNReal.tendsto_nat_nhds_top.eventually
    (eventually_gt_nhds (controlBound_ne_top_iff.2 (hV b)).lt_top)] with k hk
  have h_lt {s : ι} (hs : (k : ℝ≥0∞) ≤ controlBound A V s ω) : b < s :=
    (monotone_controlBound hA_mono).reflect_lt (hk.trans_le hs)
  rcases hb with hb | ⟨rfl, hb⟩
  · exact (WithTop.coe_lt_coe.2 hb).trans_le
      (Function.le_hittingAfter fun s _ hs ↦ WithTop.coe_le_coe.2 (h_lt hs).le)
  · rw [controlTime_def, Function.hittingAfter_eq_top_iff.2 fun s _ hs ↦ hb.not_lt (h_lt hs)]
    exact WithTop.coe_lt_top b

section Stopping

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} (hA : Adapted 𝓕 A)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hV_prog : IsStronglyProgressive 𝓕 V)
  (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)

include hA hA_mono hA_rc hV_prog hV

/-- The localizing times `τ_k` are stopping times, for the original filtration. -/
theorem isStoppingTime_controlTime (k : ℕ) : IsStoppingTime 𝓕 (controlTime A V k) :=
  (adapted_controlBound hA hA_mono hA_rc hV_prog).isStoppingTime_hittingAfter_of_monotone
    (fun ω ↦ monotone_controlBound (hA_mono ω))
    (fun ω ↦ isRightContinuous_controlBound (hA_rc ω) (hV ω)) isClosed_Ici (IsUpperSet.Ici _) _

/-- The localizing times `τ_k` form a localizing sequence, for every measure. -/
theorem isLocalizingSequence_controlTime (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (controlTime A V) P :=
  (adapted_controlBound hA hA_mono hA_rc hV_prog).isLocalizingSequence_hittingAfter_Ici
    (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.1
      (isRightContinuous_controlBound (hA_rc ω) (hV ω)))
    (fun ω ↦ monotone_controlBound (hA_mono ω)) P
    (ae_of_all _ fun ω t ↦ controlBound_ne_top_iff.2 (hV ω t)) ENNReal.tendsto_nat_nhds_top
    Nat.mono_cast ⊥

end Stopping

end Time

end TauCeti
