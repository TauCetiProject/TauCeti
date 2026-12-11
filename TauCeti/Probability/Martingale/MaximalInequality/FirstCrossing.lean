/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OptionalSampling
public import TauCeti.Probability.Process.HittingTime.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The maximal function of a martingale stopped at its first large value

Let `f` be a Banach-valued martingale indexed by `ℕ` and let `τ` be the first time at which
`‖f n‖ₑ > a`. On every `ℱ 0`-measurable set `s`,
`∫⁻_s ⨆ n, ‖f (τ ∧ n)‖ₑ ≤ a μ(s) + liminf_N ∫⁻_s ‖f N‖ₑ`
(`MeasureTheory.Martingale.setLIntegral_iSup_eNorm_stoppedProcess_hittingAfter_le`).
Taking `s` to be the whole space gives the global estimate. In particular, if `a < ∞`, `s` has
finite measure and the integrals of `‖f N‖ₑ` over `s` are bounded, then the maximal function of
the stopped martingale is integrable on `s`.

Before the crossing every norm is at most `a`, and from the crossing on the stopped process is
constant, so the running maximum up to `N` is at most `a + ‖f (τ ∧ N)‖ₑ`. Optional sampling
bounds the integral of the last term over `s` by that of `‖f N‖ₑ`, and monotone convergence
passes to the supremum over all times.

For a finite level `a`, this estimate reduces convergence questions for `L¹`-bounded
martingales, on each `ℱ 0`-measurable set `s` of finite measure, to martingales whose maximal
function is integrable on `s`, since `f` and its stopped process agree wherever every `‖f n‖ₑ`
is at most `a`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Lemma 3.3.12.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

namespace Martingale

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m} {f : ℕ → Ω → E}

/-- Stop a martingale `f` at the first time `τ` at which `‖f n‖ₑ > a`. On every
`ℱ 0`-measurable set `s`, the integrated maximal function of the stopped martingale is at most
`a * μ s` plus the lower limit of the integrated norms of `f` over `s`. -/
theorem setLIntegral_iSup_eNorm_stoppedProcess_hittingAfter_le [SigmaFiniteFiltration μ ℱ]
    (hf : Martingale f ℱ μ) (a : ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet[ℱ 0] s) :
    ∫⁻ ω in s, ⨆ n, ‖stoppedProcess f
        (fun ω ↦ Function.hittingAfter (fun n ↦ ‖f n ω‖ₑ) (Ioi a) 0) n ω‖ₑ ∂μ ≤
      a * μ s + liminf (fun n ↦ ∫⁻ ω in s, ‖f n ω‖ₑ ∂μ) atTop := by
  set τ := fun ω ↦ Function.hittingAfter (fun n ↦ ‖f n ω‖ₑ) (Ioi a) 0
  have hτ : IsStoppingTime ℱ τ :=
    Adapted.isStoppingTime_hittingAfter (u := fun n ω ↦ ‖f n ω‖ₑ)
      (fun n ↦ (hf.stronglyAdapted n).eNorm) measurableSet_Ioi
  have hmeas (N : ℕ) : Measurable fun ω ↦ ‖stoppedProcess f τ N ω‖ₑ :=
    (hf.stronglyAdapted.stronglyMeasurable_stoppedProcess_of_discrete hτ N).eNorm
  -- Optional sampling at the bounded stopping time `min N τ`, whose σ-algebra contains `ℱ 0`.
  have hstop (N : ℕ) :
      ∫⁻ ω in s, ‖stoppedProcess f τ N ω‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f N ω‖ₑ ∂μ := by
    have hτN := (isStoppingTime_const ℱ N).min hτ
    have hle : ∀ ω, min (N : WithTop ℕ) (τ ω) ≤ N := fun ω ↦ min_le_left _ _
    have h0 : ℱ 0 ≤ hτN.measurableSpace := hτN.le_measurableSpace_of_const_le fun ω ↦ zero_le
    have := hτN.sigmaFinite_stopping_time_of_le (μ := μ) hle
    rw [stoppedProcess_eq_stoppedValue]
    exact hf.setLIntegral_eNorm_stoppedValue_le hτN hle (h0 _ hs)
  -- Up to each horizon `N`, the running maximum is at most `a + ‖f (min N τ)‖ₑ`.
  have hmax (N : ℕ) : ∫⁻ ω in s, ⨆ j ≤ N, ‖stoppedProcess f τ j ω‖ₑ ∂μ ≤
      a * μ s + ∫⁻ ω in s, ‖f N ω‖ₑ ∂μ :=
    calc ∫⁻ ω in s, ⨆ j ≤ N, ‖stoppedProcess f τ j ω‖ₑ ∂μ
        ≤ ∫⁻ ω in s, a + ‖stoppedProcess f τ N ω‖ₑ ∂μ :=
          lintegral_mono fun ω ↦ iSup₂_le fun j hj ↦
            (eNorm_stoppedProcess_hittingAfter_le_max f a (Nat.zero_le j) hj ω).trans
              (max_le_add_of_nonneg zero_le zero_le)
      _ = a * μ s + ∫⁻ ω in s, ‖stoppedProcess f τ N ω‖ₑ ∂μ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ a * μ s + ∫⁻ ω in s, ‖f N ω‖ₑ ∂μ := add_le_add le_rfl (hstop N)
  -- Monotone convergence in the horizon, then compare each horizon with all later ones.
  have hmono : Monotone fun N ω ↦ ⨆ j ≤ N, ‖stoppedProcess f τ j ω‖ₑ :=
    fun N N' h ω ↦ biSup_mono fun j hj ↦ hj.trans h
  simp_rw [← biSup_le_eq_iSup (f := fun j ↦ ‖stoppedProcess f τ j _‖ₑ)]
  rw [lintegral_iSup (fun N ↦ .iSup fun j ↦ .iSup fun _ ↦ hmeas j) hmono,
    ← liminf_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine iSup_le fun N ↦ le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  exact (lintegral_mono (hmono hM)).trans (hmax M)

end Martingale

end MeasureTheory
