/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.GoodIntegrator.Basic
public import TauCeti.Probability.Process.SimpleProcess.NormalForm
public import TauCeti.Probability.Process.StoppedProcessBefore
import TauCeti.Probability.Process.GoodIntegrator.Maximal
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Stopped good integrators

Let `X` be an adapted good integrator and let `τ` be a random time, which need not be a stopping
time, nor even be measurable. This file shows that the process `X^τ` stopped at `τ` is a good
integrator if the paths of `X` are right-continuous, and that the process `X^{τ-}` stopped strictly
before `τ` is one if the paths of `X` are càdlàg and the measure is finite. The latter is the
process to which one reduces in order to work with bounded processes: a càdlàg process stopped
strictly before the first time at which its norm exceeds a level is bounded, whatever the size of
its jump at that time.

Both results rest on the maximal inequality for the elementary integral. For `X^τ` this is because
`V ●[B] X^τ = (V ●[B] X)^τ`. For `X^{τ-}`, the elementary integral of `V` at time `T` is, along each
path, the value of `V ●[B] X` at a time of a finite set which depends only on `V` and `T`, up to a
single increment of `X^{τ-}` paired with a value of `V`
(`TauCeti.SimpleProcess.exists_norm_integral_stoppedProcessBefore_sub_le`).

## Main statements

* `TauCeti.IsGoodIntegrator.stoppedProcess`: `X^τ` is a good integrator.
* `TauCeti.IsGoodIntegrator.stoppedProcessBefore_of_norm_le`: `X^{τ-}` is a good integrator if it is
  almost surely bounded, uniformly on each `[⊥, t]`. No topology on the time index, no path
  regularity and no hypothesis on the measure are needed.
* `TauCeti.IsGoodIntegrator.stoppedProcessBefore`: for a finite measure and càdlàg paths, `X^{τ-}`
  is a good integrator.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).

## Provenance

That `X^{τ-}` is a good integrator if it is bounded is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/Theorem.lean` by Rémy Degenne. The decomposition of the
integral at the last grid time before `τ` is the same; the proofs here were written for this file.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

open scoped SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
  {𝓕 : Filtration ι mΩ} {P : Measure Ω}

/-- An adapted good integrator with almost surely right-continuous paths, stopped at any random
time, is a good integrator. The random time need not be a stopping time, nor be measurable. -/
protected theorem IsGoodIntegrator.stoppedProcess [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hX : IsGoodIntegrator B X 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (τ : Ω → WithTop ι) :
    IsGoodIntegrator B (stoppedProcess X τ) 𝓕 P := by
  refine isGoodIntegrator_iff.2 fun t ε hε ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := hX.exists_measure_lt_iSup_eNorm_integral_le hXa hXrc t hε
  refine ⟨C + 1, fun V hV ↦ (measure_mono fun ω hω ↦ ?_).trans (hC V hV)⟩
  rw [Set.mem_ofPred_eq, ← V.stoppedProcess_integral, stoppedProcess_apply] at hω
  have hle : (min (t : WithTop ι) (τ ω)).untopA ≤ t := WithTop.untopA_le (min_le_left _ _)
  refine lt_of_lt_of_le ?_
    (le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(V ●[B] X) u ω‖ₑ) _ hle)
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₀).2 ((lt_add_one C).trans_le hω)

/-- **The elementary integral against a process stopped strictly before a random time.** Along a
path on which `‖V‖ ≤ 1` and `‖X^{τ-}‖ ≤ c` on `[⊥, T]`, the elementary integral of `V` against
`X^{τ-}` at time `T` differs by at most `2 ‖B‖ c` from the elementary integral of `V` against `X`
at some time `u ≤ T`, which is `⊥`, `T` or an endpoint of `V`. -/
theorem SimpleProcess.exists_norm_integral_stoppedProcessBefore_sub_le (V : SimpleProcess E 𝓕)
    {τ : Ω → WithTop ι} {T : ι} {ω : Ω} {c : ℝ} (hV : ∀ s ≤ T, ‖V s ω‖ ≤ 1)
    (hc : ∀ s ≤ T, ‖stoppedProcessBefore X τ s ω‖ ≤ c) :
    ∃ u ∈ insert ⊥ (insert T (V.endpoints : Set ι)), u ≤ T ∧
      ‖(V ●[B] stoppedProcessBefore X τ) T ω - (V ●[B] X) u ω‖ ≤ 2 * ‖B‖ * c := by
  classical
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc T le_rfl)
  -- before `τ`, the two integrals coincide
  have hbefore {u : ι} (hu : u < τ ω) :
      (V ●[B] stoppedProcessBefore X τ) u ω = (V ●[B] X) u ω :=
    V.integral_apply_congr fun s hs ↦
      stoppedProcessBefore_of_lt ((WithTop.coe_le_coe.2 hs).trans_lt hu)
  rcases lt_or_ge (T : WithTop ι) (τ ω) with hT | hT
  · exact ⟨T, by simp, le_rfl, by rw [hbefore hT, sub_self, norm_zero]; positivity⟩
  -- from `τ` on, the integral against `X^{τ-}` is constant
  have hafter {b : ι} (hb : τ ω ≤ b) (hbT : b ≤ T) :
      (V ●[B] stoppedProcessBefore X τ) T ω = (V ●[B] stoppedProcessBefore X τ) b ω :=
    V.integral_apply_eq_integral_apply_of_forall_eq hbT fun u hbu _ ↦
      (stoppedProcessBefore_of_le (hb.trans (WithTop.coe_le_coe.2 hbu))).trans
        (stoppedProcessBefore_of_le hb).symm
  let D : Finset ι := insert ⊥ (insert T {e ∈ V.endpoints | e ≤ T})
  have hDT : ∀ u ∈ D, u ≤ T := by simp [D]
  have hDV : ∀ u ∈ D, u ∈ insert ⊥ (insert T (V.endpoints : Set ι)) := by
    simp only [D, Finset.mem_insert, Finset.mem_filter, Set.mem_insert_iff, Finset.mem_coe]
    tauto
  rcases (bot_le : ⊥ ≤ τ ω).eq_or_lt with hbot | hbot
  · refine ⟨⊥, by simp, bot_le, ?_⟩
    rw [hafter (b := ⊥) (hbot.symm.trans WithTop.coe_bot.symm).le bot_le]
    simp only [SimpleProcess.integral_bot, Pi.zero_apply, sub_self, norm_zero]
    positivity
  -- `g` and `b` are the consecutive times of `D` around `τ`
  obtain ⟨g, hg, hg_max⟩ := Finset.exists_max_image (D.filter fun u : ι ↦ u < τ ω) id
    ⟨⊥, by simpa [D] using hbot⟩
  obtain ⟨b, hb, hb_min⟩ := Finset.exists_min_image (D.filter fun u : ι ↦ τ ω ≤ u) id
    ⟨T, by simpa [D] using hT⟩
  simp only [Finset.mem_filter, id_eq, and_imp] at hg hg_max hb hb_min
  have hgb : g ≤ b := (WithTop.coe_lt_coe.1 (hg.2.trans_le hb.2)).le
  have hbT : b ≤ T := hDT b hb.1
  refine ⟨g, hDV g hg.1, hDT g hg.1, ?_⟩
  have hgap : ∀ e ∈ V.endpoints, e ∉ Set.Ioo g b := fun e he heb ↦ by
    have heD : e ∈ D := by simp [D, he, (heb.2.trans_le hbT).le]
    rcases lt_or_ge (e : WithTop ι) (τ ω) with h | h
    · exact (hg_max e heD h).not_gt heb.1
    · exact (hb_min e heD h).not_gt heb.2
  rw [hafter hb.2 hbT, ← hbefore hg.2, V.integral_apply_sub_integral_apply _ hgb hgap]
  calc ‖B (V b ω) (stoppedProcessBefore X τ b ω - stoppedProcessBefore X τ g ω)‖
      ≤ ‖B‖ * ‖V b ω‖ * ‖stoppedProcessBefore X τ b ω - stoppedProcessBefore X τ g ω‖ :=
        B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * 1 * (c + c) := by
        gcongr
        · exact hV b hbT
        · exact (norm_sub_le _ _).trans (add_le_add (hc b hbT) (hc g (hgb.trans hbT)))
    _ = 2 * ‖B‖ * c := by ring

namespace IsGoodIntegrator

/-- An adapted good integrator `X`, stopped strictly before a random time `τ`, is a good integrator
if, for every time `t`, the norm of `X^{τ-}` exceeds a large level on `[⊥, t]` with probability as
small as wanted. -/
private theorem stoppedProcessBefore_of_exists_measure_le (hX : IsGoodIntegrator B X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) (τ : Ω → WithTop ι)
    (h : ∀ t, ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ,
      P {ω | ¬ ∀ s ≤ t, ‖stoppedProcessBefore X τ s ω‖ ≤ c} ≤ ε) :
    IsGoodIntegrator B (stoppedProcessBefore X τ) 𝓕 P := by
  refine isGoodIntegrator_iff.2 fun t ε hε ↦ ?_
  obtain ⟨C, hC⟩ := isGoodIntegrator_iff.1 hX t (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨c, hc⟩ := h t (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨C + 2 * ‖B‖ * c, fun V hV ↦ ?_⟩
  have hS : (insert ⊥ (insert t (V.endpoints : Set ι))).Countable :=
    (V.endpoints.countable_toSet.insert t).insert ⊥
  calc P {ω | C + 2 * ‖B‖ * c ≤ ‖(V ●[B] stoppedProcessBefore X τ) t ω‖}
      ≤ P ({ω | ∃ u ∈ insert ⊥ (insert t (V.endpoints : Set ι)), u ≤ t ∧
            C ≤ ‖(V ●[B] X) u ω‖} ∪
          {ω | ¬ ∀ s ≤ t, ‖stoppedProcessBefore X τ s ω‖ ≤ c}) := by
        refine measure_mono fun ω hω ↦ or_iff_not_imp_right.2 fun hω' ↦ ?_
        obtain ⟨u, huS, hut, hu⟩ := V.exists_norm_integral_stoppedProcessBefore_sub_le (B := B)
          (fun s _ ↦ hV s ω) (not_not.1 hω')
        refine ⟨u, huS, hut, ?_⟩
        rw [Set.mem_ofPred_eq] at hω
        linarith [norm_le_norm_add_norm_sub' ((V ●[B] stoppedProcessBefore X τ) t ω)
          ((V ●[B] X) u ω)]
    _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans
        (add_le_add (measure_exists_le_norm_integral_le hXa hC V hV hS) hc)
    _ = ε := ENNReal.add_halves ε

/-- An adapted good integrator `X`, stopped strictly before a random time `τ`, is a good integrator
if `X^{τ-}` is almost surely bounded on each `[⊥, t]`, by a constant which may depend on `t`. The
random time need not be a stopping time, and the paths of `X` are arbitrary. -/
theorem stoppedProcessBefore_of_norm_le (hX : IsGoodIntegrator B X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ι}
    (hc : ∀ t, ∃ c, ∀ᵐ ω ∂P, ∀ s ≤ t, ‖stoppedProcessBefore X τ s ω‖ ≤ c) :
    IsGoodIntegrator B (stoppedProcessBefore X τ) 𝓕 P :=
  hX.stoppedProcessBefore_of_exists_measure_le hXa τ fun t _ _ ↦
    (hc t).imp fun _ hc ↦ (ae_iff.1 hc).le.trans zero_le

/-- For a finite measure, an adapted good integrator with càdlàg paths, stopped strictly before any
random time, is a good integrator. The random time need not be a stopping time, nor be
measurable. -/
protected theorem stoppedProcessBefore {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [IsFiniteMeasure P]
    {X : ι → Ω → F} {𝓕 : Filtration ι mΩ} (hX : IsGoodIntegrator B X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) (hcad : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (τ : Ω → WithTop ι) :
    IsGoodIntegrator B (stoppedProcessBefore X τ) 𝓕 P := by
  refine hX.stoppedProcessBefore_of_exists_measure_le hXa τ fun t ε hε ↦ ?_
  obtain ⟨K, -, hK⟩ := exists_measure_exists_lt_norm_le
    (fun t ↦ ((hXa t).mono (𝓕.le t)).aestronglyMeasurable) hcad t hε
  refine ⟨K, (measure_mono_ae ?_).trans hK⟩
  filter_upwards [hcad] with ω hω h
  by_contra! hle
  refine h fun s hs ↦ ?_
  rcases lt_or_ge (s : WithTop ι) (τ ω) with hsτ | hsτ
  · rw [stoppedProcessBefore_of_lt hsτ]
    exact hle s hs
  · exact norm_stoppedProcessBefore_le hω.tendsto_nhdsLT (hle ⊥ bot_le)
      (fun u hu ↦ hle u ((WithTop.coe_le_coe.1 (hu.le.trans hsτ)).trans hs)) s

end IsGoodIntegrator

end TauCeti
