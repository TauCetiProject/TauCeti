/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.GoodIntegrator.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.LevelLocalizer

/-!
# Elementary integrals of controlled processes are bounded in probability

Let `A` be a control process of `X` for a continuous bilinear map `B`
(`ContinuousLinearMap.IsControlProcess`), for a time index which is a second countable,
conditionally complete linear order with a least element, its order topology and its Borel
σ-algebra. If every `X t` is almost everywhere strongly measurable and `P` is finite, this file
proves that `X` is a good integrator for `B` (`ContinuousLinearMap.IsGoodIntegrator`): at every time
`t`, the elementary integrals `(V ●[B] X) t` of the simple processes `V` with `‖V‖ ≤ 1` are bounded
in probability.

The proof localizes at the first time `σ` at which `A` reaches a level `k`. Strictly before `σ` the
process `A` is below `k`, even if it jumps above `k` at `σ`, and `(⊥, σ)` has `dA`-mass at most `k`.
The control inequality at `σ` then bounds the elementary integrals before `σ` in `L²`, by
`c ^ 2 * k ^ 2 * P univ`, and Markov's inequality gives an explicit tail estimate. No integrability
of `A` or `X` is needed.

## Main statements

Time is a second countable, conditionally complete linear order with a least element, its order
topology and its Borel σ-algebra.

* `ContinuousLinearMap.IsControlProcess.measure_le_eNorm_integral_le`: if every `X t` is
  almost everywhere strongly measurable, then for `‖V‖ ≤ c` and `r ≠ 0`,
  `P(r ≤ ‖(V ●[B] X)_t‖) ≤ P(k ≤ A_t) + c² k² P(Ω) / r²`.
* `ContinuousLinearMap.IsControlProcess.isGoodIntegrator`: if every `X t` is almost everywhere
  strongly measurable and `P` is finite, then `X` is a good integrator.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).

## Provenance

The bound of the mass of `(⊥, τ)` and the localization argument are also formalized in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `BrownianMotion/Integral/ControlMeasure.lean` and
`BrownianMotion/BichtelerDellacherie/GoodIntegrator.lean`. The explicit tail estimate and the
proofs here were written for this file.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ}

namespace IsControlProcess

/-- **Tail estimate for elementary integrals.** Let time be a second countable, conditionally
complete linear order with a least element, its order topology and its Borel σ-algebra. Let `A` be a
control process of `X`, let every `X t` be almost everywhere strongly measurable, and let `V` be a
simple process with `‖V‖ ≤ c`. For every level `k` of `A` and every threshold `r ≠ 0` in `[0, ∞]`,
`P(r ≤ ‖(V ●[B] X)_t‖) ≤ P(k ≤ A_t) + c² k² P(Ω) / r²`. -/
theorem measure_le_eNorm_integral_le (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (V : SimpleProcess E 𝓕) {c : ℝ≥0∞}
    (hV : ∀ᵐ ω ∂P, ∀ s, ‖V s ω‖ₑ ≤ c) (t : ι) (k : ℝ) {r : ℝ≥0∞} (hr : r ≠ 0) :
    P {ω | r ≤ ‖(V ●[B] X) t ω‖ₑ} ≤
      P {ω | k ≤ A t ω} + c ^ 2 * ENNReal.ofReal k ^ 2 * P univ / r ^ 2 := by
  rcases eq_or_ne r ∞ with rfl | hr'
  · simp
  let σ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (A · ω) (Ici k) ⊥
  have hA_rc (ω : Ω) (s : ι) : ContinuousWithinAt (A · ω) (Ici s) s :=
    isRightContinuous_iff_continuousWithinAt_Ici.1 (hA.isRightContinuous ω) s
  have hσ : IsStoppingTime 𝓕 σ :=
    hA.adapted.isStoppingTime_hittingAfter_of_monotone hA.monotone hA.isRightContinuous
      isClosed_Ici (IsUpperSet.Ici k) ⊥
  have hσ_iff (s : ι) (ω : Ω) : (s : WithTop ι) < σ ω ↔ A s ω < k := by
    simpa using (hA.monotone ω).lt_hittingAfter_Ici_iff (n := ⊥) (t := s) (c := k) (hA_rc ω)
  -- before `σ`, the elementary integral is bounded in `L²`
  have h_control : ∫⁻ ω, {ω | A t ω < k}.indicator (fun ω ↦ ‖(V ●[B] X) t ω‖ₑ ^ 2) ω ∂P ≤
      c ^ 2 * ENNReal.ofReal k ^ 2 * P univ := by
    refine (lintegral_mono fun ω ↦ ?_).trans <| (hA.lintegral_iSup_le V hσ).trans <|
      Measure.controlNormSq_le_of_forall_le (ae_of_all _ (hA.nonneg ⊥))
        (ae_of_all _ fun ω s hs ↦ ENNReal.ofReal_le_ofReal ((hσ_iff s ω).1 hs).le)
        (hV.mono fun ω hω s _ _ ↦ hω s)
    refine indicator_apply_le' (fun hω ↦ ?_) fun _ ↦ zero_le
    exact le_iSup₂_of_le t ((hσ_iff t ω).2 hω) le_rfl
  have h_meas : AEMeasurable
      (fun ω ↦ {ω | A t ω < k}.indicator (fun ω ↦ ‖(V ●[B] X) t ω‖ₑ ^ 2) ω) P :=
    ((V.aestronglyMeasurable_integral hX t).eNorm.pow_const 2).indicator
      (𝓕.le t _ (measurableSet_lt (hA.adapted t) measurable_const))
  calc P {ω | r ≤ ‖(V ●[B] X) t ω‖ₑ}
      ≤ P ({ω | k ≤ A t ω} ∪
          {ω | r ^ 2 ≤ {ω | A t ω < k}.indicator (fun ω ↦ ‖(V ●[B] X) t ω‖ₑ ^ 2) ω}) := by
        refine measure_mono fun ω (hω : r ≤ _) ↦ or_iff_not_imp_left.2 fun hk ↦ ?_
        have hk' : ω ∈ {ω | A t ω < k} := by simpa using hk
        rw [mem_ofPred_eq, indicator_of_mem hk']
        gcongr
    _ ≤ P {ω | k ≤ A t ω} +
          P {ω | r ^ 2 ≤ {ω | A t ω < k}.indicator (fun ω ↦ ‖(V ●[B] X) t ω‖ₑ ^ 2) ω} :=
        measure_union_le _ _
    _ ≤ _ := by
        gcongr
        exact (meas_ge_le_lintegral_div h_meas (by simpa using hr) (by finiteness)).trans
          (ENNReal.div_le_div_right h_control _)

/-- **Processes with a control process are good integrators.** Let time be a second countable,
conditionally complete linear order with a least element, its order topology and its Borel
σ-algebra. Let `P` be a finite measure and let every `X t` be almost everywhere strongly measurable.
If `X` has a control process for `B`, then `X` is a good integrator for `B`. -/
theorem isGoodIntegrator [IsFiniteMeasure P] (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) : IsGoodIntegrator B X 𝓕 P := by
  refine isGoodIntegrator_iff_isBoundedInProbabilityAlong.2 fun t ↦
    isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  -- choose a level `k` which `A t` exceeds with probability at most `ε / 2`
  obtain ⟨k, -, hk⟩ := isBoundedInProbabilityAlong_iff.1
    (((hA.adapted t).mono (𝓕.le t) le_rfl).aestronglyMeasurable.isBoundedInProbabilityAlong_const
      (μ := P) (⊤ : Filter Unit)) (ε / 2) (half_pos hε)
  have hk' : P {ω | k + 1 ≤ A t ω} ≤ ENNReal.ofReal (ε / 2) := by
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((ENNReal.le_ofReal_iff_toReal_le (by finiteness) (half_pos hε).le).2
        (eventually_top.1 hk ()))
    exact (lt_add_one k).trans_le (le_trans hω (Real.le_norm_self _))
  -- the bound `D` in `L²` before that level, and a threshold `R` with `D / R ^ 2 ≤ ε / 2`
  set D : ℝ≥0∞ := 1 ^ 2 * ENNReal.ofReal (k + 1) ^ 2 * P univ
  have hD_top : D ≠ ∞ := by finiteness
  set R : ℝ := 1 + D.toReal / (ε / 2)
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hDR : D / ENNReal.ofReal R ^ 2 ≤ ENNReal.ofReal (ε / 2) := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_toReal hD_top, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc D.toReal = ε / 2 * (D.toReal / (ε / 2)) := by field_simp
      _ ≤ ε / 2 * R ^ 2 := by
        gcongr
        exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hR two_ne_zero)
  refine ⟨R, zero_lt_one.trans_le hR, eventually_top.2 fun V ↦ ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  calc P {ω | R < ‖(V.val ●[B] X) t ω‖}
      ≤ P {ω | ENNReal.ofReal R ≤ ‖(V.val ●[B] X) t ω‖ₑ} := measure_mono fun ω hω ↦ by
        simpa only [mem_ofPred_eq, ofReal_norm] using ENNReal.ofReal_le_ofReal (le_of_lt hω)
    _ ≤ P {ω | k + 1 ≤ A t ω} + D / ENNReal.ofReal R ^ 2 :=
        hA.measure_le_eNorm_integral_le hX V.val
          (ae_of_all _ fun ω s ↦ (ofReal_norm _).symm.trans_le
            (ENNReal.ofReal_le_one.2 (V.property s ω)))
          t (k + 1) (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hR)).ne'
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hk' hDR
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end IsControlProcess

end ContinuousLinearMap
