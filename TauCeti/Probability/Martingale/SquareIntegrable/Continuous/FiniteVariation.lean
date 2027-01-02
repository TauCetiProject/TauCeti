/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part
import TauCeti.Probability.Martingale.BilinearNoJumps
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Square-integrable martingales of finite variation, null initially, are purely discontinuous

Let `E` be a Hilbert space. A square-integrable martingale with values in `E`, null at the initial
time and whose paths have bounded variation on every interval `[⊥, t]`, is purely discontinuous: it
is orthogonal in `ℳ²(E)` to the square-integrable martingales without jumps. Without the assumption
on the initial value, its continuous part is constant in time and equal to its initial value.

Consequently the continuous part of a square-integrable martingale does not change when a
square-integrable martingale of finite variation null at the initial time is added to it. This is
why the continuous martingale part of a semimartingale does not depend on its decomposition into a
martingale and a process of finite variation.

The measure is σ-finite on the filtration, and the times form a second-countable linear order with a
first time `⊥`, its order topology and compact closed intervals. The statements about the continuous
part and the purely discontinuous part of a martingale assume that the measure is finite and that
the filtration contains the null sets. The variation of the paths need not be integrable.

## Main statements

* `TauCeti.IsAESquareIntegrable.isPurelyDiscontinuous_of_boundedVariationOn`: a square-integrable
  martingale of finite variation null at the initial time is purely discontinuous.
* `TauCeti.IsAESquareIntegrable.isPurelyDiscontinuous_iff_of_boundedVariationOn`: for a
  square-integrable martingale of finite variation, being purely discontinuous is equivalent to
  being null at the initial time.
* `TauCeti.IsAESquareIntegrable.indist_continuousPart_const_of_boundedVariationOn`,
  `TauCeti.IsAESquareIntegrable.indist_discontinuousPart_of_boundedVariationOn`: the two
  parts of a square-integrable martingale of finite variation.
* `TauCeti.IsAESquareIntegrable.indist_continuousPart_sub_continuousPart_of_boundedVariationOn`: if
  the difference of two square-integrable martingales has finite variation, their continuous parts
  differ by the difference of the initial values.

## References

* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI and Theorem 7.23.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§17, 23.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

namespace TauCeti

namespace IsAESquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {X Y : ι → Ω → E}

/-- **A square-integrable martingale of finite variation, null at the initial time, is purely
discontinuous**, for a measure which is σ-finite on the filtration. -/
theorem isPurelyDiscontinuous_of_boundedVariationOn [SigmaFiniteFiltration P 𝓕]
    (hX : IsAESquareIntegrable X 𝓕 P)
    (hv : ∀ t, ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Set.Icc ⊥ t)) (h0 : X ⊥ =ᵐ[P] 0) :
    IsPurelyDiscontinuous X 𝓕 P := by
  refine hX.mk_mem_orthogonal_continuousSquareIntegrable.1 <|
    (Submodule.mem_orthogonal _ _).2 fun L hL ↦ ?_
  let M := SquareIntegrable.mk X hX
  have hMX : M ≡ᵐ[P] X := SquareIntegrable.coeFn_mk X hX
  have hvM (s t : ι) : ∀ᵐ ω ∂P, BoundedVariationOn (M · ω) (Set.Icc s t) := by
    filter_upwards [hMX, hv t] with ω h hω
    simpa only [h] using hω.mono (Set.Icc_subset_Icc_left bot_le)
  have hLM := L.isSquareIntegrable.martingale.bilin_of_hasNoJumps_of_boundedVariationOn
    M.isSquareIntegrable.martingale (innerSL ℝ) ENNReal.one_lt_two ENNReal.one_lt_two
    L.isSquareIntegrable.memLp_two M.isSquareIntegrable.memLp_two
    (mem_continuousSquareIntegrable.1 hL) hvM
  -- The expectation of `⟪L t, M t⟫` does not depend on `t`, and vanishes at the initial time.
  have hzero (t : ι) : ∫ ω, ⟪L t ω, M t ω⟫_ℝ ∂P = 0 := by
    have h : ∫ ω, ⟪L ⊥ ω, M ⊥ ω⟫_ℝ ∂P = ∫ ω, ⟪L t ω, M t ω⟫_ℝ ∂P := by
      simpa only [setIntegral_univ, innerSL_apply_apply ℝ] using
        hLM.setIntegral_eq (bot_le (a := t)) MeasurableSet.univ
    rw [← h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hMX, h0] with ω h h0
    simp [h ⊥, h0]
  exact tendsto_nhds_unique (L.tendsto_integral_inner M) (by simp [hzero])

/-- For a measure which is σ-finite on the filtration, a square-integrable martingale of finite
variation is purely discontinuous if and only if it almost surely vanishes at the initial time. -/
theorem isPurelyDiscontinuous_iff_of_boundedVariationOn [SigmaFiniteFiltration P 𝓕]
    (hX : IsAESquareIntegrable X 𝓕 P)
    (hv : ∀ t, ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Set.Icc ⊥ t)) :
    IsPurelyDiscontinuous X 𝓕 P ↔ X ⊥ =ᵐ[P] 0 :=
  ⟨fun h ↦ h.ae_bot_eq_zero, hX.isPurelyDiscontinuous_of_boundedVariationOn hv⟩

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- For a finite measure and a filtration which contains the null sets, the continuous part of a
square-integrable martingale of finite variation is constant in time, equal to the initial value of
the martingale, up to indistinguishability. -/
theorem indist_continuousPart_const_of_boundedVariationOn (hX : IsAESquareIntegrable X 𝓕 P)
    (hv : ∀ t, ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Set.Icc ⊥ t)) :
    continuousPart X 𝓕 P ≡ᵐ[P] fun _ ↦ X ⊥ := by
  have hd : IsPurelyDiscontinuous (X - fun _ ↦ X ⊥) 𝓕 P :=
    (hX.sub hX.const_bot).isPurelyDiscontinuous_of_boundedVariationOn
      (fun t ↦ (hv t).mono fun ω h ↦ h.sub <| by
        simp [BoundedVariationOn, eVariationOn.constant_on]) (ae_of_all _ fun ω ↦ by simp)
  exact (hd.indist_continuousPart hX.const_bot (ae_of_all _ fun ω ↦ hasNoJumps_const _)
    (by rw [add_sub_cancel])).symm

/-- For a finite measure and a filtration which contains the null sets, the purely discontinuous
part of a square-integrable martingale of finite variation is its increment from the initial time,
up to indistinguishability. -/
theorem indist_discontinuousPart_of_boundedVariationOn (hX : IsAESquareIntegrable X 𝓕 P)
    (hv : ∀ t, ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Set.Icc ⊥ t)) :
    TauCeti.discontinuousPart X 𝓕 P ≡ᵐ[P] X - fun _ ↦ X ⊥ := by
  rw [discontinuousPart_def]
  exact (Indistinguishable.refl P X).sub (hX.indist_continuousPart_const_of_boundedVariationOn hv)

/-- **The continuous part sees only the initial value of a martingale of finite variation.** For a
finite measure and a filtration which contains the null sets, if the difference of two
square-integrable martingales has finite variation, then their continuous parts differ by the
difference of the initial values, constant in time. In particular they are indistinguishable if the
initial values agree almost surely. -/
theorem indist_continuousPart_sub_continuousPart_of_boundedVariationOn
    (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P)
    (hv : ∀ t, ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ X s ω - Y s ω) (Set.Icc ⊥ t)) :
    continuousPart X 𝓕 P - continuousPart Y 𝓕 P ≡ᵐ[P] fun _ ↦ X ⊥ - Y ⊥ :=
  (continuousPart_sub hX hY).symm.trans
    ((hX.sub hY).indist_continuousPart_const_of_boundedVariationOn hv)

end IsAESquareIntegrable

end TauCeti
