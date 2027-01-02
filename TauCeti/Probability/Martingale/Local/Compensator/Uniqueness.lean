/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Compensator.Doleans
import TauCeti.Probability.Martingale.Local.FiniteVariation
import TauCeti.Probability.Martingale.Local.Stability

/-!
# Uniqueness of compensators

A process has at most one compensator, up to indistinguishability: the difference of two
compensators is a predictable local martingale of finite variation vanishing at `⊥`, hence zero.
This file deduces the values of the chosen compensator `ProbabilityTheory.compensator` and its
behaviour under linear operations.

The processes take values in a Banach space, the filtration is σ-finite and no usual conditions are
imposed on it. The time index is a conditionally complete linear order with a least element and a
second-countable order topology, such as `ℕ`, `ℝ≥0` or a compact interval. The statements about
Doléans measures are for real processes and a finite measure.

## Main statements

* `ProbabilityTheory.IsPredictableCompensator.indist`: two compensators of a process are
  indistinguishable.
* `ProbabilityTheory.IsPredictableCompensator.compensator_indist`: every compensator of `A` is
  indistinguishable from `compensator A 𝓕 P`.
* `ProbabilityTheory.IsLocalMartingale.compensator_indist_of_isStronglyPredictable`: a predictable
  process `C` of finite and locally integrable variation, almost surely zero at `⊥` and with `A - C`
  a local martingale, is indistinguishable from `compensator A 𝓕 P`.
* `MeasureTheory.IsStronglyPredictable.compensator_indist_sub_bot`: a predictable process `A` of
  finite and locally integrable variation has compensator `A - A ⊥`.
* `MeasureTheory.StronglyAdapted.compensator_indist_predictablePart`: in discrete time, the
  compensator of an adapted process with integrable increments is the predictable part of its Doob
  decomposition.
* `ProbabilityTheory.compensator_const_smul`, `ProbabilityTheory.compensator_neg`: the chosen
  compensator commutes with scalar multiples and negation, whether or not a compensator exists.
* `ProbabilityTheory.compensator_add_isLocalMartingale`: adding a local martingale to a process
  does not change its chosen compensator.
* `ProbabilityTheory.IsPredictableCompensator.compensator_add`,
  `ProbabilityTheory.IsPredictableCompensator.compensator_sub`,
  `ProbabilityTheory.IsPredictableCompensator.compensator_continuousLinearMap_comp`: for processes
  which have compensators, the chosen compensator commutes with sums, differences and continuous
  linear maps.
* `MeasureTheory.StronglyAdapted.compensator_indist_of_trim_doleansMeasureOfMono_eq`: let `A` be
  adapted, with nondecreasing right-continuous paths and locally integrable variation, and let `C`
  be predictable, with nondecreasing right-continuous paths and almost surely zero at `⊥`. If their
  Doléans measures agree on the predictable σ-algebra, then `compensator A 𝓕 P` is
  indistinguishable from `C`.
* `MeasureTheory.IsStronglyPredictable.indist_of_trim_doleansMeasureOfMono_eq`: let `C` and `D` be
  predictable, with nondecreasing right-continuous paths and almost surely equal at `⊥`, and let `C`
  have locally integrable variation. If their Doléans measures agree on the predictable σ-algebra,
  then `C` and `D` are indistinguishable.

## Provenance

The statements about uniqueness and the chosen compensator are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/Compensator/PredictableVariation.lean`, `BrownianMotion/Compensator/Banach.lean` and
`BrownianMotion/Compensator/Doleans.lean` by Rémy Degenne, declarations `IsCompensator.ae_eq`,
`IsCompensator.compensator_ae_eq`, `IsLocalMartingale.compensator_eq_zero`,
`IsLocalMartingale.compensator_eq_of_isStronglyPredictable`,
`HasLocallyIntegrableVariation.compensator_eq_sub_bot_of_isStronglyPredictable`, `compensator_add`,
`compensator_sub`, `compensator_const_smul`, `compensator_neg`,
`compensator_continuousLinearMap_comp` and
`HasLocallyIntegrableVariation.compensator_eq_of_doleansMeasureOfMono_eq`. The linearity statements
there ask the processes to have finite and locally integrable variation and the values to lie in a
space with the Radon–Nikodym property; here they ask only for the compensators to exist, or nothing.

## References

* J. Jacod, A. N. Shiryaev, *Limit theorems for stochastic processes*, second edition, Springer,
  2003, Chapter I, §3b.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §14 and §15.
-/

public section

open MeasureTheory Set TauCeti

namespace ProbabilityTheory

variable {ι Ω E F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ}

section Banach

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [SigmaFiniteFiltration P 𝓕] {A B C D M : ι → Ω → E}

/-! ### Uniqueness -/

/-- Let `C` be a compensator of `A`, and let `D` be a predictable process with paths of locally
bounded variation, almost surely zero at `⊥`. If `A - D` is a local martingale, then `C` and `D` are
indistinguishable. Neither right continuity nor local integrability of the variation of `D` is
assumed. -/
theorem IsPredictableCompensator.indist_of_isLocalMartingale_sub
    (hC : IsPredictableCompensator A C 𝓕 P) (hD : IsStronglyPredictable 𝓕 D)
    (hD_var : ∀ ω, LocallyBoundedVariationOn (D · ω) univ) (hD_bot : D ⊥ =ᵐ[P] 0)
    (hM : IsLocalMartingale (A - D) 𝓕 P) : C ≡ᵐ[P] D := by
  have h : IsLocalMartingale (C - D) 𝓕 P := by
    simpa only [sub_sub_sub_cancel_left] using hM.sub hC.isLocalMartingale_sub
  exact h.indist_of_isStronglyPredictable_sub (hC.isStronglyPredictable.sub hD)
    hC.hasFiniteVariation.locallyBoundedVariationOn hD_var
    (by rw [hC.bot_eq_zero]; exact hD_bot.symm)

/-- **Uniqueness of compensators**: two compensators of a process are indistinguishable. -/
theorem IsPredictableCompensator.indist (hC : IsPredictableCompensator A C 𝓕 P)
    (hD : IsPredictableCompensator A D 𝓕 P) : C ≡ᵐ[P] D :=
  hC.indist_of_isLocalMartingale_sub hD.isStronglyPredictable
    hD.hasFiniteVariation.locallyBoundedVariationOn (by rw [hD.bot_eq_zero])
    hD.isLocalMartingale_sub

/-! ### The chosen compensator -/

/-- Every compensator of `A` is indistinguishable from `compensator A 𝓕 P`. -/
theorem IsPredictableCompensator.compensator_indist (hC : IsPredictableCompensator A C 𝓕 P) :
    compensator A 𝓕 P ≡ᵐ[P] C :=
  hC.isPredictableCompensator_compensator.indist hC

/-- The compensator of a local martingale is indistinguishable from zero. -/
theorem IsLocalMartingale.compensator_indist_zero (hM : IsLocalMartingale M 𝓕 P) :
    compensator M 𝓕 P ≡ᵐ[P] 0 :=
  hM.isPredictableCompensator_zero.compensator_indist

/-- Let `C` be a predictable process of finite and locally integrable variation, almost surely zero
at `⊥`. If `A - C` is a local martingale, then `compensator A 𝓕 P` is indistinguishable from `C`.
Unlike `ProbabilityTheory.IsPredictableCompensator.compensator_indist`, this does not ask `C` to
vanish at `⊥` for every `ω`. -/
theorem IsLocalMartingale.compensator_indist_of_isStronglyPredictable
    (hM : IsLocalMartingale (A - C) 𝓕 P) (hC : IsStronglyPredictable 𝓕 C)
    (hC_fv : HasFiniteVariation C) (hC_int : HasLocallyIntegrableVariation C 𝓕 P)
    (hC_bot : C ⊥ =ᵐ[P] 0) : compensator A 𝓕 P ≡ᵐ[P] C := by
  have h := (hC.isPredictableCompensator_sub_bot hC_fv hC_int).add_isLocalMartingale hM
  rw [add_sub_cancel] at h
  filter_upwards [h.compensator_indist, hC_bot] with ω hω h0 t
  simp [hω t, h0]

/-- A predictable process `A` of finite and locally integrable variation has compensator
`A - A ⊥`, up to indistinguishability. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.compensator_indist_sub_bot
    (hA : IsStronglyPredictable 𝓕 A) (hA_fv : HasFiniteVariation A)
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) :
    compensator A 𝓕 P ≡ᵐ[P] (A - fun _ ↦ A ⊥) :=
  (hA.isPredictableCompensator_sub_bot hA_fv hA_int).compensator_indist

/-- In discrete time, the compensator of an adapted process with integrable increments is the
predictable part of its Doob decomposition. -/
theorem _root_.MeasureTheory.StronglyAdapted.compensator_indist_predictablePart
    {𝓕 : Filtration ℕ mΩ} [SigmaFiniteFiltration P 𝓕] {A : ℕ → Ω → E}
    (hA : StronglyAdapted 𝓕 A) (hA_int : ∀ n, Integrable (A (n + 1) - A n) P) :
    compensator A 𝓕 P ≡ᵐ[P] predictablePart A 𝓕 P := by
  -- Apply the compensator theorem to `A - A 0`, which has the same predictable part as `A`.
  have hB : StronglyAdapted 𝓕 (A - fun _ ↦ A 0) := fun n ↦
    (hA n).sub ((hA 0).mono (𝓕.mono n.zero_le))
  have hB_int (n : ℕ) : Integrable ((A - fun _ ↦ A 0 : ℕ → Ω → E) n) P := by
    rw [show (A - fun _ ↦ A 0 : ℕ → Ω → E) n = ∑ k ∈ Finset.range n, (A (k + 1) - A k) from
      (Finset.sum_range_sub A n).symm]
    exact integrable_finsetSum' _ fun k _ ↦ hA_int k
  have hBA : predictablePart (A - fun _ ↦ A 0) 𝓕 P = predictablePart A 𝓕 P := by
    ext1 n
    simp only [predictablePart, Pi.sub_apply, sub_sub_sub_cancel_right]
  -- Then add back the constant local martingale `A 0`.
  have h := (hB.isPredictableCompensator_predictablePart hB_int).add_isLocalMartingale
    (isLocalMartingale_const_of_stronglyMeasurable (hA 0))
  rw [sub_add_cancel, hBA] at h
  exact h.compensator_indist

/-! ### Linear operations -/

/-- The compensator of `c • A` is `c` times the compensator of `A`, whether or not `A` has one. -/
theorem compensator_const_smul (c : ℝ) (A : ι → Ω → E) :
    compensator (c • A) 𝓕 P ≡ᵐ[P] c • compensator A 𝓕 P := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [zero_smul] using isLocalMartingale_zero.compensator_indist_zero
  by_cases h : ∃ C, IsPredictableCompensator A C 𝓕 P
  · exact ((isPredictableCompensator_compensator_of_exists h).const_smul c).compensator_indist
  have h' : ¬ ∃ C, IsPredictableCompensator (c • A) C 𝓕 P := fun ⟨C, hC⟩ ↦
    h ⟨c⁻¹ • C, by simpa only [inv_smul_smul₀ hc] using hC.const_smul c⁻¹⟩
  rw [compensator_of_not_exists h, compensator_of_not_exists h', smul_zero]

/-- The compensator of `-A` is minus the compensator of `A`, whether or not `A` has one. -/
theorem compensator_neg (A : ι → Ω → E) :
    compensator (-A) 𝓕 P ≡ᵐ[P] -compensator A 𝓕 P := by
  simpa only [neg_smul, one_smul] using compensator_const_smul (P := P) (𝓕 := 𝓕) (-1) A

/-- Adding a local martingale to a process does not change its compensator. -/
theorem compensator_add_isLocalMartingale (A : ι → Ω → E) (hM : IsLocalMartingale M 𝓕 P) :
    compensator (A + M) 𝓕 P ≡ᵐ[P] compensator A 𝓕 P := by
  by_cases h : ∃ C, IsPredictableCompensator A C 𝓕 P
  · exact ((isPredictableCompensator_compensator_of_exists h).add_isLocalMartingale
      hM).compensator_indist
  have h' : ¬ ∃ C, IsPredictableCompensator (A + M) C 𝓕 P := fun ⟨C, hC⟩ ↦
    h ⟨C, by simpa only [add_neg_cancel_right] using hC.add_isLocalMartingale hM.neg⟩
  rw [compensator_of_not_exists h, compensator_of_not_exists h']

namespace IsPredictableCompensator

/-- If `A` and `B` have compensators, then the compensator of `A + B` is the sum of their
compensators. -/
theorem compensator_add (hC : IsPredictableCompensator A C 𝓕 P)
    (hD : IsPredictableCompensator B D 𝓕 P) :
    compensator (A + B) 𝓕 P ≡ᵐ[P] compensator A 𝓕 P + compensator B 𝓕 P :=
  (hC.isPredictableCompensator_compensator.add
    hD.isPredictableCompensator_compensator).compensator_indist

/-- If `A` and `B` have compensators, then the compensator of `A - B` is the difference of their
compensators. -/
theorem compensator_sub (hC : IsPredictableCompensator A C 𝓕 P)
    (hD : IsPredictableCompensator B D 𝓕 P) :
    compensator (A - B) 𝓕 P ≡ᵐ[P] compensator A 𝓕 P - compensator B 𝓕 P :=
  (hC.isPredictableCompensator_compensator.sub
    hD.isPredictableCompensator_compensator).compensator_indist

/-- If `A` has a compensator and `L` is a continuous linear map between Banach spaces, then the
compensator of `L ∘ A` is `L` applied to the compensator of `A`. -/
theorem compensator_continuousLinearMap_comp (hC : IsPredictableCompensator A C 𝓕 P)
    (L : E →L[ℝ] F) :
    compensator (fun t ω ↦ L (A t ω)) 𝓕 P ≡ᵐ[P] fun t ω ↦ L (compensator A 𝓕 P t ω) :=
  (hC.isPredictableCompensator_compensator.continuousLinearMap_comp L).compensator_indist

end IsPredictableCompensator

end Banach

/-! ### Doléans measures -/

section Doleans

variable [MeasurableSpace ι] [BorelSpace ι] [IsFiniteMeasure P] {A C D : ι → Ω → ℝ}

/-- Let `A` be adapted, with nondecreasing right-continuous paths and locally integrable variation,
and let `C` be predictable, with nondecreasing right-continuous paths and almost surely zero at `⊥`.
If the Doléans measures of `A` and `C` agree on the predictable σ-algebra, then `compensator A 𝓕 P`
is indistinguishable from `C`. -/
theorem _root_.MeasureTheory.StronglyAdapted.compensator_indist_of_trim_doleansMeasureOfMono_eq
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_int : HasLocallyIntegrableVariation A 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_bot : C ⊥ =ᵐ[P] 0)
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono C).trim 𝓕.predictable_le_prod) :
    compensator A 𝓕 P ≡ᵐ[P] C := by
  -- `C - C ⊥` vanishes at `⊥` everywhere, and has the same Doléans measure as `C`.
  have h' : IsPredictableCompensator A (C - fun _ ↦ C ⊥) 𝓕 P :=
    hA.isPredictableCompensator_of_trim_doleansMeasureOfMono_eq hA_mono hA_rc hA_int
      (hC.sub (isStronglyPredictable_const_bot (hC.stronglyMeasurable_apply ⊥)))
      (fun ω _ _ hst ↦ sub_le_sub_right (hC_mono ω hst) _)
      ((hasFiniteVariation_of_monotone hC_mono hC_rc).sub_const (C ⊥)).isRightContinuous
      (sub_self _) (h.trans (by simp only [← Measure.doleansMeasureOfMono_sub_const P C (C ⊥),
        Pi.sub_def]))
  filter_upwards [h'.compensator_indist, hC_bot] with ω hω h0 t
  simp [hω t, h0]

/-- Let `C` and `D` be predictable processes with nondecreasing right-continuous paths which are
almost surely equal at `⊥`, and let `C` have locally integrable variation. If the Doléans measures
of `C` and `D` agree on the predictable σ-algebra, then `C` and `D` are indistinguishable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.indist_of_trim_doleansMeasureOfMono_eq
    (hC : IsStronglyPredictable 𝓕 C) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_int : HasLocallyIntegrableVariation C 𝓕 P)
    (hD : IsStronglyPredictable 𝓕 D) (hD_mono : ∀ ω, Monotone (D · ω))
    (hD_rc : ∀ ω, IsRightContinuous (D · ω)) (h_bot : C ⊥ =ᵐ[P] D ⊥)
    (h : (P.doleansMeasureOfMono C).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono D).trim 𝓕.predictable_le_prod) :
    C ≡ᵐ[P] D := by
  -- The compensator of `C` is both `C - C ⊥` and `D - D ⊥`.
  have hC_adapted : StronglyAdapted 𝓕 C := hC.stronglyMeasurable_apply
  have hCD : compensator C 𝓕 P ≡ᵐ[P] (D - fun _ ↦ D ⊥) :=
    hC_adapted.compensator_indist_of_trim_doleansMeasureOfMono_eq hC_mono hC_rc hC_int
      (hD.sub (isStronglyPredictable_const_bot (hD.stronglyMeasurable_apply ⊥)))
      (fun ω _ _ hst ↦ sub_le_sub_right (hD_mono ω hst) _)
      ((hasFiniteVariation_of_monotone hD_mono hD_rc).sub_const (D ⊥)).isRightContinuous
      (.of_eq (sub_self _)) (h.trans (by
        simp only [← Measure.doleansMeasureOfMono_sub_const P D (D ⊥), Pi.sub_def]))
  filter_upwards [hCD,
    hC.compensator_indist_sub_bot (hasFiniteVariation_of_monotone hC_mono hC_rc) hC_int, h_bot]
    with ω hD' hC' h0 t
  have ht := (hC' t).symm.trans (hD' t)
  simp only [Pi.sub_apply, h0] at ht
  exact sub_left_inj.1 ht

end Doleans

end ProbabilityTheory
