/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TendstoUcp
public import TauCeti.Probability.StochasticIntegral.ControlProcess.ControlledIntegrator
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Cauchy
import TauCeti.Probability.Process.SimpleProcess.Stopping
import TauCeti.Probability.StochasticIntegral.ControlProcess.Associativity
import TauCeti.Probability.StochasticIntegral.ControlProcess.DominatedConvergence
import TauCeti.Probability.StochasticIntegral.ControlProcess.Extension
import TauCeti.Probability.StochasticIntegral.Extension.BoundedInProbability

/-!
# The Émery topology

A sequence of processes `Y n` converges to `Z` in the Émery topology if `Y n ⊥` converges to `Z ⊥`
in probability and the integrals `∫ K d(Y n - Z)` of the predictable real processes `K` with
`|K| ≤ 1` converge to `0` uniformly on compacts in probability, uniformly in `K`. A *controlled
integrator* (`ContinuousLinearMap.IsControlledIntegrator`) is a process with almost everywhere
strongly measurable values, almost surely right-continuous paths and a control process. If the
differences `Y n - Z` are controlled integrators, then this convergence implies that of `Y n` to `Z`
uniformly on compacts in probability. If `Y n` and `Z` are controlled integrators, then the integral
`∫ H dY` of a bounded predictable real process `H` is continuous in the integrator.

The uniformity in `K` is recorded by the **Émery tail**
`𝓕.emeryTail P X T ε = sup_K P (ε ≤ sup_{t ≤ T} ‖(∫ K dX)_t‖)`.

The integrals are those of `ContinuousLinearMap.stochIntegral` for the scalar multiplication
`ContinuousLinearMap.lsmul ℝ ℝ`, which are meaningful against controlled integrators. The
definitions make sense for all processes, and are unaffected by replacing them by
indistinguishable ones. An integral which is not defined has the value `0`, however, so the theorems
which compare integrals with each other or with the processes assume that the processes involved are
controlled integrators. Their properties then follow from the linearity of the integral in the
integrator, from its compatibility with stopping and with linear maps, and from associativity. Some
statements hold trivially for the processes without a control process, and only assume almost
everywhere strongly measurable values and almost surely right-continuous paths.

## Main definitions

* `MeasureTheory.Filtration.emeryTail 𝓕 P X T ε`: the Émery tail of `X`.
* `MeasureTheory.Filtration.TendstoEmery 𝓕 P Y Z`: the sequence `Y` converges to `Z` in the Émery
  topology.
* `MeasureTheory.Filtration.CauchyEmery 𝓕 P Y`: the sequence `Y` is Cauchy in the Émery topology.

## Main statements

* `MeasureTheory.Filtration.TendstoEmery.tendstoUcp`: if the differences `Y n - Z` are controlled
  integrators, then convergence in the Émery topology implies convergence uniformly on compacts in
  probability. Hence such limits are unique up to indistinguishability
  (`MeasureTheory.Filtration.TendstoEmery.indist`).
* `MeasureTheory.Filtration.TendstoEmery.add`, `sub`, `const_smul`, `continuousLinearMap_comp`,
  `stoppedProcess`: operations which preserve the convergence, for differences of the processes and
  their limits which are controlled integrators. For `const_smul`, and for the second sequence in
  `add` and `sub`, almost everywhere strongly measurable values and almost surely right-continuous
  paths suffice.
* `MeasureTheory.Filtration.TendstoEmery.of_stoppedProcess`: the convergence is local, for
  differences with almost everywhere strongly measurable values and almost surely right-continuous
  paths.
* `MeasureTheory.Filtration.TendstoEmery.tendstoUcp_stochIntegral`, `stochIntegral_lsmul`: if `Y n`
  and `Z` are controlled integrators, then the integral of a bounded predictable real process `H` is
  continuous in the integrator.
* `MeasureTheory.Filtration.CauchyEmery.add`, `sub`, `neg`, `const_smul`,
  `continuousLinearMap_comp`, `stoppedProcess`, `stochIntegral_lsmul`: operations which preserve the
  Cauchy sequences.
* `ContinuousLinearMap.IsControlProcess.tendstoEmery_stochIntegral`,
  `ContinuousLinearMap.tendstoEmery_stochIntegral_of_norm_le`: dominated and bounded convergence in
  the Émery topology for the integrals against a process with almost everywhere strongly measurable
  values and almost surely right-continuous paths; the dominated version also assumes that it has a
  control process.
* `MeasureTheory.Filtration.exists_emeryTail_le`,
  `MeasureTheory.Filtration.CauchyEmery.exists_emeryTail_le`: for a process with almost everywhere
  strongly measurable values and almost surely right-continuous paths, the integrals of the
  predictable real processes `K` with `|K| ≤ 1` are bounded in probability on `[⊥, T]`, uniformly in
  `K`; along a Cauchy sequence of such processes, also uniformly over the sequence.

## References

* M. Émery, *Une topologie sur l'espace des semimartingales*, Séminaire de Probabilités XIII,
  Lecture Notes in Mathematics 721, Springer, 1979, 260–280.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Springer, 2003,
  Section III.6.

## Provenance

The definitions of `TendstoEmery` and `CauchyEmery` follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `BrownianMotion/SemimartingaleIntegral/Emery.lean`. The proofs here were written for this
file.
-/

public section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace MeasureTheory.Filtration

variable {ι Ω G G' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {X X' : ι → Ω → G} {Y Y' : ℕ → ι → Ω → G} {Z Z' : ι → Ω → G} {K : ι → Ω → ℝ} {T : ι}
  {ε δ : ℝ≥0∞}

/-! ### The Émery tail -/

/-- The **Émery tail** of `X` at the time `T` and the level `ε`: the supremum of
`P (ε ≤ sup_{t ≤ T} ‖(∫ K dX)_t‖)` over the predictable real processes `K` with `|K| ≤ 1`. -/
noncomputable def emeryTail (𝓕 : Filtration ι mΩ) (P : Measure Ω) (X : ι → Ω → G) (T : ι)
    (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
    P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω‖ₑ}

/-- The Émery tail is the supremum of `P (ε ≤ sup_{t ≤ T} ‖(∫ K dX)_t‖)` over the predictable real
processes `K` with `|K| ≤ 1`. -/
theorem emeryTail_def : 𝓕.emeryTail P X T ε =
    ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
      P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω‖ₑ} := (rfl)

/-- The Émery tail is at most `a` if and only if, for every predictable real process `K` with
`|K| ≤ 1`, the probability that `sup_{t ≤ T} ‖(∫ K dX)_t‖` reaches `ε` is at most `a`. -/
theorem emeryTail_le_iff {a : ℝ≥0∞} : 𝓕.emeryTail P X T ε ≤ a ↔
    ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K → (∀ t ω, |K t ω| ≤ 1) →
      P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω‖ₑ} ≤ a := by
  simp only [emeryTail, iSup_le_iff]

/-- For a predictable real process `K` with `|K| ≤ 1`, the probability that
`sup_{t ≤ T} ‖(∫ K dX)_t‖` reaches `ε` is at most the Émery tail. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.measure_le_emeryTail
    (hK : IsStronglyPredictable 𝓕 K) (hK1 : ∀ t ω, |K t ω| ≤ 1) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω‖ₑ} ≤ 𝓕.emeryTail P X T ε :=
  emeryTail_le_iff.1 le_rfl K hK hK1

/-- The Émery tail is antitone in the level. -/
theorem antitone_emeryTail : Antitone (𝓕.emeryTail P X T) := fun _ _ h ↦
  emeryTail_le_iff.2 fun _ hK hK1 ↦
    (measure_mono fun _ hω ↦ h.trans hω).trans (hK.measure_le_emeryTail hK1)

/-- The Émery tail is monotone in the time. -/
theorem monotone_emeryTail : Monotone fun T ↦ 𝓕.emeryTail P X T ε := fun _ _ h ↦
  emeryTail_le_iff.2 fun K hK hK1 ↦ by
    refine le_trans (measure_mono fun ω (hω : ε ≤ _) ↦ ?_) (hK.measure_le_emeryTail hK1)
    exact hω.trans (biSup_mono fun _ ht ↦ ht.trans h)

/-- The Émery tail of a process constant in time vanishes at every nonzero level. -/
@[simp]
theorem emeryTail_const (c : Ω → G) (hε : ε ≠ 0) : 𝓕.emeryTail P (fun _ ↦ c) T ε = 0 :=
  nonpos_iff_eq_zero.1 <| emeryTail_le_iff.2 fun K _ _ ↦ by simp [hε]

/-- The Émery tail of the zero process vanishes at every nonzero level. -/
@[simp]
theorem emeryTail_zero (hε : ε ≠ 0) : 𝓕.emeryTail P (0 : ι → Ω → G) T ε = 0 :=
  emeryTail_const 0 hε

/-- The Émery tail only depends on the increments of the process from the time `⊥`, up to
indistinguishability. -/
theorem _root_.ProbabilityTheory.Indistinguishable.emeryTail_congr
    (h : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ X' t ω - X' ⊥ ω) :
    𝓕.emeryTail P X T ε = 𝓕.emeryTail P X' T ε := by
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ measure_congr ?_
  have h_int := h.stochIntegral_congr (B := lsmul ℝ ℝ) (V := K) (𝓕 := 𝓕)
  exact eventuallyEqSet_iff.2 <| h_int.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω]

/-- If all the integrals against `X` vanish, then its Émery tail is the smallest one. -/
private theorem emeryTail_le_of_stochIntegral_eq_zero
    (h : ∀ K : ι → Ω → ℝ, (lsmul ℝ ℝ).stochIntegral K X 𝓕 P = 0) (X' : ι → Ω → G') :
    𝓕.emeryTail P X T ε ≤ 𝓕.emeryTail P X' T ε :=
  emeryTail_le_iff.2 fun K hK hK1 ↦ by
    refine le_trans (measure_mono fun ω (hω : ε ≤ _) ↦ ?_) (hK.measure_le_emeryTail hK1)
    exact hω.trans (by simp [h K])

/-- Without a control process, the Émery tail vanishes at every nonzero level. -/
theorem emeryTail_eq_zero_of_not_exists_isControlProcess
    (h : ¬ ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X A 𝓕 P) (hε : ε ≠ 0) :
    𝓕.emeryTail P X T ε = 0 :=
  nonpos_iff_eq_zero.1 <| (emeryTail_le_of_stochIntegral_eq_zero
    (stochIntegral_eq_zero_of_not_exists_isControlProcess h) (0 : ι → Ω → G)).trans_eq
      (emeryTail_zero hε)

section Controlled

variable [CompleteSpace G] [IsFiniteMeasure P]

/-- A process and its opposite have the same Émery tail. -/
@[simp]
theorem emeryTail_neg (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) :
    𝓕.emeryTail P (-X) T ε = 𝓕.emeryTail P X T ε := by
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ measure_congr ?_
  have h_int := stochIntegral_neg_right (B := lsmul ℝ ℝ) (𝓕 := 𝓕) hX hX_rc K
  exact eventuallyEqSet_iff.2 <| h_int.mono fun ω hω ↦ by
    simp only [mem_ofPred_eq, hω, Pi.neg_apply, eNorm_neg]

/-- The multiple `a • X` has at the level `ε` an Émery tail bounded by the one of `X` at the level
`ε / ‖a‖`. -/
theorem emeryTail_const_smul_le (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) (a : ℝ) (T : ι) (ε : ℝ≥0∞) :
    𝓕.emeryTail P (a • X) T ε ≤ 𝓕.emeryTail P X T (ε / ‖a‖ₑ) := by
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ ?_
  have h_int := stochIntegral_smul_right (B := lsmul ℝ ℝ) (𝓕 := 𝓕) hX hX_rc a K
  have h_comp : (lsmul ℝ ℝ).stochIntegral K (a • X) 𝓕 P ≡ᵐ[P] fun t ω ↦
      (a • ContinuousLinearMap.id ℝ G) ((lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω) :=
    h_int.mono fun ω hω t ↦ by
      simp only [hω t, Pi.smul_apply, smul_apply, ContinuousLinearMap.id_apply]
  refine ((a • ContinuousLinearMap.id ℝ G).measure_le_iSup_eNorm_le_of_indist_comp h_comp T ε).trans
    ((hK.measure_le_emeryTail hK1).trans (antitone_emeryTail (ENNReal.div_le_div_left ?_ _)))
  refine eNorm_le_iff_norm_le.2 ((norm_smul_le _ _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le

/-- Let `X` be a controlled integrator, and let `X'` have almost everywhere strongly measurable
values and almost surely right-continuous paths. Then the Émery tail of `X + X'` at the
level `ε + δ` is at most the sum of the Émery tails of `X` at the level `ε` and of `X'` at the level
`δ`. -/
theorem emeryTail_add_le (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    (hX' : ∀ t, AEStronglyMeasurable (X' t) P)
    (hX'_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X' · ω)) (T : ι) (ε δ : ℝ≥0∞) :
    𝓕.emeryTail P (X + X') T (ε + δ) ≤ 𝓕.emeryTail P X T ε + 𝓕.emeryTail P X' T δ := by
  by_cases hA' : ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X' A 𝓕 P
  swap
  · -- then `X + X'` has no control process either, so all the integrals against it vanish
    have h_sum : ¬ ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess (X + X') A 𝓕 P := fun hA ↦ by
      have hXX' : (lsmul ℝ ℝ).IsControlledIntegrator (X + X') 𝓕 P :=
        ⟨fun t ↦ (hX.aestronglyMeasurable t).add (hX' t), by
          filter_upwards [hX.ae_isRightContinuous, hX'_rc] with ω h h' using h.add h', hA⟩
      exact hA' (add_sub_cancel_left X X' ▸ hXX'.sub hX).exists_isControlProcess
    exact (emeryTail_le_of_stochIntegral_eq_zero
      (stochIntegral_eq_zero_of_not_exists_isControlProcess h_sum) X).trans
        ((antitone_emeryTail le_self_add).trans le_self_add)
  have hX'' : (lsmul ℝ ℝ).IsControlledIntegrator X' 𝓕 P := ⟨hX', hX'_rc, hA'⟩
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ ?_
  have hK' (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hK1 t ω
  have h_int := (hX.isStochIntegrable hK hK').stochIntegral_add_right hX.aestronglyMeasurable
    hX.ae_isRightContinuous (hX''.isStochIntegrable hK hK') hX' hX'_rc
  refine le_trans ?_ <| (measure_union_le _ _).trans <| add_le_add
    (hK.measure_le_emeryTail (ε := ε) (X := X) (T := T) (P := P) hK1)
    (hK.measure_le_emeryTail (ε := δ) (X := X') (T := T) (P := P) hK1)
  refine measure_mono_ae ?_
  filter_upwards [h_int] with ω hω (h_le : ε + δ ≤ _)
  by_contra h_lt
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_lt
  refine h_le.not_gt (lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_)
    (ENNReal.add_lt_add h_lt.1 h_lt.2))
  rw [hω t, Pi.add_apply, Pi.add_apply]
  exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂_of_le t ht le_rfl)
    (le_iSup₂_of_le t ht le_rfl))

/-- Let `X` be a controlled integrator, and let `X'` have almost everywhere strongly measurable
values and almost surely right-continuous paths. Then the Émery tail of `X - X'` at the
level `ε + δ` is at most the sum of the Émery tails of `X` at the level `ε` and of `X'` at the level
`δ`. -/
theorem emeryTail_sub_le (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    (hX' : ∀ t, AEStronglyMeasurable (X' t) P)
    (hX'_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X' · ω)) (T : ι) (ε δ : ℝ≥0∞) :
    𝓕.emeryTail P (X - X') T (ε + δ) ≤ 𝓕.emeryTail P X T ε + 𝓕.emeryTail P X' T δ := by
  simpa only [sub_eq_add_neg, emeryTail_neg hX' hX'_rc] using
    emeryTail_add_le hX (X' := -X') (fun t ↦ (hX' t).neg) (hX'_rc.mono fun _ h ↦ h.neg) T ε δ

/-- For a controlled integrator `X`, the image of `X` by a continuous linear map `L` has at the
level `ε` an Émery tail bounded by the one of `X` at the level `ε / ‖L‖`. -/
theorem emeryTail_continuousLinearMap_comp_le [CompleteSpace G']
    (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P) (L : G →L[ℝ] G') (T : ι) (ε : ℝ≥0∞) :
    𝓕.emeryTail P (fun t ω ↦ L (X t ω)) T ε ≤ 𝓕.emeryTail P X T (ε / ‖L‖ₑ) := by
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ ?_
  have h_int := (hX.isStochIntegrable hK (C := 1) fun t ω ↦ by
    simpa only [Real.norm_eq_abs] using hK1 t ω).stochIntegral_comp_of_intertwining
      hX.aestronglyMeasurable hX.ae_isRightContinuous (B' := lsmul ℝ ℝ) L L fun a x ↦ by simp
  exact (L.measure_le_iSup_eNorm_le_of_indist_comp h_int T ε).trans (hK.measure_le_emeryTail hK1)

/-- Stopping a controlled integrator does not increase its Émery tail. -/
theorem emeryTail_stoppedProcess_le (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    {𝓖 : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓖 τ) :
    𝓕.emeryTail P (stoppedProcess X τ) T ε ≤ 𝓕.emeryTail P X T ε := by
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ le_trans ?_ (hK.measure_le_emeryTail hK1)
  have h_int := (hX.isStochIntegrable hK (C := 1)
    fun t ω ↦ by simpa only [Real.norm_eq_abs] using hK1 t ω).stochIntegral_stoppedProcess_right
      hX.aestronglyMeasurable hX.ae_isRightContinuous hτ
  refine measure_mono_ae ?_
  filter_upwards [h_int] with ω hω (h_le : ε ≤ _)
  refine h_le.trans (iSup₂_le fun t ht ↦ ?_)
  rw [hω t, stoppedProcess_apply]
  exact le_iSup₂_of_le (min (t : WithTop ι) (τ ω)).untopA
    ((WithTop.untopA_le (min_le_left _ _)).trans ht) le_rfl

/-- The Émery tail of `X` is controlled by the one of `X` stopped at a stopping time `τ` and by the
probability that `τ` is smaller than `T`. -/
theorem emeryTail_le_emeryTail_stoppedProcess_add (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) {𝓖 : Filtration ι mΩ} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓖 τ) :
    𝓕.emeryTail P X T ε ≤ 𝓕.emeryTail P (stoppedProcess X τ) T ε + P {ω | τ ω < T} := by
  by_cases hA : ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X A 𝓕 P
  swap
  · exact (emeryTail_le_of_stochIntegral_eq_zero
      (stochIntegral_eq_zero_of_not_exists_isControlProcess hA) _).trans le_self_add
  have hX' : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P := ⟨hX, hX_rc, hA⟩
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ le_trans ?_ <| (measure_union_le _ _).trans <|
    add_le_add_left (hK.measure_le_emeryTail (X := stoppedProcess X τ) (ε := ε) (T := T) hK1) _
  have h_int := (hX'.isStochIntegrable hK (C := 1)
    fun t ω ↦ by simpa only [Real.norm_eq_abs] using hK1 t ω).stochIntegral_stoppedProcess_right
      hX hX_rc hτ
  refine measure_mono_ae ?_
  filter_upwards [h_int] with ω hω (h_le : ε ≤ _)
  by_cases hτT : τ ω < T
  · exact .inr hτT
  refine .inl (h_le.trans (iSup₂_mono fun t ht ↦ ?_))
  rw [hω t, stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 ht).trans (not_lt.1 hτT))]

omit [IsFiniteMeasure P] in
/-- For a controlled integrator `X`, the probability that `sup_{t ≤ T} ‖X_t - X_⊥‖` reaches `ε` is
at most the Émery tail of `X`, since these increments are the integral of the indicator of
`(⊥, T]`. -/
theorem measure_le_iSup_eNorm_sub_bot_le_emeryTail
    (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P) (T : ι) (ε : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖X t ω - X ⊥ ω‖ₑ} ≤ 𝓕.emeryTail P X T ε := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess
  obtain ⟨W, hW, hW_int⟩ := (isStoppingTime_const 𝓕 T).exists_simpleProcess_eq_indicator (G := G)
    (u := T) finite_range_const fun _ ↦ le_rfl
  have hW1 (t : ι) (ω : Ω) : |W t ω| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← Function.uncurry_apply_pair W t ω, hW]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  refine le_trans (measure_mono_ae ?_)
    (W.isStronglyPredictable.measure_le_emeryTail hW1)
  filter_upwards [hA.stochIntegral_simpleProcess hX.aestronglyMeasurable hX.ae_isRightContinuous W]
    with ω hω (h_le : ε ≤ _)
  refine h_le.trans (iSup₂_mono fun t ht ↦ ?_)
  rw [hω t, hW_int,
    stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ι)) (WithTop.coe_le_coe.2 ht)]

/-- For controlled integrators `X` and `X'` and a predictable real process `K` with `|K| ≤ 1`, the
probability that `sup_{t ≤ T} ‖(∫ K dX)_t - (∫ K dX')_t‖` reaches `ε` is at most the Émery tail of
`X - X'`. -/
theorem measure_le_iSup_eNorm_stochIntegral_sub_le_emeryTail
    (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    (hX' : (lsmul ℝ ℝ).IsControlledIntegrator X' 𝓕 P) (hK : IsStronglyPredictable 𝓕 K)
    (hK1 : ∀ t ω, |K t ω| ≤ 1) (T : ι) (ε : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω -
        (lsmul ℝ ℝ).stochIntegral K X' 𝓕 P t ω‖ₑ} ≤ 𝓕.emeryTail P (X - X') T ε := by
  have hK' (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hK1 t ω
  have h_int := (hX.isStochIntegrable hK hK').stochIntegral_sub_right hX.aestronglyMeasurable
    hX.ae_isRightContinuous (hX'.isStochIntegrable hK hK') hX'.aestronglyMeasurable
    hX'.ae_isRightContinuous
  refine le_trans (measure_mono_ae ?_) (hK.measure_le_emeryTail hK1)
  filter_upwards [h_int] with ω hω (h_le : ε ≤ _)
  exact h_le.trans (iSup₂_mono fun t _ ↦ by rw [hω t, Pi.sub_apply, Pi.sub_apply])

/-- The Émery tail of the integral of a predictable process bounded by `1` is at most the Émery
tail of the integrator. -/
theorem emeryTail_stochIntegral_le (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) (hK : IsStronglyPredictable 𝓕 K)
    (hK1 : ∀ t ω, |K t ω| ≤ 1) :
    𝓕.emeryTail P ((lsmul ℝ ℝ).stochIntegral K X 𝓕 P) T ε ≤ 𝓕.emeryTail P X T ε := by
  by_cases h : ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X A 𝓕 P
  swap
  · refine emeryTail_le_of_stochIntegral_eq_zero (fun H ↦ ?_) X
    rw [stochIntegral_eq_zero_of_not_exists_isControlProcess h K]
    exact stochIntegral_const_right _ H (0 : Ω → G) 𝓕 P
  obtain ⟨A, hA⟩ := h
  refine emeryTail_le_iff.2 fun H hH hH1 ↦ ?_
  have hKH1 (t : ι) (ω : Ω) : |H t ω • K t ω| ≤ 1 := by
    rw [smul_eq_mul, abs_mul]
    exact (mul_le_mul (hH1 t ω) (hK1 t ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h_assoc := hA.stochIntegral_lsmul_stochIntegral hX hX_rc
    (hK.isControlIntegrable_of_bound (C := 1) fun t ω ↦ by
      simpa only [Real.norm_eq_abs] using hK1 t ω)
    (K := H) (hH.isControlIntegrable_of_bound (C := 1) fun t ω ↦ by
      simpa only [Real.norm_eq_abs] using hH1 t ω)
  refine le_trans (measure_mono_ae ?_) ((hH.smul hK).measure_le_emeryTail hKH1)
  filter_upwards [h_assoc] with ω hω (h_le : ε ≤ _)
  exact h_le.trans (iSup₂_mono fun t _ ↦ by rw [hω t])

/-- For controlled integrators `X` and `X'` and a predictable real process `H` with `|H| ≤ C`, the
Émery tail of `∫ H dX - ∫ H dX'` at the level `ε` is at most the one of `X - X'` at the level
`ε / max C 1`. -/
private theorem emeryTail_stochIntegral_sub_le (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    (hX' : (lsmul ℝ ℝ).IsControlledIntegrator X' 𝓕 P) {H : ι → Ω → ℝ}
    (hH : IsStronglyPredictable 𝓕 H) {C : ℝ} (hH_le : ∀ t ω, |H t ω| ≤ C) (T : ι) (ε : ℝ≥0∞) :
    𝓕.emeryTail P ((lsmul ℝ ℝ).stochIntegral H X 𝓕 P - (lsmul ℝ ℝ).stochIntegral H X' 𝓕 P) T ε ≤
      𝓕.emeryTail P (X - X') T (ε / ‖max C 1‖ₑ) := by
  have hc : (0 : ℝ) < max C 1 := lt_max_of_lt_right one_pos
  -- rescale `H` to a process `K` with `|K| ≤ 1`
  set K : ι → Ω → ℝ := (max C 1)⁻¹ • H with hK_def
  have hHK : H = max C 1 • K := (smul_inv_smul₀ hc.ne' H).symm
  have hK : IsStronglyPredictable 𝓕 K := hH.const_smul (max C 1)⁻¹
  have hK1 (t : ι) (ω : Ω) : |K t ω| ≤ 1 := by
    rw [hK_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc,
      inv_mul_le_one₀ hc]
    exact (hH_le t ω).trans (le_max_left _ _)
  have hK' (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hK1 t ω
  have hXX' := hX.sub hX'
  have h_int : (lsmul ℝ ℝ).stochIntegral H X 𝓕 P - (lsmul ℝ ℝ).stochIntegral H X' 𝓕 P ≡ᵐ[P]
      max C 1 • (lsmul ℝ ℝ).stochIntegral K (X - X') 𝓕 P := by
    have h_sub := (hX.isStochIntegrable hK hK').stochIntegral_sub_right hX.aestronglyMeasurable
      hX.ae_isRightContinuous (hX'.isStochIntegrable hK hK') hX'.aestronglyMeasurable
      hX'.ae_isRightContinuous
    rw [hHK]
    filter_upwards [h_sub,
      stochIntegral_smul (B := lsmul ℝ ℝ) (𝓕 := 𝓕) hX.aestronglyMeasurable
        hX.ae_isRightContinuous (max C 1) K,
      stochIntegral_smul (B := lsmul ℝ ℝ) (𝓕 := 𝓕) hX'.aestronglyMeasurable
        hX'.ae_isRightContinuous (max C 1) K] with ω h h₁ h₂ t
    simp only [Pi.sub_apply, Pi.smul_apply, h t, h₁ t, h₂ t, smul_sub]
  have h_ctrl := isControlledIntegrator_stochIntegral (B := lsmul ℝ ℝ) (𝓕 := 𝓕)
    hXX'.aestronglyMeasurable hXX'.ae_isRightContinuous K
  rw [Indistinguishable.emeryTail_congr
    (X' := max C 1 • (lsmul ℝ ℝ).stochIntegral K (X - X') 𝓕 P)
    (h_int.mono fun ω hω t ↦ by simp only [hω t, hω ⊥])]
  exact (emeryTail_const_smul_le h_ctrl.aestronglyMeasurable h_ctrl.ae_isRightContinuous
    (max C 1) T ε).trans
      (emeryTail_stochIntegral_le hXX'.aestronglyMeasurable hXX'.ae_isRightContinuous hK hK1)

/-- **The integrals against a controlled integrator are bounded in probability**, uniformly over
the predictable integrands bounded by `1`. -/
theorem exists_emeryTail_le (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) (T : ι) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ a < ∞, 𝓕.emeryTail P X T a ≤ δ := by
  by_cases h : ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X A 𝓕 P
  swap
  · exact ⟨1, ENNReal.one_lt_top,
      (emeryTail_eq_zero_of_not_exists_isControlProcess h one_ne_zero).trans_le zero_le⟩
  obtain ⟨A, hA⟩ := h
  obtain ⟨C, hC⟩ := (hA.isElementaryIntegralExtension_stochIntegral hX hX_rc)
    |>.exists_forall_measure_le_iSup_eNorm_le (Φ := fun _ _ ↦ (1 : ℝ))
      (IsControlIntegrable.const 1) T hδ
  refine ⟨C, ENNReal.coe_lt_top, emeryTail_le_iff.2 fun K hK hK1 ↦ hC K ?_ fun t ω ↦ ?_⟩
  · exact hK.isControlIntegrable_of_bound (C := 1) fun t ω ↦ by
      simpa only [Real.norm_eq_abs] using hK1 t ω
  · simpa only [Real.norm_eq_abs, abs_one] using hK1 t ω

end Controlled

/-! ### Convergence in the Émery topology -/

/-- The processes `Y n` converge to `Z` in the **Émery topology**: `Y n ⊥ → Z ⊥` in probability
and, for every `T` and `ε > 0`, the Émery tail of `Y n - Z` at `T` and `ε` tends to `0`. -/
structure TendstoEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G)
    (Z : ι → Ω → G) : Prop where
  /-- The values at the time `⊥` converge in probability. -/
  tendstoInMeasure_bot : TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥)
  /-- The Émery tails of the differences `Y n - Z` converge to `0`. -/
  tendsto_emeryTail (T : ι) (ε : ℝ≥0∞) : 0 < ε →
    Tendsto (fun n ↦ 𝓕.emeryTail P (Y n - Z) T ε) atTop (𝓝 0)

/-- The processes `Y n` form a **Cauchy sequence in the Émery topology**: the differences of the
values at the time `⊥`, and the Émery tails of the differences `Y n - Y m`, tend to `0` as
`(n, m) → ∞`. Only the differences are integrated. -/
structure CauchyEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G) : Prop where
  /-- The values at the time `⊥` form a Cauchy sequence in probability. -/
  tendsto_measure_edist_bot (ε : ℝ≥0∞) : 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)}) atTop (𝓝 0)
  /-- The Émery tails of the differences `Y n - Y m` converge to `0`. -/
  tendsto_emeryTail (T : ι) (ε : ℝ≥0∞) : 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦ 𝓕.emeryTail P (Y p.1 - Y p.2) T ε) atTop (𝓝 0)

/-- A constant sequence of processes converges in the Émery topology. -/
theorem tendstoEmery_const (Z : ι → Ω → G) : TendstoEmery 𝓕 P (fun _ ↦ Z) Z := by
  refine ⟨tendstoInMeasure_const _, fun T ε hε ↦ ?_⟩
  simp only [sub_self, emeryTail_zero hε.ne', tendsto_const_nhds]

namespace TendstoEmery

/-- Every sequence of indices tending to infinity, in particular every subsequence, preserves the
convergence in the Émery topology. -/
protected theorem comp (h : TendstoEmery 𝓕 P Y Z) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoEmery 𝓕 P (fun n ↦ Y (φ n)) Z :=
  ⟨h.tendstoInMeasure_bot.comp hφ, fun T ε hε ↦ (h.tendsto_emeryTail T ε hε).comp hφ⟩

/-- A limit in the Émery topology of processes vanishing almost surely at the time `⊥` vanishes
almost surely at the time `⊥`. -/
theorem ae_bot_eq_zero (h : TendstoEmery 𝓕 P Y Z) (hY : ∀ n, Y n ⊥ =ᵐ[P] 0) : Z ⊥ =ᵐ[P] 0 :=
  tendstoInMeasure_ae_unique (h.tendstoInMeasure_bot.congr_left hY) (tendstoInMeasure_const _)

/-- Convergence in the Émery topology is unaffected by replacing the processes by
indistinguishable ones. -/
theorem congr_ae (h : TendstoEmery 𝓕 P Y Z) (hYY' : ∀ n, Y n ≡ᵐ[P] Y' n) (hZZ' : Z ≡ᵐ[P] Z') :
    TendstoEmery 𝓕 P Y' Z' := by
  refine ⟨h.tendstoInMeasure_bot.congr (fun n ↦ (hYY' n).mono fun _ hω ↦ hω ⊥)
    (hZZ'.mono fun _ hω ↦ hω ⊥),
    fun T ε hε ↦ (h.tendsto_emeryTail T ε hε).congr fun n ↦ Indistinguishable.emeryTail_congr ?_⟩
  filter_upwards [hYY' n, hZZ'] with ω h₁ h₂ t
  simp only [Pi.sub_apply, h₁ t, h₁ ⊥, h₂ t, h₂ ⊥]

section Controlled

variable [CompleteSpace G] [CompleteSpace G'] [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- **Comparison with ucp.** If the differences `Y n - Z` are controlled integrators, then
convergence of `Y n` to `Z` in the Émery topology implies convergence uniformly on compacts in
probability. -/
theorem tendstoUcp (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) : TendstoUcp P Y Z := by
  -- a difference `Y n - Z` is the sum of its initial value and of its increments from `⊥`
  have h_bot : TendstoUcp P (fun n (_ : ι) ↦ (Y n - Z) ⊥) 0 := tendstoUcp_iff.2 fun T ε hε ↦ by
    have hT : (Iic T).Nonempty := ⟨⊥, bot_le⟩
    refine (h.tendstoInMeasure_bot ε hε).congr fun n ↦ congrArg P <| Set.ext fun ω ↦ ?_
    have h_sup : ⨆ t ≤ T, ‖Y n ⊥ ω - Z ⊥ ω‖ₑ = ‖Y n ⊥ ω - Z ⊥ ω‖ₑ := biSup_const hT
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, h_sup, Pi.sub_apply, eDist_eq_eNorm_sub]
  have h_incr : TendstoUcp P (fun n t ω ↦ (Y n - Z) t ω - (Y n - Z) ⊥ ω) 0 :=
    tendstoUcp_iff.2 fun T ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tendsto_emeryTail T ε hε) (fun _ ↦ zero_le) fun n ↦ by
        simpa only [Pi.zero_apply, sub_zero] using
          measure_le_iSup_eNorm_sub_bot_le_emeryTail (hYZ n) T ε
  have h_sum := (h_bot.add h_incr).add (tendstoUcp_const (P := P) Z)
  have h_eq (n : ℕ) : (fun _ ↦ (Y n - Z) ⊥) + (fun t ω ↦ (Y n - Z) t ω - (Y n - Z) ⊥ ω) + Z =
      Y n := by
    ext t ω
    simp
  simpa only [h_eq, add_zero, zero_add] using h_sum

omit [IsFiniteMeasure P] in
/-- Two limits `Z` and `Z'` of a sequence in the Émery topology are indistinguishable, if the
differences `Y n - Z` and `Y n - Z'` are controlled integrators. -/
protected theorem indist (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z') 𝓕 P) : Z ≡ᵐ[P] Z' :=
  (h.tendstoUcp hYZ).indist (h'.tendstoUcp hYZ')

/-- A sequence converging to `Z` in the Émery topology is Cauchy, if the differences `Y n - Z` are
controlled integrators. -/
theorem cauchyEmery (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) : CauchyEmery 𝓕 P Y := by
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · simpa only [prod_atTop_atTop_eq] using
      h.tendstoInMeasure_bot.tendsto_measure_edist_ge_prod hε
  have h_tail := h.tendsto_emeryTail T _ (ENNReal.half_pos hε.ne')
  have h_lim := (h_tail.comp tendsto_fst).add (h_tail.comp (tendsto_snd (f := atTop)))
  rw [add_zero, prod_atTop_atTop_eq] at h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
    fun p ↦ ?_
  simpa only [Function.comp_apply, sub_sub_sub_cancel_right, ENNReal.add_halves] using
    emeryTail_sub_le (hYZ p.1) (hYZ p.2).aestronglyMeasurable (hYZ p.2).ae_isRightContinuous T
      (ε / 2) (ε / 2)

/-! ### Operations -/

/-- Sums of sequences converging in the Émery topology converge to the sum of the limits, if the
differences `Y n - Z` are controlled integrators and the differences `Y' n - Z'` have almost
everywhere strongly measurable values and almost surely right-continuous paths. -/
protected theorem add (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n t, AEStronglyMeasurable ((Y' n - Z') t) P)
    (hYZ'_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y' n - Z') · ω)) :
    TendstoEmery 𝓕 P (fun n ↦ Y n + Y' n) (Z + Z') := by
  refine ⟨h.tendstoInMeasure_bot.add h'.tendstoInMeasure_bot, fun T ε hε ↦ ?_⟩
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lim := (h.tendsto_emeryTail T _ hε₂).add (h'.tendsto_emeryTail T _ hε₂)
  rw [add_zero] at h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
    fun n ↦ ?_
  simpa only [add_sub_add_comm, ENNReal.add_halves] using
    emeryTail_add_le (hYZ n) (hYZ' n) (hYZ'_rc n) T (ε / 2) (ε / 2)

/-- Continuous linear maps preserve the convergence in the Émery topology, if the differences
`Y n - Z` are controlled integrators. -/
theorem continuousLinearMap_comp (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) (L : G →L[ℝ] G') :
    TendstoEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) (fun t ω ↦ L (Z t ω)) := by
  refine ⟨h.tendstoInMeasure_bot.uniformContinuous_comp L.uniformContinuous, fun T ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T _ (ENNReal.div_pos hε.ne' (eNorm_ne_top (x := L))))
    (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [Pi.sub_def, map_sub] using
    emeryTail_continuousLinearMap_comp_le (hYZ n) L T ε

/-- Multiples by a fixed real number of processes converging in the Émery topology converge to the
multiple of the limit, if the differences `Y n - Z` have almost everywhere strongly measurable
values and almost surely right-continuous paths. -/
protected theorem const_smul (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n t, AEStronglyMeasurable ((Y n - Z) t) P)
    (hYZ_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Z) · ω)) (a : ℝ) :
    TendstoEmery 𝓕 P (fun n ↦ a • Y n) (a • Z) := by
  refine ⟨h.tendstoInMeasure_bot.uniformContinuous_comp (uniformContinuous_const_smul a),
    fun T ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T _ (ENNReal.div_pos hε.ne' (eNorm_ne_top (x := a))))
    (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [smul_sub] using emeryTail_const_smul_le (hYZ n) (hYZ_rc n) a T ε

/-- Opposites of processes converging in the Émery topology converge to the opposite of the limit,
if the differences `Y n - Z` have almost everywhere strongly measurable values and almost surely
right-continuous paths. -/
protected theorem neg (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n t, AEStronglyMeasurable ((Y n - Z) t) P)
    (hYZ_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Z) · ω)) :
    TendstoEmery 𝓕 P (fun n ↦ -Y n) (-Z) := by
  simpa only [neg_smul, one_smul] using h.const_smul hYZ hYZ_rc (-1)

/-- Differences of sequences converging in the Émery topology converge to the difference of the
limits, if the differences `Y n - Z` are controlled integrators and the differences `Y' n - Z'` have
almost everywhere strongly measurable values and almost surely right-continuous paths. -/
protected theorem sub (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n t, AEStronglyMeasurable ((Y' n - Z') t) P)
    (hYZ'_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y' n - Z') · ω)) :
    TendstoEmery 𝓕 P (fun n ↦ Y n - Y' n) (Z - Z') := by
  have h_neg (n : ℕ) : -Y' n - -Z' = -(Y' n - Z') := by rw [neg_sub_neg, neg_sub]
  have h_meas (n : ℕ) (t : ι) : AEStronglyMeasurable ((-Y' n - -Z') t) P := by
    rw [h_neg]
    exact (hYZ' n t).neg
  have h_rc (n : ℕ) : ∀ᵐ ω ∂P, _root_.IsRightContinuous ((-Y' n - -Z') · ω) := by
    rw [h_neg]
    exact (hYZ'_rc n).mono fun _ h ↦ h.neg
  simpa only [sub_eq_add_neg] using h.add (h'.neg hYZ' hYZ'_rc) hYZ h_meas h_rc

/-! ### Stopping and locality -/

/-- Stopping at a stopping time preserves the convergence in the Émery topology, if the differences
`Y n - Z` are controlled integrators. -/
protected theorem stoppedProcess (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) {𝓖 : Filtration ι mΩ}
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓖 τ) :
    TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) τ) (stoppedProcess Z τ) := by
  refine ⟨by simpa only [stoppedProcess_bot] using h.tendstoInMeasure_bot, fun T ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T ε hε) (fun _ ↦ zero_le) fun n ↦ ?_
  rw [← stoppedProcess_sub]
  exact emeryTail_stoppedProcess_le (hYZ n) hτ

/-- **The convergence in the Émery topology is local.** Let `σ k` be stopping times with
`P (σ k < T) → 0` for every `T`, for instance a localizing sequence, which even satisfies
`P (σ k ≤ T) → 0` (`ProbabilityTheory.IsPreLocalizingSequence.tendsto_measure_le`). Suppose that the
differences `Y n - Z` have almost everywhere strongly measurable values and almost surely
right-continuous paths. If the processes `Y n` stopped at `σ k` converge to `Z` stopped at `σ k` for
every `k`, then the processes `Y n` converge to `Z`. -/
theorem of_stoppedProcess {𝓖 : Filtration ι mΩ} {σ : ℕ → Ω → WithTop ι}
    (hσ : ∀ k, IsStoppingTime 𝓖 (σ k))
    (hσ_tendsto : ∀ T : ι, Tendsto (fun k ↦ P {ω | σ k ω < T}) atTop (𝓝 0))
    (h : ∀ k, TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) (σ k)) (stoppedProcess Z (σ k)))
    (hYZ : ∀ n t, AEStronglyMeasurable ((Y n - Z) t) P)
    (hYZ_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Z) · ω)) :
    TendstoEmery 𝓕 P Y Z := by
  refine ⟨by simpa only [stoppedProcess_bot] using (h 0).tendstoInMeasure_bot, fun T ε hε ↦ ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ₂ : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hσ_tendsto T) _ hδ₂).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ((h k).tendsto_emeryTail T ε hε) _ hδ₂] with n hn
  rw [← stoppedProcess_sub] at hn
  calc 𝓕.emeryTail P (Y n - Z) T ε
      ≤ 𝓕.emeryTail P (stoppedProcess (Y n - Z) (σ k)) T ε + P {ω | σ k ω < T} :=
        emeryTail_le_emeryTail_stoppedProcess_add (hYZ n) (hYZ_rc n) (hσ k)
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hk
    _ = δ := ENNReal.add_halves δ

/-! ### Continuity of the integral in the integrator -/

variable {H : ι → Ω → ℝ}

/-- **The integral is continuous in the integrator** for the Émery topology: if `Y n` and `Z` are
controlled integrators, `Y n → Z` in the Émery topology, and `H` is a bounded predictable real
process, then `∫ H dY n → ∫ H dZ` in the Émery topology. -/
theorem stochIntegral_lsmul (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) (hH : IsStronglyPredictable 𝓕 H) {C : ℝ}
    (hH_le : ∀ t ω, |H t ω| ≤ C) :
    TendstoEmery 𝓕 P (fun n ↦ (lsmul ℝ ℝ).stochIntegral H (Y n) 𝓕 P)
      ((lsmul ℝ ℝ).stochIntegral H Z 𝓕 P) := by
  refine ⟨by simpa only [stochIntegral_bot] using tendstoInMeasure_const _, fun T ε hε ↦ ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T _ (ENNReal.div_pos hε.ne' (eNorm_ne_top (x := max C 1))))
    (fun _ ↦ zero_le) fun n ↦ emeryTail_stochIntegral_sub_le (hY n) hZ hH hH_le T ε

/-- **The integral is continuous in the integrator**, uniformly on compacts in probability: if `Y n`
and `Z` are controlled integrators, `Y n → Z` in the Émery topology, and `H` is a bounded
predictable real process, then `∫ H dY n → ∫ H dZ` ucp. -/
theorem tendstoUcp_stochIntegral (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) (hH : IsStronglyPredictable 𝓕 H) {C : ℝ}
    (hH_le : ∀ t ω, |H t ω| ≤ C) :
    TendstoUcp P (fun n ↦ (lsmul ℝ ℝ).stochIntegral H (Y n) 𝓕 P)
      ((lsmul ℝ ℝ).stochIntegral H Z 𝓕 P) :=
  (h.stochIntegral_lsmul hY hZ hH hH_le).tendstoUcp fun n ↦
    (isControlledIntegrator_stochIntegral (hY n).aestronglyMeasurable
      (hY n).ae_isRightContinuous H).sub
        (isControlledIntegrator_stochIntegral hZ.aestronglyMeasurable hZ.ae_isRightContinuous H)

end Controlled

end TendstoEmery

namespace CauchyEmery

/-- The differences of the values at the time `⊥` of a Cauchy sequence converge to `0` in
probability. -/
private theorem tendstoInMeasure_bot_sub (h : CauchyEmery 𝓕 P Y) :
    TendstoInMeasure P (fun p : ℕ × ℕ ↦ Y p.1 ⊥ - Y p.2 ⊥) atTop 0 := fun ε hε ↦ by
  simpa only [Pi.sub_apply, Pi.zero_apply, eDist_eq_eNorm_sub, sub_zero] using
    h.tendsto_measure_edist_bot ε hε

/-- A sequence is Cauchy in the Émery topology if the differences of its values at the time `⊥`
converge to `0` in probability and the Émery tails of its differences converge to `0`. -/
private theorem of_tendstoInMeasure_bot_sub
    (h_bot : TendstoInMeasure P (fun p : ℕ × ℕ ↦ Y p.1 ⊥ - Y p.2 ⊥) atTop 0)
    (h_tail : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ 𝓕.emeryTail P (Y p.1 - Y p.2) T ε) atTop (𝓝 0)) :
    CauchyEmery 𝓕 P Y :=
  ⟨fun ε hε ↦ by
    simpa only [Pi.sub_apply, Pi.zero_apply, eDist_eq_eNorm_sub, sub_zero] using
      h_bot ε hε, h_tail⟩

/-- Every sequence of indices tending to infinity, in particular every subsequence, of a Cauchy
sequence in the Émery topology is Cauchy. -/
protected theorem comp (h : CauchyEmery 𝓕 P Y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    CauchyEmery 𝓕 P (fun n ↦ Y (φ n)) := by
  have hφ₂ : Tendsto (fun p : ℕ × ℕ ↦ (φ p.1, φ p.2)) atTop atTop := by
    simpa only [prod_atTop_atTop_eq, Prod.map_def] using hφ.prodMap hφ
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · simpa only [Function.comp_def] using (h.tendsto_measure_edist_bot ε hε).comp hφ₂
  · simpa only [Function.comp_def] using (h.tendsto_emeryTail T ε hε).comp hφ₂

/-- Being Cauchy in the Émery topology is unaffected by replacing the processes by
indistinguishable ones. -/
theorem congr_ae (h : CauchyEmery 𝓕 P Y) (hYY' : ∀ n, Y n ≡ᵐ[P] Y' n) : CauchyEmery 𝓕 P Y' := by
  refine ⟨fun ε hε ↦ (h.tendsto_measure_edist_bot ε hε).congr fun p ↦ measure_congr ?_,
    fun T ε hε ↦ (h.tendsto_emeryTail T ε hε).congr fun p ↦ Indistinguishable.emeryTail_congr ?_⟩
  · exact eventuallyEqSet_iff.2 <| by
      filter_upwards [hYY' p.1, hYY' p.2] with ω h₁ h₂
      simp only [h₁ ⊥, h₂ ⊥]
  · filter_upwards [hYY' p.1, hYY' p.2] with ω h₁ h₂ t
    simp only [Pi.sub_apply, h₁ t, h₁ ⊥, h₂ t, h₂ ⊥]

variable [CompleteSpace G] [CompleteSpace G'] [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- If the differences `Y n - Y m` are controlled integrators, then the increments from the time `⊥`
of a Cauchy sequence `Y` in the Émery topology form a Cauchy sequence uniformly on compacts in
probability. -/
theorem tendsto_measure_iSup_sub (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P) (T : ι) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ t ≤ T, ‖(Y p.1 t ω - Y p.1 ⊥ ω) - (Y p.2 t ω - Y p.2 ⊥ ω)‖ₑ})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_emeryTail T ε hε)
    (fun _ ↦ zero_le) fun p ↦ by
      simpa only [Pi.sub_apply, sub_sub_sub_comm] using
        measure_le_iSup_eNorm_sub_bot_le_emeryTail (hY p.1 p.2) T ε

/-- Continuous linear maps preserve the Cauchy sequences in the Émery topology, if the differences
`Y n - Y m` are controlled integrators. -/
theorem continuousLinearMap_comp (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P) (L : G →L[ℝ] G') :
    CauchyEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) := by
  have hL {ε : ℝ≥0∞} (hε : 0 < ε) : 0 < ε / ‖L‖ₑ :=
    ENNReal.div_pos hε.ne' (eNorm_ne_top (x := L))
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tendsto_measure_edist_bot _ (hL hε)) (fun _ ↦ zero_le) fun p ↦
        measure_mono fun ω (hω : ε ≤ _) ↦ ENNReal.div_le_of_le_mul' (hω.trans ?_)
    exact L.lipschitzWith.edist_le_mul _ _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tendsto_emeryTail T _ (hL hε)) (fun _ ↦ zero_le) fun p ↦ ?_
    simpa only [Pi.sub_def, map_sub] using
      emeryTail_continuousLinearMap_comp_le (hY p.1 p.2) L T ε

/-- Sums of Cauchy sequences in the Émery topology are Cauchy, if the differences `Y n - Y m` are
controlled integrators and the differences `Y' n - Y' m` have almost everywhere strongly measurable
values and almost surely right-continuous paths. -/
protected theorem add (h : CauchyEmery 𝓕 P Y) (h' : CauchyEmery 𝓕 P Y')
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P)
    (hY' : ∀ n m t, AEStronglyMeasurable ((Y' n - Y' m) t) P)
    (hY'_rc : ∀ n m, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y' n - Y' m) · ω)) :
    CauchyEmery 𝓕 P (fun n ↦ Y n + Y' n) := by
  refine of_tendstoInMeasure_bot_sub ?_ fun T ε hε ↦ ?_
  · have h_sum := h.tendstoInMeasure_bot_sub.add h'.tendstoInMeasure_bot_sub
    simp only [Pi.zero_apply, add_zero] at h_sum
    simp only [Pi.add_apply, add_sub_add_comm]
    exact h_sum
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lim := (h.tendsto_emeryTail T _ hε₂).add (h'.tendsto_emeryTail T _ hε₂)
  rw [add_zero] at h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
    fun p ↦ ?_
  simpa only [add_sub_add_comm, ENNReal.add_halves] using
    emeryTail_add_le (hY p.1 p.2) (hY' p.1 p.2) (hY'_rc p.1 p.2) T (ε / 2) (ε / 2)

/-- Multiples by a fixed real number of a Cauchy sequence in the Émery topology are Cauchy, if the
differences `Y n - Y m` have almost everywhere strongly measurable values and almost surely
right-continuous paths. -/
protected theorem const_smul (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n m t, AEStronglyMeasurable ((Y n - Y m) t) P)
    (hY_rc : ∀ n m, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Y m) · ω)) (a : ℝ) :
    CauchyEmery 𝓕 P (fun n ↦ a • Y n) := by
  refine of_tendstoInMeasure_bot_sub ?_ fun T ε hε ↦ ?_
  · simp only [Pi.smul_apply, ← smul_sub]
    rw [← smul_zero (A := Ω → G) a]
    exact h.tendstoInMeasure_bot_sub.uniformContinuous_comp (uniformContinuous_const_smul a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T _ (ENNReal.div_pos hε.ne' (eNorm_ne_top (x := a))))
    (fun _ ↦ zero_le) fun p ↦ ?_
  simpa only [smul_sub] using emeryTail_const_smul_le (hY p.1 p.2) (hY_rc p.1 p.2) a T ε

/-- Opposites of a Cauchy sequence in the Émery topology are Cauchy, if the differences `Y n - Y m`
have almost everywhere strongly measurable values and almost surely right-continuous paths. -/
protected theorem neg (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n m t, AEStronglyMeasurable ((Y n - Y m) t) P)
    (hY_rc : ∀ n m, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Y m) · ω)) :
    CauchyEmery 𝓕 P (fun n ↦ -Y n) := by
  simpa only [neg_smul, one_smul] using h.const_smul hY hY_rc (-1)

/-- Differences of Cauchy sequences in the Émery topology are Cauchy, if the differences
`Y n - Y m` are controlled integrators and the differences `Y' n - Y' m` have almost everywhere
strongly measurable values and almost surely right-continuous paths. -/
protected theorem sub (h : CauchyEmery 𝓕 P Y) (h' : CauchyEmery 𝓕 P Y')
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P)
    (hY' : ∀ n m t, AEStronglyMeasurable ((Y' n - Y' m) t) P)
    (hY'_rc : ∀ n m, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y' n - Y' m) · ω)) :
    CauchyEmery 𝓕 P (fun n ↦ Y n - Y' n) := by
  have h_neg (n m : ℕ) : -Y' n - -Y' m = -(Y' n - Y' m) := by rw [neg_sub_neg, neg_sub]
  have h_meas (n m : ℕ) (t : ι) : AEStronglyMeasurable ((-Y' n - -Y' m) t) P := by
    rw [h_neg]
    exact (hY' n m t).neg
  have h_rc (n m : ℕ) : ∀ᵐ ω ∂P, _root_.IsRightContinuous ((-Y' n - -Y' m) · ω) := by
    rw [h_neg]
    exact (hY'_rc n m).mono fun _ h ↦ h.neg
  simpa only [sub_eq_add_neg] using h.add (h'.neg hY' hY'_rc) hY h_meas h_rc

/-- Stopping at a stopping time preserves the Cauchy sequences in the Émery topology, if the
differences `Y n - Y m` are controlled integrators. -/
protected theorem stoppedProcess (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P) {𝓖 : Filtration ι mΩ}
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓖 τ) :
    CauchyEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) τ) := by
  refine ⟨by simpa only [stoppedProcess_bot] using h.tendsto_measure_edist_bot, fun T ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T ε hε) (fun _ ↦ zero_le) fun p ↦ ?_
  rw [← stoppedProcess_sub]
  exact emeryTail_stoppedProcess_le (hY p.1 p.2) hτ

/-- **The integral preserves the Cauchy sequences in the Émery topology**: if the `Y n` are
controlled integrators forming a Cauchy sequence in the Émery topology and `H` is a bounded
predictable real process, then the integrals `∫ H dY n` form a Cauchy sequence. -/
theorem stochIntegral_lsmul (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P) {H : ι → Ω → ℝ}
    (hH : IsStronglyPredictable 𝓕 H) {C : ℝ} (hH_le : ∀ t ω, |H t ω| ≤ C) :
    CauchyEmery 𝓕 P (fun n ↦ (lsmul ℝ ℝ).stochIntegral H (Y n) 𝓕 P) := by
  refine ⟨fun ε hε ↦ by simp [stochIntegral_bot, hε.ne'], fun T ε hε ↦ ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T _ (ENNReal.div_pos hε.ne' (eNorm_ne_top (x := max C 1))))
    (fun _ ↦ zero_le) fun p ↦ emeryTail_stochIntegral_sub_le (hY p.1) (hY p.2) hH hH_le T ε

/-- **The integrals along a Cauchy sequence are bounded in probability**, uniformly over the
sequence and over the predictable integrands bounded by `1`. -/
theorem exists_emeryTail_le (h : CauchyEmery 𝓕 P Y) (hY : ∀ n t, AEStronglyMeasurable (Y n t) P)
    (hY_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous (Y n · ω)) (T : ι) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ a < ∞, ∀ n, 𝓕.emeryTail P (Y n) T a ≤ δ := by
  have hδ₂ : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨⟨N, M⟩, hN⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.1 (h.tendsto_emeryTail T 1 one_pos) _ hδ₂)
  choose a ha ha_le using fun n ↦ Filtration.exists_emeryTail_le (hY n) (hY_rc n) T hδ₂
  set R := max N M
  -- the later terms are compared with one of them which has a control process, if there is one
  obtain ⟨c, hc, hc_le⟩ : ∃ c < ∞, ∀ n ≥ R, 𝓕.emeryTail P (Y n) T c ≤ δ := by
    by_cases hk : ∃ k ≥ R, ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess (Y k) A 𝓕 P
    swap
    · exact ⟨1, ENNReal.one_lt_top, fun n hn ↦ (emeryTail_eq_zero_of_not_exists_isControlProcess
        (fun hA ↦ hk ⟨n, hn, hA⟩) one_ne_zero).trans_le zero_le⟩
    obtain ⟨k, hk, hAk⟩ := hk
    refine ⟨a k + 1, ENNReal.add_lt_top.2 ⟨ha k, ENNReal.one_lt_top⟩, fun n hn ↦ ?_⟩
    have h_add := emeryTail_add_le (X := Y k) (X' := Y n - Y k) ⟨hY k, hY_rc k, hAk⟩
      (fun t ↦ (hY n t).sub (hY k t))
      (by filter_upwards [hY_rc n, hY_rc k] with ω h h' using h.sub h') T (a k) 1
    rw [add_sub_cancel] at h_add
    exact h_add.trans <| (add_le_add (ha_le k) (hN (n, k)
      ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hk⟩)).trans_eq (ENNReal.add_halves δ)
  refine ⟨max c ((Finset.range R).sup a),
    max_lt hc ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun n _ ↦ ha n), fun n ↦ ?_⟩
  rcases lt_or_ge n R with hn | hn
  · exact (antitone_emeryTail <| (Finset.le_sup (Finset.mem_range.2 hn)).trans
      (le_max_right _ _)).trans ((ha_le n).trans ENNReal.half_le_self)
  · exact (antitone_emeryTail (le_max_left _ _)).trans (hc_le n hn)

end CauchyEmery

end MeasureTheory.Filtration

/-! ### Dominated convergence -/

namespace ContinuousLinearMap

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- **Dominated convergence in the Émery topology.** Let `X` have almost everywhere strongly
measurable values and almost surely right-continuous paths, let `A` be a control process of `X`, and
let `W n` and `V` be integrable with respect to `A`. Let `Φ` be a real process with
`∫_{(⊥, T]} ‖Φ‖² dA` almost surely finite for every `T`. Suppose that, for almost every `ω`,
`W n t ω → V t ω` for `dA(ω)`-almost every `t`, and that, for every `T` and almost every `ω`, for
`n` large enough, `‖W n t ω‖ ≤ Φ t ω` for `dA(ω)`-almost every `t` in `(⊥, T]`. Then the stochastic
integrals of `W n` converge to the one of `V` in the Émery topology. -/
theorem IsControlProcess.tendstoEmery_stochIntegral (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W : ℕ → ι → Ω → E} {Φ : ι → Ω → ℝ} (hW : ∀ n, IsControlIntegrable 𝓕 A (W n))
    (hV : IsControlIntegrable 𝓕 A V)
    (hΦ : ∀ T, ∀ᵐ ω ∂P, ∫⁻ s in Ioc ⊥ T, ‖Φ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (h_le : ∀ T, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T), ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W · t ω) atTop (𝓝 (V t ω))) :
    𝓕.TendstoEmery P (fun n ↦ B.stochIntegral (W n) X 𝓕 P) (B.stochIntegral V X 𝓕 P) := by
  refine ⟨by simpa only [stochIntegral_bot] using tendstoInMeasure_const _, fun T ε hε ↦ ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  by_contra h_freq
  obtain ⟨φ, hφ, hφδ⟩ := extraction_of_frequently_atTop (not_eventually.1 h_freq)
  -- along the subsequence, choose integrands which witness that the tails are larger than `δ`
  have h_ex (n : ℕ) : ∃ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K ∧ (∀ t ω, |K t ω| ≤ 1) ∧
      δ < P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K
        (B.stochIntegral (W (φ n)) X 𝓕 P - B.stochIntegral V X 𝓕 P) 𝓕 P t ω‖ₑ} := by
    simpa only [Filtration.emeryTail_le_iff, not_forall, not_le, exists_prop] using hφδ n
  choose K hK hK1 hKδ using h_ex
  have hK' (n : ℕ) (t : ι) (ω : Ω) : ‖K n t ω‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using hK1 n t ω
  -- by associativity, these are integrals against `X` of integrands which tend to `0`
  set U : ℕ → ι → Ω → E := fun n t ω ↦ K n t ω • (W (φ n) t ω - V t ω)
  have hWV (n : ℕ) := (hW (φ n)).sub hV
  have hU_le (n : ℕ) (t : ι) (ω : Ω) : ‖U n t ω‖ ≤ ‖W (φ n) t ω - V t ω‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hK' n t ω)
  have h_ucp : TendstoUcp P (fun n ↦ B.stochIntegral (U n) X 𝓕 P) 0 :=
    hA.tendstoUcp_stochIntegral_of_norm_le_sub hX hX_rc (W := fun n ↦ W (φ n))
      (fun n ↦ (hWV n).mono ((hK n).smul (hWV n).isStronglyPredictable) fun t _ ω ↦ hU_le n t ω)
      hΦ (fun S ↦ (h_le S).mono fun ω hω ↦ hφ.tendsto_atTop.eventually hω)
      (h_lim.mono fun ω hω ↦ hω.mono fun t ht ↦ ht.comp hφ.tendsto_atTop)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t n ↦ hU_le n t ω)
  have h_eq (n : ℕ) : (lsmul ℝ ℝ).stochIntegral (K n)
      (B.stochIntegral (W (φ n)) X 𝓕 P - B.stochIntegral V X 𝓕 P) 𝓕 P ≡ᵐ[P]
      B.stochIntegral (U n) X 𝓕 P := by
    have h_sub := hA.stochIntegral_sub hX hX_rc (hW (φ n)) hV
    refine (Indistinguishable.stochIntegral_congr (X := B.stochIntegral (W (φ n) - V) X 𝓕 P)
      (h_sub.mono fun ω hω t ↦ by simp only [hω t, hω ⊥])).symm.trans ?_
    exact hA.stochIntegral_lsmul_stochIntegral hX hX_rc (hWV n)
      ((hK n).isControlIntegrable_of_bound (hK' n))
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1
    (tendstoUcp_iff.1 h_ucp T ε hε) δ hδ).exists
  refine (hKδ n).not_ge (le_trans (measure_mono_ae ?_) hn)
  filter_upwards [h_eq n] with ω hω (h_level : ε ≤ _)
  exact h_level.trans (iSup₂_mono fun t _ ↦ by rw [hω t, Pi.zero_apply, Pi.zero_apply, sub_zero])

/-- **Dominated convergence in the integrand, for bounded integrands.** Let `X` have almost
everywhere strongly measurable values and almost surely right-continuous paths. If the predictable
processes `W n` are bounded by a constant `C` after `⊥` and converge pointwise to `V`, then the
integrals of `W n` against `X` converge to the one of `V` in the Émery topology. This applies to
every controlled integrator `X`; without a control process all these integrals are `0`. -/
theorem tendstoEmery_stochIntegral_of_norm_le (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {W : ℕ → ι → Ω → E}
    (hW : ∀ n, IsStronglyPredictable 𝓕 (W n)) {C : ℝ}
    (hW_le : ∀ n ⦃t⦄, ⊥ < t → ∀ ω, ‖W n t ω‖ ≤ C)
    (hW_lim : ∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) :
    𝓕.TendstoEmery P (fun n ↦ B.stochIntegral (W n) X 𝓕 P) (B.stochIntegral V X 𝓕 P) := by
  by_cases h : ∃ A : ι → Ω → ℝ, B.IsControlProcess X A 𝓕 P
  swap
  · simpa only [stochIntegral_eq_zero_of_not_exists_isControlProcess h] using
      Filtration.tendstoEmery_const (𝓕 := 𝓕) (P := P) (0 : ι → Ω → G)
  obtain ⟨A, hA⟩ := h
  have hC : IsControlIntegrable 𝓕 A fun _ _ ↦ C := .const C
  have hW_int (n : ℕ) : IsControlIntegrable 𝓕 A (W n) := hC.of_norm_le (hW n) (hW_le n)
  have hV : IsControlIntegrable 𝓕 A V := hC.of_tendsto (l := atTop) hW hW_le hW_lim
  exact hA.tendstoEmery_stochIntegral hX hX_rc hW_int hV (Φ := fun _ _ ↦ C)
    (fun T ↦ ae_of_all _ fun ω ↦ hC.lintegral_ne_top ω T)
    (fun _ ↦ ae_of_all _ fun ω ↦ .of_forall fun n ↦
      ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ hW_le n ht.1 ω)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ hW_lim t ω)

end ContinuousLinearMap
