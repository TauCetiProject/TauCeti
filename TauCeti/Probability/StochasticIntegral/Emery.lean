/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TendstoUcp
public import TauCeti.Probability.StochasticIntegral.ControlProcess.ControlledIntegrator
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Cauchy
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.StochasticIntegral.ControlProcess.Associativity
import TauCeti.Probability.StochasticIntegral.ControlProcess.DominatedConvergence
import TauCeti.Probability.StochasticIntegral.ControlProcess.Extension

/-!
# The Émery topology

A sequence of processes `Y n` converges to `Z` in the Émery topology if `Y n ⊥` converges to `Z ⊥`
in probability and the integrals `∫ K d(Y n - Z)` of the predictable real processes `K` with
`|K| ≤ 1` converge to `0` uniformly on compacts in probability, uniformly in `K`. For processes with
a control process this is stronger than the convergence of `Y n` to `Z` uniformly on compacts in
probability, and it makes the stochastic integral continuous in the integrator.

The uniformity in `K` is recorded by the **Émery tail**
`𝓕.emeryTail P X T ε = sup_K P (ε ≤ sup_{t ≤ T} ‖(∫ K dX)_t‖)`.

The integrals are those of `ContinuousLinearMap.stochIntegral` for the scalar multiplication
`ContinuousLinearMap.lsmul ℝ ℝ`, which are meaningful against processes with a control process. The
definitions make sense for all processes, and are unaffected by replacing them by
indistinguishable ones. An integral which is not defined has the value `0`, however, so the theorems
which compare integrals with each other or with the processes assume that the processes involved are
controlled integrators (`ContinuousLinearMap.IsControlledIntegrator`). Their properties then follow
from the linearity of the integral in the integrator, from its compatibility with stopping and with
linear maps, and from associativity. Some statements hold trivially for the processes without a
control process, and only assume measurable values and right-continuous paths.

## Main definitions

* `MeasureTheory.Filtration.emeryTail 𝓕 P X T ε`: the Émery tail of `X`.
* `MeasureTheory.Filtration.TendstoEmery 𝓕 P Y Z`: the sequence `Y` converges to `Z` in the Émery
  topology.
* `MeasureTheory.Filtration.CauchyEmery 𝓕 P Y`: the sequence `Y` is Cauchy in the Émery topology.

## Main statements

* `MeasureTheory.Filtration.TendstoEmery.tendstoUcp`: convergence in the Émery topology implies
  convergence uniformly on compacts in probability. Hence limits are unique
  (`MeasureTheory.Filtration.TendstoEmery.indist`).
* `MeasureTheory.Filtration.TendstoEmery.add`, `sub`, `const_smul`, `continuousLinearMap_comp`,
  `stoppedProcess`: operations which preserve the convergence.
* `MeasureTheory.Filtration.TendstoEmery.of_stoppedProcess`: the convergence is local.
* `MeasureTheory.Filtration.TendstoEmery.tendstoUcp_stochIntegral`, `stochIntegral_lsmul`: the
  integral of a predictable process bounded by `1` is continuous in the integrator.
* `ContinuousLinearMap.IsControlProcess.tendstoEmery_stochIntegral`,
  `ContinuousLinearMap.tendstoEmery_stochIntegral_lsmul`: dominated
  convergence in the Émery topology for the integrals against a process with a control process.
* `MeasureTheory.Filtration.exists_emeryTail_le`,
  `MeasureTheory.Filtration.CauchyEmery.exists_emeryTail_le`: the integrals against a controlled
  process with regular paths, and along a Cauchy sequence of such processes, are bounded in
  probability.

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

/-- The Émery tail is at most `a` if and only if every integrand satisfies the bound `a`. -/
theorem emeryTail_le_iff {a : ℝ≥0∞} : 𝓕.emeryTail P X T ε ≤ a ↔
    ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K → (∀ t ω, |K t ω| ≤ 1) →
      P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω‖ₑ} ≤ a := by
  simp only [emeryTail, iSup_le_iff]

/-- The integral of each predictable process bounded by `1` is bounded by the Émery tail. -/
theorem measure_le_emeryTail (hK : IsStronglyPredictable 𝓕 K) (hK1 : ∀ t ω, |K t ω| ≤ 1) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω‖ₑ} ≤ 𝓕.emeryTail P X T ε :=
  emeryTail_le_iff.1 le_rfl K hK hK1

/-- The Émery tail is antitone in the level. -/
theorem antitone_emeryTail : Antitone (𝓕.emeryTail P X T) := fun _ _ h ↦
  emeryTail_le_iff.2 fun _ hK hK1 ↦
    (measure_mono fun _ hω ↦ h.trans hω).trans (measure_le_emeryTail hK hK1)

/-- The Émery tail of a process constant in time vanishes. -/
@[simp]
theorem emeryTail_const (c : Ω → G) (hε : ε ≠ 0) : 𝓕.emeryTail P (fun _ ↦ c) T ε = 0 :=
  nonpos_iff_eq_zero.1 <| emeryTail_le_iff.2 fun K _ _ ↦ by simp [hε]

/-- The Émery tail only depends on the increments of the process from the time `⊥`, up to
indistinguishability. -/
theorem emeryTail_congr (h : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ X' t ω - X' ⊥ ω) :
    𝓕.emeryTail P X T ε = 𝓕.emeryTail P X' T ε := by
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ measure_congr ?_
  have h_int := stochIntegral_congr (B := lsmul ℝ ℝ) (V := K) (𝓕 := 𝓕) h
  exact eventuallyEqSet_iff.2 <| h_int.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω]

/-- If all the integrals against `X` vanish, then its Émery tail is the smallest one. -/
private theorem emeryTail_le_of_stochIntegral_eq_zero
    (h : ∀ K : ι → Ω → ℝ, (lsmul ℝ ℝ).stochIntegral K X 𝓕 P = 0) (X' : ι → Ω → G') :
    𝓕.emeryTail P X T ε ≤ 𝓕.emeryTail P X' T ε :=
  emeryTail_le_iff.2 fun K hK hK1 ↦ by
    refine le_trans (measure_mono fun ω (hω : ε ≤ _) ↦ ?_) (measure_le_emeryTail hK hK1)
    exact hω.trans (by simp [h K])

/-- Without a control process, all the integrals against `X` vanish. -/
private theorem stochIntegral_eq_zero_of_not_exists_isControlProcess
    (h : ¬ ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X A 𝓕 P) (K : ι → Ω → ℝ) :
    (lsmul ℝ ℝ).stochIntegral K X 𝓕 P = 0 :=
  stochIntegral_of_not_isStochIntegrable fun hK ↦
    let ⟨A, hA, _⟩ := isStochIntegrable_iff.1 hK
    h ⟨A, hA⟩

/-- Without a control process, the Émery tail vanishes at every nonzero level. -/
private theorem emeryTail_eq_zero_of_not_exists_isControlProcess
    (h : ¬ ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X A 𝓕 P) (hε : ε ≠ 0) :
    𝓕.emeryTail P X T ε = 0 :=
  nonpos_iff_eq_zero.1 <| (emeryTail_le_of_stochIntegral_eq_zero
    (stochIntegral_eq_zero_of_not_exists_isControlProcess h) (0 : ι → Ω → G)).trans_eq
      (emeryTail_const 0 hε)

section Controlled

variable [CompleteSpace G] [IsFiniteMeasure P]

/-- A process and its opposite have the same Émery tail. -/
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
  refine ((a • ContinuousLinearMap.id ℝ G).measure_le_iSup_eNorm_le_of_indist_comp h_int T ε).trans
    ((measure_le_emeryTail hK hK1).trans (antitone_emeryTail (ENNReal.div_le_div_left ?_ _)))
  refine eNorm_le_iff_norm_le.2 ((norm_smul_le _ _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le

/-- The Émery tail is subadditive. -/
theorem emeryTail_add_le (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    (hX' : (lsmul ℝ ℝ).IsControlledIntegrator X' 𝓕 P) (T : ι) (ε δ : ℝ≥0∞) :
    𝓕.emeryTail P (X + X') T (ε + δ) ≤ 𝓕.emeryTail P X T ε + 𝓕.emeryTail P X' T δ := by
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ ?_
  have hK' (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hK1 t ω
  have h_int := (hX.isStochIntegrable hK hK').stochIntegral_add_right hX.aestronglyMeasurable
    hX.ae_isRightContinuous (hX'.isStochIntegrable hK hK') hX'.aestronglyMeasurable
    hX'.ae_isRightContinuous
  refine le_trans ?_ <| (measure_union_le _ _).trans <| add_le_add
    (measure_le_emeryTail (ε := ε) (X := X) (T := T) (P := P) hK hK1)
    (measure_le_emeryTail (ε := δ) (X := X') (T := T) (P := P) hK hK1)
  refine measure_mono_ae ?_
  filter_upwards [h_int] with ω hω (h_le : ε + δ ≤ _)
  by_contra h_lt
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_lt
  refine h_le.not_gt (lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_)
    (ENNReal.add_lt_add h_lt.1 h_lt.2))
  rw [hω t, Pi.add_apply, Pi.add_apply]
  exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂_of_le t ht le_rfl)
    (le_iSup₂_of_le t ht le_rfl))

/-- The Émery tail of a difference is bounded by the sum of the Émery tails. -/
theorem emeryTail_sub_le (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    (hX' : (lsmul ℝ ℝ).IsControlledIntegrator X' 𝓕 P) (T : ι) (ε δ : ℝ≥0∞) :
    𝓕.emeryTail P (X - X') T (ε + δ) ≤ 𝓕.emeryTail P X T ε + 𝓕.emeryTail P X' T δ := by
  simpa only [sub_eq_add_neg, emeryTail_neg hX'.aestronglyMeasurable hX'.ae_isRightContinuous]
    using emeryTail_add_le hX hX'.neg T ε δ

/-- The image of `X` by a continuous linear map `L` has at the level `ε` an Émery tail bounded by
the one of `X` at the level `ε / ‖L‖`. -/
theorem emeryTail_continuousLinearMap_comp_le [CompleteSpace G']
    (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P) (L : G →L[ℝ] G') (T : ι) (ε : ℝ≥0∞) :
    𝓕.emeryTail P (fun t ω ↦ L (X t ω)) T ε ≤ 𝓕.emeryTail P X T (ε / ‖L‖ₑ) := by
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ ?_
  have h_int := (hX.isStochIntegrable hK (C := 1) fun t ω ↦ by
    simpa only [Real.norm_eq_abs] using hK1 t ω).stochIntegral_comp_of_intertwining
      hX.aestronglyMeasurable hX.ae_isRightContinuous (B' := lsmul ℝ ℝ) L L fun a x ↦ by simp
  exact (L.measure_le_iSup_eNorm_le_of_indist_comp h_int T ε).trans (measure_le_emeryTail hK hK1)

/-- Stopping does not increase the Émery tail. -/
theorem emeryTail_stoppedProcess_le (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P)
    {𝓖 : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓖 τ) :
    𝓕.emeryTail P (stoppedProcess X τ) T ε ≤ 𝓕.emeryTail P X T ε := by
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ le_trans ?_ (measure_le_emeryTail hK hK1)
  have h_int := (hX.isStochIntegrable hK (C := 1)
    fun t ω ↦ by simpa only [Real.norm_eq_abs] using hK1 t ω).stochIntegral_stoppedProcess_right
      hX.aestronglyMeasurable hX.ae_isRightContinuous hτ
  refine measure_mono_ae ?_
  filter_upwards [h_int] with ω hω (h_le : ε ≤ _)
  refine h_le.trans (iSup₂_le fun t ht ↦ ?_)
  rw [hω t]
  exact le_iSup₂_of_le (min (t : WithTop ι) (τ ω)).untopA
    ((WithTop.untopA_le (min_le_left _ _)).trans ht) le_rfl

/-- The Émery tail of `X` is controlled by the one of `X` stopped at a stopping time `τ` and by the
probability that `τ` is at most `T`. -/
theorem emeryTail_le_emeryTail_stoppedProcess_add (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) {𝓖 : Filtration ι mΩ} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓖 τ) :
    𝓕.emeryTail P X T ε ≤ 𝓕.emeryTail P (stoppedProcess X τ) T ε + P {ω | τ ω ≤ T} := by
  by_cases hA : ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess X A 𝓕 P
  swap
  · exact (emeryTail_le_of_stochIntegral_eq_zero
      (stochIntegral_eq_zero_of_not_exists_isControlProcess hA) _).trans le_self_add
  have hX' : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P := ⟨hX, hX_rc, hA⟩
  refine emeryTail_le_iff.2 fun K hK hK1 ↦ le_trans ?_ <| (measure_union_le _ _).trans <|
    add_le_add_left (measure_le_emeryTail (X := stoppedProcess X τ) (ε := ε) (T := T) hK hK1) _
  have h_int := (hX'.isStochIntegrable hK (C := 1)
    fun t ω ↦ by simpa only [Real.norm_eq_abs] using hK1 t ω).stochIntegral_stoppedProcess_right
      hX hX_rc hτ
  refine measure_mono_ae ?_
  filter_upwards [h_int] with ω hω (h_le : ε ≤ _)
  by_cases hτT : τ ω ≤ T
  · exact .inr hτT
  refine .inl (h_le.trans (iSup₂_mono fun t ht ↦ ?_))
  rw [hω t, stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 ht).trans (not_le.1 hτT).le)]

omit [IsFiniteMeasure P] in
/-- The increments of a controlled integrator from the time `⊥` are bounded by its Émery tail,
since they are the integral of the indicator of `(⊥, T]`. -/
theorem measure_le_iSup_eNorm_sub_bot_le_emeryTail
    (hX : (lsmul ℝ ℝ).IsControlledIntegrator X 𝓕 P) (T : ι) (ε : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖X t ω - X ⊥ ω‖ₑ} ≤ 𝓕.emeryTail P X T ε := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess
  let W : SimpleProcess ℝ 𝓕 := SimpleProcess.ofFamily (Finset.univ : Finset Unit) (fun _ ↦ ⊥)
    (fun _ ↦ T) (fun _ _ ↦ 1) (fun _ _ ↦ bot_le) (fun _ _ ↦ stronglyMeasurable_const)
    ⟨1, fun _ _ _ ↦ by simp⟩
  have hW1 (t : ι) (ω : Ω) : |W t ω| ≤ 1 := by
    by_cases ht : t ∈ Ioc ⊥ T <;> simp [W, SimpleProcess.ofFamily_apply, ht]
  refine le_trans (measure_mono_ae ?_)
    (measure_le_emeryTail (K := W) W.isStronglyPredictable hW1)
  filter_upwards [hA.stochIntegral_simpleProcess hX.aestronglyMeasurable hX.ae_isRightContinuous W]
    with ω hω (h_le : ε ≤ _)
  refine h_le.trans (iSup₂_mono fun t ht ↦ ?_)
  rw [hω t, SimpleProcess.integral_ofFamily_apply]
  simp [min_eq_right ht]

/-- The difference of the integrals of `K` against two controlled integrators is bounded by the
Émery tail of their difference. -/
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
  refine le_trans (measure_mono_ae ?_) (measure_le_emeryTail hK hK1)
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
  refine le_trans (measure_mono_ae ?_) (measure_le_emeryTail (hH.smul hK) hKH1)
  filter_upwards [h_assoc] with ω hω (h_le : ε ≤ _)
  exact h_le.trans (iSup₂_mono fun t _ ↦ by rw [hω t])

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
  -- the control inequality bounds every integral by means of `A T` and of the mass of `(⊥, T]`
  set g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (A T ω) *
    ∫⁻ s in Ioc ⊥ T, ‖(1 : ℝ)‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
  have h1 : IsControlIntegrable 𝓕 A fun _ _ ↦ (1 : ℝ) := .const 1
  have hg_meas : AEMeasurable g P :=
    (((hA.adapted T).ennreal_ofReal.mul (adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono
      hA.adapted hA.monotone hA.isRightContinuous
      h1.isStronglyPredictable.isStronglyProgressive T)).mono (𝓕.le T) le_rfl).aemeasurable
  have hg_top (ω : Ω) : g ω ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h1.lintegral_ne_top ω T)
  -- take the level and the parameter of the control inequality equal to a large integer `n`
  have h_tail : Tendsto (fun n : ℕ ↦ P {ω | 1 ≤ g ω / n}) atTop (𝓝 0) := by
    refine tendsto_measure_ge_of_ae_tendsto_zero (.of_forall fun n ↦ hg_meas.div_const _)
      (ae_of_all _ fun ω ↦ ?_) one_ne_zero
    simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr (hg_top ω))
  have h_div : Tendsto (fun n : ℕ ↦ P univ / n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
      (.inr (measure_ne_top P univ))
  have hδ₂ : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, ⟨hn_div, hn_tail⟩, hn⟩ := (((ENNReal.tendsto_nhds_zero.1 h_div _ hδ₂).and
    (ENNReal.tendsto_nhds_zero.1 h_tail _ hδ₂)).and (eventually_ne_atTop 0)).exists
  have hn' : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨n, ENNReal.natCast_lt_top n, emeryTail_le_iff.2 fun K hK hK1 ↦ ?_⟩
  have hKA : IsControlIntegrable 𝓕 A K := hK.isControlIntegrable_of_bound (C := 1) fun t ω ↦ by
    simpa only [Real.norm_eq_abs] using hK1 t ω
  refine (hA.measure_le_iSup_eNorm_stochIntegral_le hX hX_rc hKA T hn'
    (ENNReal.natCast_ne_top n) n).trans ?_
  rw [sq, ENNReal.mul_div_mul_left _ _ hn' (ENNReal.natCast_ne_top n)]
  have h_sub : {ω | (n : ℝ≥0∞) ≤ ENNReal.ofReal (A T ω) *
      ∫⁻ s in Ioc ⊥ T, ‖K s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} ⊆
      {ω | 1 ≤ g ω / n} := fun ω (hω : (n : ℝ≥0∞) ≤ _) ↦ by
    rw [mem_ofPred_eq, ENNReal.le_div_iff_mul_le (.inl hn') (.inl (ENNReal.natCast_ne_top n)),
      one_mul]
    refine le_trans hω (mul_le_mul_right (lintegral_mono fun s ↦ ?_) _)
    refine pow_le_pow_left (eNorm_le_iff_norm_le.2 ?_) 2
    rw [Real.norm_eq_abs, norm_one]
    exact hK1 s ω
  exact (add_le_add hn_div ((measure_mono h_sub).trans hn_tail)).trans_eq (ENNReal.add_halves δ)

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
  have h_zero : 𝓕.emeryTail P (Z - Z) T ε = 0 := by
    rw [sub_self]
    exact emeryTail_const 0 hε.ne'
  simp only [h_zero, tendsto_const_nhds]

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
    fun T ε hε ↦ (h.tendsto_emeryTail T ε hε).congr fun n ↦ emeryTail_congr ?_⟩
  filter_upwards [hYY' n, hZZ'] with ω h₁ h₂ t
  simp only [Pi.sub_apply, h₁ t, h₁ ⊥, h₂ t, h₂ ⊥]

section Controlled

variable [CompleteSpace G] [CompleteSpace G'] [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- **Comparison with ucp.** Convergence in the Émery topology implies convergence uniformly on
compacts in probability. -/
theorem tendstoUcp (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) : TendstoUcp P Y Z := by
  refine tendstoUcp_iff.2 fun T ε hε ↦ ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lim := (h.tendstoInMeasure_bot _ hε₂).add (h.tendsto_emeryTail T _ hε₂)
  rw [add_zero] at h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
    fun n ↦ ?_
  -- a path is the sum of its initial value and of its increments from `⊥`
  have h_sub : {ω | ε ≤ ⨆ t ≤ T, ‖Y n t ω - Z t ω‖ₑ} ⊆ {ω | ε / 2 ≤ edist (Y n ⊥ ω) (Z ⊥ ω)} ∪
      {ω | ε / 2 ≤ ⨆ t ≤ T, ‖(Y n - Z) t ω - (Y n - Z) ⊥ ω‖ₑ} := fun ω (hω : ε ≤ _) ↦ by
    by_contra h_lt
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_lt
    refine hω.not_gt <| (iSup₂_le fun t ht ↦ ?_).trans_lt <|
      (ENNReal.add_lt_add h_lt.1 h_lt.2).trans_eq (ENNReal.add_halves ε)
    have h_split : Y n t ω - Z t ω =
        (Y n ⊥ ω - Z ⊥ ω) + ((Y n - Z) t ω - (Y n - Z) ⊥ ω) := by
      simp only [Pi.sub_apply, add_sub_cancel]
    rw [h_split, eDist_eq_eNorm_sub]
    exact (eNorm_add_le _ _).trans <| add_le_add_right
      (le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖(Y n - Z) s ω - (Y n - Z) ⊥ ω‖ₑ) t ht) _
  exact (measure_mono h_sub).trans <| (measure_union_le _ _).trans <|
    add_le_add_right (measure_le_iSup_eNorm_sub_bot_le_emeryTail (hYZ n) T _) _

omit [IsFiniteMeasure P] in
/-- Limits in the Émery topology are unique up to indistinguishability. -/
protected theorem indist (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z') 𝓕 P) : Z ≡ᵐ[P] Z' :=
  (h.tendstoUcp hYZ).indist (h'.tendstoUcp hYZ')

/-- A convergent sequence in the Émery topology is Cauchy. -/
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
    emeryTail_sub_le (hYZ p.1) (hYZ p.2) T (ε / 2) (ε / 2)

/-! ### Operations -/

/-- Sums of sequences converging in the Émery topology converge to the sum of the limits. -/
protected theorem add (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y' n - Z') 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y n + Y' n) (Z + Z') := by
  refine ⟨h.tendstoInMeasure_bot.add h'.tendstoInMeasure_bot, fun T ε hε ↦ ?_⟩
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lim := (h.tendsto_emeryTail T _ hε₂).add (h'.tendsto_emeryTail T _ hε₂)
  rw [add_zero] at h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
    fun n ↦ ?_
  simpa only [add_sub_add_comm, ENNReal.add_halves] using
    emeryTail_add_le (hYZ n) (hYZ' n) T (ε / 2) (ε / 2)

/-- Continuous linear maps preserve the convergence in the Émery topology. -/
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
multiple of the limit. -/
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

/-- Opposites of processes converging in the Émery topology converge to the opposite of the
limit. -/
protected theorem neg (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n t, AEStronglyMeasurable ((Y n - Z) t) P)
    (hYZ_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Z) · ω)) :
    TendstoEmery 𝓕 P (fun n ↦ -Y n) (-Z) := by
  simpa only [neg_smul, one_smul] using h.const_smul hYZ hYZ_rc (-1)

/-- Differences of sequences converging in the Émery topology converge to the difference of the
limits. -/
protected theorem sub (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y' n - Z') 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y n - Y' n) (Z - Z') := by
  have hYZ'_neg (n : ℕ) : (lsmul ℝ ℝ).IsControlledIntegrator (-Y' n - -Z') 𝓕 P := by
    simpa only [neg_sub_neg, neg_sub] using (hYZ' n).neg
  simpa only [sub_eq_add_neg] using h.add (h'.neg (fun n ↦ (hYZ' n).aestronglyMeasurable)
    fun n ↦ (hYZ' n).ae_isRightContinuous) hYZ hYZ'_neg

/-! ### Stopping and locality -/

/-- Stopping at a stopping time preserves the convergence in the Émery topology. -/
protected theorem stoppedProcess (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) {𝓖 : Filtration ι mΩ}
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓖 τ) :
    TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) τ) (stoppedProcess Z τ) := by
  refine ⟨by simpa only [stoppedProcess_bot] using h.tendstoInMeasure_bot, fun T ε hε ↦ ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T ε hε) (fun _ ↦ zero_le) fun n ↦
      emeryTail_stoppedProcess_le (hYZ n) hτ

/-- **The convergence in the Émery topology is local.** Let `σ k` be stopping times with
`P (σ k ≤ T) → 0` for every `T`, for instance a localizing sequence
(`ProbabilityTheory.IsPreLocalizingSequence.tendsto_measure_le`). If the processes `Y n` stopped at
`σ k` converge to `Z` stopped at `σ k` for every `k`, then the processes `Y n` converge to `Z`. -/
theorem of_stoppedProcess {𝓖 : Filtration ι mΩ} {σ : ℕ → Ω → WithTop ι}
    (hσ : ∀ k, IsStoppingTime 𝓖 (σ k))
    (hσ_tendsto : ∀ T : ι, Tendsto (fun k ↦ P {ω | σ k ω ≤ T}) atTop (𝓝 0))
    (h : ∀ k, TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) (σ k)) (stoppedProcess Z (σ k)))
    (hYZ : ∀ n t, AEStronglyMeasurable ((Y n - Z) t) P)
    (hYZ_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Z) · ω)) :
    TendstoEmery 𝓕 P Y Z := by
  refine ⟨by simpa only [stoppedProcess_bot] using (h 0).tendstoInMeasure_bot, fun T ε hε ↦ ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ₂ : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hσ_tendsto T) _ hδ₂).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ((h k).tendsto_emeryTail T ε hε) _ hδ₂] with n hn
  calc 𝓕.emeryTail P (Y n - Z) T ε
      ≤ 𝓕.emeryTail P (stoppedProcess (Y n - Z) (σ k)) T ε + P {ω | σ k ω ≤ T} :=
        emeryTail_le_emeryTail_stoppedProcess_add (hYZ n) (hYZ_rc n) (hσ k)
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hk
    _ = δ := ENNReal.add_halves δ

/-! ### Continuity of the integral in the integrator -/

variable {H : ι → Ω → ℝ}

/-- **The integral is continuous in the integrator**, uniformly on compacts in probability: if
`Y n → Z` in the Émery topology and `|H| ≤ 1`, then `∫ H dY n → ∫ H dZ` ucp. -/
theorem tendstoUcp_stochIntegral (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) (hH : IsStronglyPredictable 𝓕 H)
    (hH1 : ∀ t ω, |H t ω| ≤ 1) :
    TendstoUcp P (fun n ↦ (lsmul ℝ ℝ).stochIntegral H (Y n) 𝓕 P)
      ((lsmul ℝ ℝ).stochIntegral H Z 𝓕 P) :=
  tendstoUcp_iff.2 fun T ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T ε hε) (fun _ ↦ zero_le) fun n ↦
      measure_le_iSup_eNorm_stochIntegral_sub_le_emeryTail (hY n) hZ hH hH1 T ε

/-- **The integral is continuous in the integrator** for the Émery topology: if `Y n → Z` and
`|H| ≤ 1`, then `∫ H dY n → ∫ H dZ` in the Émery topology. -/
theorem stochIntegral_lsmul (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) (hH : IsStronglyPredictable 𝓕 H)
    (hH1 : ∀ t ω, |H t ω| ≤ 1) :
    TendstoEmery 𝓕 P (fun n ↦ (lsmul ℝ ℝ).stochIntegral H (Y n) 𝓕 P)
      ((lsmul ℝ ℝ).stochIntegral H Z 𝓕 P) := by
  refine ⟨by simpa only [stochIntegral_bot] using tendstoInMeasure_const _, fun T ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_emeryTail T ε hε) (fun _ ↦ zero_le) fun n ↦ ?_
  have hH' (t : ι) (ω : Ω) : ‖H t ω‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hH1 t ω
  have hYZ := (hY n).sub hZ
  have h_sub := ((hY n).isStochIntegrable hH hH').stochIntegral_sub_right
    (hY n).aestronglyMeasurable (hY n).ae_isRightContinuous (hZ.isStochIntegrable hH hH')
    hZ.aestronglyMeasurable hZ.ae_isRightContinuous
  have h_eq : 𝓕.emeryTail P ((lsmul ℝ ℝ).stochIntegral H (Y n - Z) 𝓕 P) T ε =
      𝓕.emeryTail P ((lsmul ℝ ℝ).stochIntegral H (Y n) 𝓕 P -
        (lsmul ℝ ℝ).stochIntegral H Z 𝓕 P) T ε :=
    emeryTail_congr <| h_sub.mono fun ω hω t ↦ by simp only [hω t, hω ⊥]
  exact h_eq.ge.trans
    (emeryTail_stochIntegral_le hYZ.aestronglyMeasurable hYZ.ae_isRightContinuous hH hH1)

end Controlled

end TendstoEmery

namespace CauchyEmery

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
    fun T ε hε ↦ (h.tendsto_emeryTail T ε hε).congr fun p ↦ emeryTail_congr ?_⟩
  · exact eventuallyEqSet_iff.2 <| by
      filter_upwards [hYY' p.1, hYY' p.2] with ω h₁ h₂
      simp only [h₁ ⊥, h₂ ⊥]
  · filter_upwards [hYY' p.1, hYY' p.2] with ω h₁ h₂ t
    simp only [Pi.sub_apply, h₁ t, h₁ ⊥, h₂ t, h₂ ⊥]

variable [CompleteSpace G] [CompleteSpace G'] [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- The increments from the time `⊥` of a Cauchy sequence in the Émery topology form a Cauchy
sequence uniformly on compacts in probability. -/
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

/-- Continuous linear maps preserve the Cauchy sequences in the Émery topology. -/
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
  obtain ⟨c, hc, hc_le⟩ : ∃ c < ∞, ∀ n ≥ R, 𝓕.emeryTail P (Y n) T (1 + c) ≤ δ := by
    have h_zero {n : ℕ} (hn : ¬ ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess (Y n) A 𝓕 P)
        (c : ℝ≥0∞) : 𝓕.emeryTail P (Y n) T (1 + c) ≤ δ :=
      (emeryTail_eq_zero_of_not_exists_isControlProcess hn
        (one_pos.trans_le le_self_add).ne').trans_le zero_le
    by_cases hk : ∃ k ≥ R, ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess (Y k) A 𝓕 P
    swap
    · exact ⟨0, ENNReal.zero_lt_top, fun n hn ↦ h_zero (fun hA ↦ hk ⟨n, hn, hA⟩) 0⟩
    obtain ⟨k, hk, hAk⟩ := hk
    refine ⟨a k, ha k, fun n hn ↦ ?_⟩
    by_cases hAn : ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess (Y n) A 𝓕 P
    swap
    · exact h_zero hAn _
    have hYk : (lsmul ℝ ℝ).IsControlledIntegrator (Y k) 𝓕 P := ⟨hY k, hY_rc k, hAk⟩
    have hYn : (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P := ⟨hY n, hY_rc n, hAn⟩
    have h_add := emeryTail_add_le (hYn.sub hYk) hYk T 1 (a k)
    rw [sub_add_cancel] at h_add
    exact h_add.trans <| (add_le_add (hN (n, k)
      ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hk⟩) (ha_le k)).trans_eq
        (ENNReal.add_halves δ)
  refine ⟨max (1 + c) ((Finset.range R).sup a),
    max_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hc⟩)
      ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun n _ ↦ ha n), fun n ↦ ?_⟩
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

/-- Under the hypotheses of dominated convergence for `W n → V`, the integrals of processes `U n`
with `‖U n‖ ≤ ‖W n - V‖` tend to `0` uniformly on compacts in probability. -/
private theorem tendstoUcp_stochIntegral_of_norm_le_sub (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W U : ℕ → ι → Ω → E} {Φ : ι → Ω → ℝ} (hU : ∀ n, IsControlIntegrable 𝓕 A (U n))
    (hΦ : ∀ T, ∀ᵐ ω ∂P, ∫⁻ s in Ioc ⊥ T, ‖Φ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (h_le : ∀ T, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T), ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W · t ω) atTop (𝓝 (V t ω)))
    (hUW : ∀ n t ω, ‖U n t ω‖ ≤ ‖W n t ω - V t ω‖) :
    TendstoUcp P (fun n ↦ B.stochIntegral (U n) X 𝓕 P) 0 := by
  have h_zero : B.stochIntegral 0 X 𝓕 P ≡ᵐ[P] 0 := by
    simpa only [zero_smul] using stochIntegral_smul (B := B) (𝓕 := 𝓕) hX hX_rc (0 : ℝ) 0
  refine (hA.tendstoUcp_stochIntegral hX hX_rc (Φ := fun t ω ↦ 2 * Φ t ω) hU .zero
    (fun S ↦ (hΦ S).mono fun ω hω ↦ ?_) (fun S ↦ ?_) ?_).congr_right h_zero
  · simp only [eNorm_mul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) hω
  · filter_upwards [h_le S, h_lim] with ω hω_le hω_lim
    -- the limit is dominated by `Φ` as well
    have hV_le : ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ S), ‖V t ω‖ ≤ Φ t ω :=
      ae_le_of_tendsto_of_tendsto_of_frequently (F₁ := fun n t ↦ ‖W n t ω‖)
        (F₂ := fun _ t ↦ Φ t ω) ((ae_restrict_of_ae hω_lim).mono fun _ h ↦ h.norm)
        (.of_forall fun _ ↦ tendsto_const_nhds) hω_le.frequently
    filter_upwards [hω_le] with n hn
    filter_upwards [hn, hV_le] with t ht ht'
    exact (hUW n t ω).trans <| (norm_sub_le _ _).trans <| (add_le_add ht ht').trans_eq
      (two_mul _).symm
  · filter_upwards [h_lim] with ω hω
    filter_upwards [hω] with t ht
    refine squeeze_zero_norm (fun n ↦ hUW n t ω) ?_
    simpa using (ht.sub_const (V t ω)).norm

/-- **Dominated convergence in the Émery topology.** Let `A` be a control process of `X`, and let
`W n` and `V` be integrable with respect to `A`. Let `Φ` be a real process with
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
    tendstoUcp_stochIntegral_of_norm_le_sub hA hX hX_rc (W := fun n ↦ W (φ n))
      (fun n ↦ (hWV n).mono ((hK n).smul (hWV n).isStronglyPredictable) fun t _ ω ↦ hU_le n t ω)
      hΦ (fun S ↦ (h_le S).mono fun ω hω ↦ hφ.tendsto_atTop.eventually hω)
      (h_lim.mono fun ω hω ↦ hω.mono fun t ht ↦ ht.comp hφ.tendsto_atTop) hU_le
  have h_eq (n : ℕ) : (lsmul ℝ ℝ).stochIntegral (K n)
      (B.stochIntegral (W (φ n)) X 𝓕 P - B.stochIntegral V X 𝓕 P) 𝓕 P ≡ᵐ[P]
      B.stochIntegral (U n) X 𝓕 P := by
    have h_sub := hA.stochIntegral_sub hX hX_rc (hW (φ n)) hV
    refine (stochIntegral_congr (X := B.stochIntegral (W (φ n) - V) X 𝓕 P)
      (h_sub.mono fun ω hω t ↦ by simp only [hω t, hω ⊥])).symm.trans ?_
    exact hA.stochIntegral_lsmul_stochIntegral hX hX_rc (hWV n)
      ((hK n).isControlIntegrable_of_bound (hK' n))
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1
    (tendstoUcp_iff.1 h_ucp T ε hε) δ hδ).exists
  refine (hKδ n).not_ge (le_trans (measure_mono_ae ?_) hn)
  filter_upwards [h_eq n] with ω hω (h_level : ε ≤ _)
  exact h_level.trans (iSup₂_mono fun t _ ↦ by rw [hω t, Pi.zero_apply, Pi.zero_apply, sub_zero])

/-- **Dominated convergence in the integrand, for bounded integrands.** If the predictable real
processes `K n` are bounded by a constant `C` and converge pointwise to `K₀`, then the integrals of
`K n` against `Z` converge to the one of `K₀` in the Émery topology. This applies to every
controlled integrator `Z`; without a control process all these integrals are `0`. -/
theorem tendstoEmery_stochIntegral_lsmul {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {Z : ι → Ω → G} {K₀ : ι → Ω → ℝ} {K : ℕ → ι → Ω → ℝ}
    (hZ : ∀ t, AEStronglyMeasurable (Z t) P) (hZ_rc : ∀ᵐ ω ∂P, IsRightContinuous (Z · ω))
    (hK : ∀ n, IsStronglyPredictable 𝓕 (K n)) {C : ℝ} (hK_le : ∀ n t ω, |K n t ω| ≤ C)
    (hK_lim : ∀ t ω, Tendsto (K · t ω) atTop (𝓝 (K₀ t ω))) :
    𝓕.TendstoEmery P (fun n ↦ (lsmul ℝ ℝ).stochIntegral (K n) Z 𝓕 P)
      ((lsmul ℝ ℝ).stochIntegral K₀ Z 𝓕 P) := by
  by_cases h : ∃ A : ι → Ω → ℝ, (lsmul ℝ ℝ).IsControlProcess Z A 𝓕 P
  swap
  · -- without a control process all the integrals vanish
    have h_zero (V : ι → Ω → ℝ) : (lsmul ℝ ℝ).stochIntegral V Z 𝓕 P = 0 :=
      stochIntegral_of_not_isStochIntegrable fun hV ↦
        let ⟨A, hA, _⟩ := isStochIntegrable_iff.1 hV
        h ⟨A, hA⟩
    simpa only [h_zero] using Filtration.tendstoEmery_const (𝓕 := 𝓕) (P := P) (0 : ι → Ω → G)
  obtain ⟨A, hA⟩ := h
  have hK_int (n : ℕ) : IsControlIntegrable 𝓕 A (K n) :=
    (hK n).isControlIntegrable_of_bound fun t ω ↦ by
      simpa only [Real.norm_eq_abs] using hK_le n t ω
  have hC : IsControlIntegrable 𝓕 A fun _ _ ↦ C := .const C
  have hK₀ : IsControlIntegrable 𝓕 A K₀ :=
    hC.norm.of_tendsto (l := atTop) (fun n ↦ (hK n)) (fun n t _ ω ↦ by
      simpa only [Real.norm_eq_abs] using (hK_le n t ω).trans (le_abs_self C)) hK_lim
  exact hA.tendstoEmery_stochIntegral hZ hZ_rc hK_int hK₀
    (Φ := fun _ _ ↦ C) (fun T ↦ ae_of_all _ fun ω ↦ hC.lintegral_ne_top ω T)
    (fun _ ↦ ae_of_all _ fun ω ↦ .of_forall fun n ↦ ae_of_all _ fun t ↦ by
      simpa only [Real.norm_eq_abs] using hK_le n t ω)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ hK_lim t ω)

end ContinuousLinearMap
