/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Integral
public import TauCeti.Probability.Process.FiniteVariation
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Stieltjes.VectorMeasure
import TauCeti.Probability.Process.Stopping

/-!
# The Stieltjes integral against a process of finite variation

Let `A : ι → Ω → F` be a process of finite variation with values in a Banach space, `V : ι → Ω → E`
a process and `B : E →L[ℝ] F →L[ℝ] G` a continuous bilinear map. If every path of `V` is integrable
for the variation of the corresponding path of `A` on each interval `(⊥, t]`, the integral
`∫_{(⊥, t]} B(V, dA)` is defined path by path, as the Lebesgue-Stieltjes integral
`TauCeti.stieltjesIntegral`. This file studies it as a process. There is no moment condition, and no
measure on `Ω`. The time index may have gaps: on `ℕ` the integral is the discrete transform
`∑ k ∈ (0, n], B(V k, A k - A (k - 1))`.

This is the integral which stochastic integrals against semimartingales extend: the part of finite
variation of a semimartingale is integrated in this way.

## Main definitions

* `TauCeti.StieltjesIntegrable V A`: every path of `V` is integrable, up to every time, for the
  variation of the Stieltjes measure of the path of `A`.
* `TauCeti.stieltjesIntegralProcess B V A`: the process `t ↦ ∫_{(⊥, t]} B(V, dA)`.

## Main statements

* `MeasureTheory.IsStronglyProgressive.stieltjesIntegrable_of_bddAbove`: a progressive process with
  paths bounded on every `[⊥, t]` is integrable against every process of finite variation.
* `TauCeti.stieltjesIntegralProcess_add_left`, `TauCeti.stieltjesIntegralProcess_add_right` and the
  similar statements: linearity in the integrand and in the integrator.
* `TauCeti.StieltjesIntegrable.hasFiniteVariation_stieltjesIntegralProcess`: the integral process
  has finite variation.
* `MeasureTheory.StronglyAdapted.stieltjesIntegralProcess`: the integral process of a progressive
  process against an adapted process is adapted.
* `TauCeti.stoppedProcess_stieltjesIntegralProcess`,
  `TauCeti.stopIndicator_stieltjesIntegralProcess`: stopping the integral process amounts to
  stopping the integrator. By `TauCeti.HasFiniteVariation.stieltjesIntegralProcess_ite_le`, it also
  amounts to replacing `V` by `0` after the stopping time.
* `TauCeti.HasFiniteVariation.tendstoUniformlyOn_stieltjesIntegralProcess`: dominated convergence,
  uniformly on every `[⊥, T]`, on each path.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.1 and
  §23.2.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter III, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/Integral.lean` by Rémy Degenne, declarations `StieltjesIntegrable`,
`stieltjesIntegralProcess` and the lemmas about them on linearity, paths, adaptedness, integrability
and stopping. The proofs rest on Tau Ceti's Stieltjes integral of a function and are different.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {ι Ω E F G : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F] [NormedAddCommGroup G]
  {V W : ι → Ω → E} {A A' : ι → Ω → F}

namespace TauCeti

/-! ### Integrable processes -/

/-- A process `V` is **Stieltjes integrable** against a process `A` if, for all `ω` and `t`, the
path of `V` is integrable for the variation of the Stieltjes measure of the path of `A` up to
`t`. -/
def StieltjesIntegrable (V : ι → Ω → E) (A : ι → Ω → F) : Prop :=
  ∀ ω t, (stieltjesMeasureIic (A · ω) t).Integrable (V · ω)

/-- Unfolding `StieltjesIntegrable`. -/
theorem stieltjesIntegrable_iff :
    StieltjesIntegrable V A ↔ ∀ ω t, (stieltjesMeasureIic (A · ω) t).Integrable (V · ω) := .rfl

/-- The zero process is Stieltjes integrable against every process. -/
@[simp]
theorem stieltjesIntegrable_zero_left : StieltjesIntegrable (0 : ι → Ω → E) A :=
  fun _ _ ↦ integrable_zero _ _ _

/-- Every process is Stieltjes integrable against a process constant in time. -/
@[simp]
theorem stieltjesIntegrable_const_right (c : Ω → F) : StieltjesIntegrable V fun _ : ι ↦ c :=
  fun ω t ↦ by simp

/-- Stieltjes integrability does not change when a process constant in time is added to the
integrator. -/
@[simp]
theorem stieltjesIntegrable_add_const_right_iff (c : Ω → F) :
    StieltjesIntegrable V (fun t ω ↦ A t ω + c ω) ↔ StieltjesIntegrable V A := by
  simp only [stieltjesIntegrable_iff, stieltjesMeasureIic_add_const]

namespace StieltjesIntegrable

/-- The sum of two Stieltjes integrable processes is Stieltjes integrable. -/
theorem add (hV : StieltjesIntegrable V A) (hW : StieltjesIntegrable W A) :
    StieltjesIntegrable (V + W) A :=
  fun ω t ↦ (hV ω t).add (hW ω t)

/-- The opposite of a Stieltjes integrable process is Stieltjes integrable. -/
theorem neg (hV : StieltjesIntegrable V A) : StieltjesIntegrable (-V) A :=
  fun ω t ↦ (hV ω t).neg

/-- The difference of two Stieltjes integrable processes is Stieltjes integrable. -/
theorem sub (hV : StieltjesIntegrable V A) (hW : StieltjesIntegrable W A) :
    StieltjesIntegrable (V - W) A :=
  fun ω t ↦ (hV ω t).sub (hW ω t)

/-- A scalar multiple of a Stieltjes integrable process is Stieltjes integrable. -/
theorem const_smul [NormedSpace ℝ E] (hV : StieltjesIntegrable V A) (c : ℝ) :
    StieltjesIntegrable (c • V) A :=
  fun ω t ↦ (hV ω t).smul c

/-- A process with strongly measurable paths, whose norm is at most the norm of a Stieltjes
integrable process, is Stieltjes integrable. -/
theorem mono {E' : Type*} [NormedAddCommGroup E'] {U : ι → Ω → E'} (hV : StieltjesIntegrable V A)
    (hU : ∀ ω, StronglyMeasurable (U · ω)) (h : ∀ t ω, ‖U t ω‖ ≤ ‖V t ω‖) :
    StieltjesIntegrable U A :=
  fun ω t ↦ (hV ω t).mono (hU ω).aestronglyMeasurable (ae_of_all _ fun s ↦ h s ω)

/-- A process which is Stieltjes integrable against two processes of finite variation is Stieltjes
integrable against their sum. -/
theorem add_right [OrderBot ι] (hVA : StieltjesIntegrable V A) (hVA' : StieltjesIntegrable V A')
    (hA : HasFiniteVariation A) (hA' : HasFiniteVariation A') : StieltjesIntegrable V (A + A') := by
  intro ω t
  rw [show ((A + A') · ω) = (A · ω) + (A' · ω) from rfl,
    (hA.locallyBoundedVariationOn ω).stieltjesMeasureIic_add (hA'.locallyBoundedVariationOn ω)]
  exact (hVA ω t).add_vectorMeasure (hVA' ω t)

/-- Stieltjes integrability against `A` implies Stieltjes integrability against `A` stopped at any
random time. -/
theorem stoppedProcess [Nonempty ι] (hVA : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable V (stoppedProcess A τ) := by
  intro ω t
  cases h : τ ω with
  | top => simpa [stoppedProcess_apply, h] using hVA ω t
  | coe a =>
    have h_path : (MeasureTheory.stoppedProcess A τ · ω) = fun s ↦ A (min s a) ω :=
      funext fun s ↦ stoppedProcess_of_eq_coe h s
    rw [h_path, stieltjesMeasureIic_comp_min (A · ω)]
    exact hVA ω _

/-- Stieltjes integrability against `A` implies Stieltjes integrability against `1_{τ > ⊥} A^τ`, for
any random time `τ`. -/
theorem stopIndicator [OrderBot ι] (hVA : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable V (stopIndicator τ A) := by
  intro ω t
  obtain ⟨-, h⟩ | ⟨-, h⟩ | ⟨a, -, h⟩ := stopIndicator_path_cases τ A ω <;> rw [h]
  · simp
  · exact hVA ω t
  · rw [stieltjesMeasureIic_comp_min (A · ω)]
    exact hVA ω _

end StieltjesIntegrable

/-- A process with strongly measurable paths which are bounded on each interval `(⊥, t]` is
Stieltjes integrable against every process of finite variation. -/
theorem HasFiniteVariation.stieltjesIntegrable_of_bddAbove [OrderBot ι] (hA : HasFiniteVariation A)
    (hV : ∀ ω, StronglyMeasurable (V · ω)) (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Ioc ⊥ t)) :
    StieltjesIntegrable V A := by
  intro ω t
  obtain ⟨K, hK⟩ := h ω t
  exact (hA.locallyBoundedVariationOn ω).integrable_stieltjesMeasureIic_of_norm_le
    (hA.isRightContinuous ω) (hV ω).aestronglyMeasurable fun s hs ↦ hK (mem_image_of_mem _ hs)

variable [OrderBot ι] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G}

/-! ### The integral process -/

/-- The **Stieltjes integral process** `t ↦ ∫_{(⊥, t]} B(V, dA)` of a process `V` against a process
`A` of finite variation, for a continuous bilinear map `B`. It is defined path by path. -/
noncomputable def stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) : ι → Ω → G :=
  fun t ω ↦ stieltjesIntegral B (V · ω) (A · ω) t

/-- The value of the Stieltjes integral process is the Stieltjes integral of the paths. -/
theorem stieltjesIntegralProcess_apply (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (A : ι → Ω → F)
    (t : ι) (ω : Ω) :
    stieltjesIntegralProcess B V A t ω = stieltjesIntegral B (V · ω) (A · ω) t := (rfl)

/-- The Stieltjes integral process vanishes at `⊥`. -/
@[simp]
theorem stieltjesIntegralProcess_bot : stieltjesIntegralProcess B V A ⊥ = 0 := by
  ext ω
  simp [stieltjesIntegralProcess_apply]

/-! ### Linearity -/

/-- The Stieltjes integral process of the zero process vanishes. -/
@[simp]
theorem stieltjesIntegralProcess_zero_left :
    stieltjesIntegralProcess B (0 : ι → Ω → E) A = 0 := by
  ext t ω
  exact stieltjesIntegral_zero_left

/-- The Stieltjes integral process is additive in the integrand. -/
theorem stieltjesIntegralProcess_add_left (hV : StieltjesIntegrable V A)
    (hW : StieltjesIntegrable W A) :
    stieltjesIntegralProcess B (V + W) A =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess B W A := by
  ext t ω
  exact stieltjesIntegral_add (hV ω t) (hW ω t)

/-- The Stieltjes integral process of `-V` is the opposite of that of `V`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_left :
    stieltjesIntegralProcess B (-V) A = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg

/-- The Stieltjes integral process of a difference is the difference of the integral processes. -/
theorem stieltjesIntegralProcess_sub_left (hV : StieltjesIntegrable V A)
    (hW : StieltjesIntegrable W A) :
    stieltjesIntegralProcess B (V - W) A =
      stieltjesIntegralProcess B V A - stieltjesIntegralProcess B W A := by
  ext t ω
  exact stieltjesIntegral_sub (hV ω t) (hW ω t)

/-- The Stieltjes integral process commutes with scalar multiplication of the integrand. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_left (c : ℝ) :
    stieltjesIntegralProcess B (c • V) A = c • stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_const_smul c

/-- The Stieltjes integral process is additive in the integrator. -/
theorem stieltjesIntegralProcess_add_right (hA : HasFiniteVariation A)
    (hA' : HasFiniteVariation A') (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') :
    stieltjesIntegralProcess B V (A + A') =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess B V A' := by
  ext t ω
  exact (hA.locallyBoundedVariationOn ω).stieltjesIntegral_add_right
    (hA'.locallyBoundedVariationOn ω) (hVA ω t) (hVA' ω t)

/-- The Stieltjes integral process against `-A` is the opposite of that against `A`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_right :
    stieltjesIntegralProcess B V (-A) = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg_right

/-- The Stieltjes integral process against a difference is the difference of the integral
processes. -/
theorem stieltjesIntegralProcess_sub_right (hA : HasFiniteVariation A)
    (hA' : HasFiniteVariation A') (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') :
    stieltjesIntegralProcess B V (A - A') =
      stieltjesIntegralProcess B V A - stieltjesIntegralProcess B V A' := by
  ext t ω
  exact (hA.locallyBoundedVariationOn ω).stieltjesIntegral_sub_right
    (hA'.locallyBoundedVariationOn ω) (hVA ω t) (hVA' ω t)

/-- The Stieltjes integral process commutes with scalar multiplication of the integrator. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_right (c : ℝ) :
    stieltjesIntegralProcess B V (c • A) = c • stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_const_smul_right c

/-- The Stieltjes integral process against a process constant in time vanishes. -/
@[simp]
theorem stieltjesIntegralProcess_const_right (c : Ω → F) :
    stieltjesIntegralProcess B V (fun _ ↦ c) = 0 := by
  ext t ω
  exact stieltjesIntegral_const_right (c ω)

/-- Adding a process constant in time to the integrator does not change the Stieltjes integral
process. -/
@[simp]
theorem stieltjesIntegralProcess_add_const_right (c : Ω → F) :
    stieltjesIntegralProcess B V (fun t ω ↦ A t ω + c ω) = stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_add_const_right (c ω)

/-! ### Paths -/

/-- The Stieltjes integral process against a process of finite variation has finite variation. -/
theorem StieltjesIntegrable.hasFiniteVariation_stieltjesIntegralProcess
    (hVA : StieltjesIntegrable V A) (hA : HasFiniteVariation A) (B : E →L[ℝ] F →L[ℝ] G) :
    HasFiniteVariation (stieltjesIntegralProcess B V A) where
  isRightContinuous ω := (hA.locallyBoundedVariationOn ω).isRightContinuous_stieltjesIntegral
    (hA.isRightContinuous ω) (hVA ω)
  locallyBoundedVariationOn ω :=
    (hA.locallyBoundedVariationOn ω).locallyBoundedVariationOn_stieltjesIntegral
      (hA.isRightContinuous ω) (hVA ω)

/-- The Stieltjes integral process against a process of finite variation has càdlàg paths. The
values need not be in a complete space. -/
theorem StieltjesIntegrable.isCadlag_stieltjesIntegralProcess (hVA : StieltjesIntegrable V A)
    (hA : HasFiniteVariation A) (B : E →L[ℝ] F →L[ℝ] G) (ω : Ω) :
    IsCadlag (stieltjesIntegralProcess B V A · ω) :=
  (hA.locallyBoundedVariationOn ω).isCadlag_stieltjesIntegral (hA.isRightContinuous ω) (hVA ω)

/-- **Dominated convergence** for the Stieltjes integral process, on a path: if `W n → V` almost
everywhere for the variation of the Stieltjes measure of the path of `A` up to `T`, and the `W n`
are dominated by a function integrable for this variation, then the integrals of the `W n` converge
to that of `V` uniformly on `[⊥, T]`. -/
theorem HasFiniteVariation.tendstoUniformlyOn_stieltjesIntegralProcess (hA : HasFiniteVariation A)
    {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated] {W : κ → ι → Ω → E} {ω : Ω} {T : ι}
    (bound : ι → ℝ)
    (hW : ∀ᶠ n in l,
      AEStronglyMeasurable (W n · ω) (stieltjesMeasureIic (A · ω) T).variation)
    (h_le : ∀ᶠ n in l, ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) T).variation, ‖W n s ω‖ ≤ bound s)
    (h_bound : Integrable bound (stieltjesMeasureIic (A · ω) T).variation)
    (h_lim : ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) T).variation,
      Tendsto (W · s ω) l (𝓝 (V s ω))) :
    TendstoUniformlyOn (fun n t ↦ stieltjesIntegralProcess B (W n) A t ω)
      (stieltjesIntegralProcess B V A · ω) l (Iic T) :=
  (hA.locallyBoundedVariationOn ω).tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence
    (hA.isRightContinuous ω) bound hW h_le h_bound h_lim

/-! ### Stopping -/

/-- Stopping the Stieltjes integral process at a random time amounts to stopping the integrator. The
time need not be a stopping time. -/
theorem stoppedProcess_stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) (τ : Ω → WithTop ι) :
    stoppedProcess (stieltjesIntegralProcess B V A) τ =
      stieltjesIntegralProcess B V (stoppedProcess A τ) := by
  ext t ω
  cases h : τ ω with
  | top => simp [stoppedProcess_apply, stieltjesIntegralProcess_apply, h]
  | coe a =>
    have h_path : (stoppedProcess A τ · ω) = fun s ↦ A (min s a) ω :=
      funext fun s ↦ stoppedProcess_of_eq_coe h s
    rw [stieltjesIntegralProcess_apply, h_path, stieltjesIntegral_comp_min B (V · ω) (A · ω),
      stoppedProcess_of_eq_coe h, stieltjesIntegralProcess_apply]

/-- Stopping the Stieltjes integral process at a random time `τ` and replacing it by `0` where
`τ = ⊥` amounts to doing so with the integrator. -/
theorem stopIndicator_stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) (τ : Ω → WithTop ι) :
    stopIndicator τ (stieltjesIntegralProcess B V A) =
      stieltjesIntegralProcess B V (stopIndicator τ A) := by
  ext t ω
  by_cases hτ : ⊥ < τ ω
  · have h (s : ι) : stopIndicator τ A s ω = stoppedProcess A τ s ω := by
      rw [stopIndicator_apply, ite_eq_left hτ, stoppedProcess_apply]
    rw [stopIndicator_apply, ite_eq_left hτ,
      ← stoppedProcess_apply (stieltjesIntegralProcess B V A),
      stoppedProcess_stieltjesIntegralProcess, stieltjesIntegralProcess_apply,
      stieltjesIntegralProcess_apply]
    simp only [h]
  · have h (s : ι) : stopIndicator τ A s ω = 0 :=
      stopIndicator_apply_of_eq_bot (not_bot_lt_iff.1 hτ)
    simp [stieltjesIntegralProcess_apply, h, stopIndicator_apply_of_eq_bot (not_bot_lt_iff.1 hτ)]

/-- Stopping the Stieltjes integral process at a random time `τ` amounts to replacing the integrand
by `0` after `τ`. -/
theorem HasFiniteVariation.stieltjesIntegralProcess_ite_le (hA : HasFiniteVariation A)
    (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (τ : Ω → WithTop ι) :
    stieltjesIntegralProcess B (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) A =
      stoppedProcess (stieltjesIntegralProcess B V A) τ := by
  ext t ω
  cases h : τ ω with
  | top => simp [stoppedProcess_apply, stieltjesIntegralProcess_apply, h]
  | coe a =>
    have h_path : (fun s : ι ↦ if (s : WithTop ι) ≤ τ ω then V s ω else 0) =
        (Iic a).indicator (V · ω) := by
      ext s
      simp [indicator_apply, h]
    rw [stieltjesIntegralProcess_apply, h_path,
      (hA.locallyBoundedVariationOn ω).stieltjesIntegral_indicator_Iic (hA.isRightContinuous ω),
      stoppedProcess_of_eq_coe h, stieltjesIntegralProcess_apply]

end TauCeti

/-! ### Progressive integrands -/

namespace MeasureTheory

open TauCeti

variable [OrderBot ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- A strongly progressive process whose paths are bounded on each interval `[⊥, t]` is Stieltjes
integrable against every process of finite variation. -/
theorem IsStronglyProgressive.stieltjesIntegrable_of_bddAbove (hV : IsStronglyProgressive 𝓕 V)
    (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) (hA : HasFiniteVariation A) :
    StieltjesIntegrable V A :=
  hA.stieltjesIntegrable_of_bddAbove
    (fun _ ↦ hV.stronglyMeasurable_uncurry.comp_measurable measurable_prodMk_right)
    fun ω t ↦ (h ω t).mono (image_mono Ioc_subset_Iic_self)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- The Stieltjes integral process of a strongly progressive process against a strongly adapted
process of finite variation is strongly adapted. The space of values of the integrand need not be
separable. -/
theorem StronglyAdapted.stieltjesIntegralProcess (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hV : IsStronglyProgressive 𝓕 V)
    (hVA : StieltjesIntegrable V A) (B : E →L[ℝ] F →L[ℝ] G) :
    StronglyAdapted 𝓕 (stieltjesIntegralProcess B V A) := by
  have hv (ω : Ω) := (hA_fv.locallyBoundedVariationOn ω).boundedVariationOn_comp_min
  have h_eq (ω : Ω) (t : ι) := (hA_fv.locallyBoundedVariationOn ω).stieltjesMeasureIic_eq t
  have h := hV.stronglyAdapted_setIntegral_stieltjesMeasure hA hv hA_fv.isRightContinuous ⊥
    (fun ω t ↦ h_eq ω t ▸ (hVA ω t).restrict) B
  simpa only [← h_eq, ← stieltjesIntegral_def, ← stieltjesIntegralProcess_apply] using h

end MeasureTheory
