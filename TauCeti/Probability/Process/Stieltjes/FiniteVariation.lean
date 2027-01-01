/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Integral
public import TauCeti.Probability.Process.FiniteVariation
import TauCeti.Probability.Process.Stieltjes.VectorMeasure
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The Stieltjes integral against a process of finite variation

Let `A : ι → Ω → F` be a process of finite variation with values in a Banach space, `V : ι → Ω → E`
a process and `B : E →L[ℝ] F →L[ℝ] G` a continuous bilinear map. If every path of `V` is integrable
for the variation of the corresponding path of `A` on each interval `(⊥, t]`, the integral
`∫_{(⊥, t]} B(V, dA)` is defined path by path, as the Lebesgue-Stieltjes integral
`TauCeti.stieltjesIntegral`. This file studies it as a process. There is no moment condition, and no
measure on `Ω`. The time index may have gaps: on `ℕ`, if `G` is complete, the integral is the
discrete transform `∑ k ∈ (0, n], B(V k, A k - A (k - 1))`. If `G` is not complete, all these
integrals are `0`, by the convention for integrals with values in such a space.

This is the integral which stochastic integrals against semimartingales extend: the part of finite
variation of a semimartingale is integrated in this way.

## Main definitions

* `TauCeti.StieltjesIntegrable V A`: every path of `V` is integrable, up to every time, for the
  variation of the Stieltjes measure of the path of `A`.
* `ContinuousLinearMap.stieltjesIntegralProcess B V A`: the process `t ↦ ∫_{(⊥, t]} B(V, dA)`.

## Main statements

* `TauCeti.HasFiniteVariation.variation_stieltjesMeasureIic_eq`: the variation of the Stieltjes
  measure of a path up to `t` is the Stieltjes measure of the path of the variation process,
  restricted to `[⊥, t]`. `LocallyBoundedVariationOn.variation_stieltjesMeasureIic_eq` is the
  statement for one path.
* `MeasureTheory.IsStronglyProgressive.stieltjesIntegrable_of_bddAbove`: a strongly progressive
  process with paths bounded on every `[⊥, t]` is Stieltjes integrable against every process.
* `ContinuousLinearMap.stieltjesIntegralProcess_add_left`,
  `ContinuousLinearMap.stieltjesIntegralProcess_add_cbm`,
  `ContinuousLinearMap.stieltjesIntegralProcess_add_right` and the similar statements: linearity in
  the integrand, for Stieltjes integrable processes, in the bilinear map, and in the integrator, for
  Stieltjes integrable processes and integrators with paths of locally bounded variation.
* `TauCeti.StieltjesIntegrable.hasFiniteVariation_stieltjesIntegralProcess`: the integral process of
  a Stieltjes integrable process against a process of finite variation has finite variation.
* `MeasureTheory.StronglyAdapted.stieltjesIntegralProcess`: the integral process of a strongly
  progressive Stieltjes integrable process against a strongly adapted process of finite variation is
  strongly adapted.
* `ContinuousLinearMap.stoppedProcess_stieltjesIntegralProcess`,
  `ContinuousLinearMap.stopIndicator_stieltjesIntegralProcess`: stopping the integral process
  amounts to stopping the integrator. By
  `TauCeti.HasFiniteVariation.stieltjesIntegralProcess_ite_le`, it also amounts to replacing `V` by
  `0` after the stopping time.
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

open Filter MeasureTheory Set TauCeti
open scoped Topology

variable {ι Ω E F G : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F] [NormedAddCommGroup G]
  {V W : ι → Ω → E} {A A' : ι → Ω → F}

/-! ### The variation of the Stieltjes measures of the paths -/

/-- For a right-continuous path of locally bounded variation, the variation of its Stieltjes measure
up to `t` is the restriction to `Iic t` of the Stieltjes measure of the path of the variation
process, computed from any starting time `a`. -/
theorem LocallyBoundedVariationOn.variation_stieltjesMeasureIic_eq [OrderBot ι] {ω : Ω}
    (hA : LocallyBoundedVariationOn (A · ω) univ) (hA_rc : IsRightContinuous (A · ω)) (a t : ι) :
    (stieltjesMeasureIic (A · ω) t).variation =
      (stieltjesMeasureOfMono (TauCeti.variationProcess A a · ω)).restrict (Iic t) := by
  rw [Measure.restrict_congr_set (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t),
    ← hA.restrict_Ioc_bot_stieltjesMeasureIic hA_rc,
    VectorMeasure.variation_restrict measurableSet_Ioc, hA.stieltjesMeasureIic_eq]
  exact hA.restrict_Ioc_variation_stieltjesMeasure hA_rc _ ⊥ a

namespace TauCeti

/-- For a process of finite variation, the variation of the Stieltjes measure of a path up to `t` is
the restriction to `Iic t` of the Stieltjes measure of the path of the variation process, computed
from any starting time `a`. -/
theorem HasFiniteVariation.variation_stieltjesMeasureIic_eq [OrderBot ι]
    (hA : HasFiniteVariation A) (ω : Ω) (a t : ι) :
    (stieltjesMeasureIic (A · ω) t).variation =
      (stieltjesMeasureOfMono (TauCeti.variationProcess A a · ω)).restrict (Iic t) :=
  (hA.locallyBoundedVariationOn ω).variation_stieltjesMeasureIic_eq (hA.isRightContinuous ω) a t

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

/-- Every process is Stieltjes integrable against the zero process. -/
@[simp]
theorem stieltjesIntegrable_zero_right : StieltjesIntegrable V (0 : ι → Ω → F) :=
  stieltjesIntegrable_const_right 0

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
theorem const_smul {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hV : StieltjesIntegrable V A) (c : 𝕜) : StieltjesIntegrable (c • V) A :=
  fun ω t ↦ (hV ω t).smul c

/-- Let `V` be Stieltjes integrable against `A`. A process `U` is Stieltjes integrable against `A`
if, for the variation of the Stieltjes measure of each path of `A` up to each time, the path of `U`
is almost everywhere strongly measurable and its norm is almost everywhere at most a constant
multiple of the norm of the path of `V`. -/
theorem of_le_mul {E' : Type*} [NormedAddCommGroup E'] {U : ι → Ω → E'} {c : ℝ}
    (hV : StieltjesIntegrable V A)
    (hU : ∀ ω t, AEStronglyMeasurable (U · ω) (stieltjesMeasureIic (A · ω) t).variation)
    (h : ∀ ω t, ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) t).variation, ‖U s ω‖ ≤ c * ‖V s ω‖) :
    StieltjesIntegrable U A :=
  fun ω t ↦ ((hV ω t).norm.const_mul c).mono' (hU ω t) (h ω t)

/-- Let `V` be Stieltjes integrable against `A`. A process `U` is Stieltjes integrable against `A`
if, for the variation of the Stieltjes measure of each path of `A` up to each time, the path of `U`
is almost everywhere strongly measurable and its norm is almost everywhere at most the norm of the
path of `V`. -/
theorem mono {E' : Type*} [NormedAddCommGroup E'] {U : ι → Ω → E'} (hV : StieltjesIntegrable V A)
    (hU : ∀ ω t, AEStronglyMeasurable (U · ω) (stieltjesMeasureIic (A · ω) t).variation)
    (h : ∀ ω t, ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) t).variation, ‖U s ω‖ ≤ ‖V s ω‖) :
    StieltjesIntegrable U A :=
  hV.of_le_mul (c := 1) hU fun ω t ↦ (h ω t).mono fun _ hs ↦ hs.trans_eq (one_mul _).symm

/-- A process which is Stieltjes integrable against two processes with paths of locally bounded
variation is Stieltjes integrable against their sum. -/
theorem add_right [OrderBot ι] (hVA : StieltjesIntegrable V A) (hVA' : StieltjesIntegrable V A')
    (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) : StieltjesIntegrable V (A + A') := by
  intro ω t
  have h_path : ((A + A') · ω) = (A · ω) + (A' · ω) := by
    funext s
    simp only [Pi.add_apply]
  rw [h_path, (hA ω).stieltjesMeasureIic_add (hA' ω)]
  exact (hVA ω t).add_vectorMeasure (hVA' ω t)

/-- Stieltjes integrability against `A` implies Stieltjes integrability against `-A`. -/
theorem neg_right (hVA : StieltjesIntegrable V A) : StieltjesIntegrable V (-A) := by
  intro ω t
  have h_path : ((-A) · ω) = -(A · ω) := by
    funext s
    simp only [Pi.neg_apply]
  rw [h_path, stieltjesMeasureIic_neg]
  exact (hVA ω t).neg_vectorMeasure

/-- A process which is Stieltjes integrable against two processes with paths of locally bounded
variation is Stieltjes integrable against their difference. -/
theorem sub_right [OrderBot ι] (hVA : StieltjesIntegrable V A) (hVA' : StieltjesIntegrable V A')
    (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) : StieltjesIntegrable V (A - A') := by
  rw [sub_eq_add_neg]
  exact hVA.add_right hVA'.neg_right hA fun ω ↦ (hA' ω).neg

/-- Stieltjes integrability against `A` implies Stieltjes integrability against the scalar multiples
of `A`. -/
theorem const_smul_right {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    (hVA : StieltjesIntegrable V A) (c : 𝕜) : StieltjesIntegrable V (c • A) := by
  intro ω t
  have h_path : ((c • A) · ω) = c • (A · ω) := by
    funext s
    simp only [Pi.smul_apply]
  rw [h_path, stieltjesMeasureIic_const_smul, VectorMeasure.Integrable,
    VectorMeasure.variation_smul]
  exact (hVA ω t).smul_measure_nnreal

/-- Stieltjes integrability against `A` implies Stieltjes integrability against `A` stopped at any
random time. -/
theorem stoppedProcess [Nonempty ι] (hVA : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable V (stoppedProcess A τ) := by
  intro ω t
  cases h : τ ω with
  | top => simpa [stoppedProcess_apply, h] using hVA ω t
  | coe a =>
    have h_path : (MeasureTheory.stoppedProcess A τ · ω) = fun s ↦ A (min s a) ω :=
      funext fun s ↦ by rw [stoppedProcess_of_eq h, WithTop.untopD_coe, min_comm a]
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

/-- Replacing a Stieltjes integrable process by `0` after a random time preserves Stieltjes
integrability. The time need not be a stopping time. -/
theorem ite_le (hVA : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) A := by
  intro ω t
  cases h : τ ω with
  | top => simpa [h] using hVA ω t
  | coe a =>
    have h_path : (fun s : ι ↦ if (s : WithTop ι) ≤ τ ω then V s ω else 0) =
        (Iic a).indicator (V · ω) := by
      ext s
      simp [indicator_apply, h]
    rw [h_path]
    exact (hVA ω t).indicator measurableSet_Iic

end StieltjesIntegrable

/-- A process with strongly measurable paths which are bounded on each interval `Iic t` is Stieltjes
integrable against every process. The integrator need not have finite variation: where the path of
`A` stopped at `t` does not have bounded variation, its Stieltjes measure up to `t` is `0`. -/
theorem stieltjesIntegrable_of_bddAbove (hV : ∀ ω, StronglyMeasurable (V · ω))
    (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) : StieltjesIntegrable V A := by
  intro ω t
  obtain ⟨K, hK⟩ := h ω t
  have h_mem : ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) t).variation, s ∈ Iic t := by
    simpa [ae_iff, ← Ioi_def] using variation_stieltjesMeasureIic_Ioi (A · ω) t
  exact ⟨(hV ω).aestronglyMeasurable,
    .of_bounded (h_mem.mono fun s hs ↦ hK (mem_image_of_mem _ hs))⟩

end TauCeti

section Integral

variable [OrderBot ι] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {B C : E →L[ℝ] F →L[ℝ] G}

namespace ContinuousLinearMap

/-! ### The integral process -/

/-- The **Stieltjes integral process** `t ↦ ∫_{(⊥, t]} B(V, dA)` of a process `V` against a process
`A` of finite variation, for a continuous bilinear map `B`. It is defined path by path, and is `0`
where the path of `V` is not integrable, or if `G` is not complete. -/
noncomputable def stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) : ι → Ω → G :=
  fun t ω ↦ stieltjesIntegral B (V · ω) (A · ω) t

/-- The value of the Stieltjes integral process is the Stieltjes integral of the paths. -/
theorem stieltjesIntegralProcess_apply (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (A : ι → Ω → F)
    (t : ι) (ω : Ω) :
    B.stieltjesIntegralProcess V A t ω = stieltjesIntegral B (V · ω) (A · ω) t := (rfl)

/-- The Stieltjes integral process vanishes at `⊥`. -/
@[simp]
theorem stieltjesIntegralProcess_bot : B.stieltjesIntegralProcess V A ⊥ = 0 := by
  ext ω
  simp [stieltjesIntegralProcess_apply]

/-! ### Linearity in the integrand and in the bilinear map -/

/-- The Stieltjes integral process of the zero process vanishes. -/
@[simp]
theorem stieltjesIntegralProcess_zero_left :
    B.stieltjesIntegralProcess (0 : ι → Ω → E) A = 0 := by
  ext t ω
  exact stieltjesIntegral_zero_left

/-- The Stieltjes integral process is additive in the integrand, for processes which are Stieltjes
integrable against `A`. -/
theorem stieltjesIntegralProcess_add_left (hV : StieltjesIntegrable V A)
    (hW : StieltjesIntegrable W A) :
    B.stieltjesIntegralProcess (V + W) A =
      B.stieltjesIntegralProcess V A + B.stieltjesIntegralProcess W A := by
  ext t ω
  exact stieltjesIntegral_add (hV ω t) (hW ω t)

/-- The Stieltjes integral process of `-V` is the opposite of that of `V`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_left :
    B.stieltjesIntegralProcess (-V) A = -B.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_neg

/-- The Stieltjes integral process of a difference is the difference of the integral processes, for
processes which are Stieltjes integrable against `A`. -/
theorem stieltjesIntegralProcess_sub_left (hV : StieltjesIntegrable V A)
    (hW : StieltjesIntegrable W A) :
    B.stieltjesIntegralProcess (V - W) A =
      B.stieltjesIntegralProcess V A - B.stieltjesIntegralProcess W A := by
  ext t ω
  exact stieltjesIntegral_sub (hV ω t) (hW ω t)

/-- The Stieltjes integral process commutes with scalar multiplication of the integrand. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_left (c : ℝ) :
    B.stieltjesIntegralProcess (c • V) A = c • B.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_const_smul c

/-- The Stieltjes integral process for the zero bilinear map vanishes. -/
@[simp]
theorem stieltjesIntegralProcess_zero_cbm :
    (0 : E →L[ℝ] F →L[ℝ] G).stieltjesIntegralProcess V A = 0 := by
  ext t ω
  exact stieltjesIntegral_zero_cbm

/-- The Stieltjes integral process is additive in the bilinear map. The integrand need not be
Stieltjes integrable. -/
@[simp]
theorem stieltjesIntegralProcess_add_cbm :
    (B + C).stieltjesIntegralProcess V A =
      B.stieltjesIntegralProcess V A + C.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_add_cbm

/-- The Stieltjes integral process for `-B` is the opposite of that for `B`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_cbm :
    (-B).stieltjesIntegralProcess V A = -B.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_neg_cbm

/-- The Stieltjes integral process for a difference of bilinear maps is the difference of the
integral processes. -/
@[simp]
theorem stieltjesIntegralProcess_sub_cbm :
    (B - C).stieltjesIntegralProcess V A =
      B.stieltjesIntegralProcess V A - C.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_sub_cbm

/-- The Stieltjes integral process commutes with scalar multiplication of the bilinear map. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_cbm (c : ℝ) :
    (c • B).stieltjesIntegralProcess V A = c • B.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_const_smul_cbm c

/-! ### Linearity in the integrator -/

/-- The Stieltjes integral process is additive in the integrator, for integrators with paths of
locally bounded variation against which `V` is Stieltjes integrable. -/
theorem stieltjesIntegralProcess_add_right (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') :
    B.stieltjesIntegralProcess V (A + A') =
      B.stieltjesIntegralProcess V A + B.stieltjesIntegralProcess V A' := by
  ext t ω
  exact (hA ω).stieltjesIntegral_add_right (hA' ω) (hVA ω t) (hVA' ω t)

/-- The Stieltjes integral process against `-A` is the opposite of that against `A`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_right :
    B.stieltjesIntegralProcess V (-A) = -B.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_neg_right

/-- The Stieltjes integral process against a difference is the difference of the integral processes,
for integrators with paths of locally bounded variation against which `V` is Stieltjes
integrable. -/
theorem stieltjesIntegralProcess_sub_right (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') :
    B.stieltjesIntegralProcess V (A - A') =
      B.stieltjesIntegralProcess V A - B.stieltjesIntegralProcess V A' := by
  ext t ω
  exact (hA ω).stieltjesIntegral_sub_right (hA' ω) (hVA ω t) (hVA' ω t)

/-- The Stieltjes integral process commutes with scalar multiplication of the integrator. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_right (c : ℝ) :
    B.stieltjesIntegralProcess V (c • A) = c • B.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_const_smul_right c

/-- The Stieltjes integral process against a process constant in time vanishes. -/
@[simp]
theorem stieltjesIntegralProcess_const_right (c : Ω → F) :
    B.stieltjesIntegralProcess V (fun _ ↦ c) = 0 := by
  ext t ω
  exact stieltjesIntegral_const_right (c ω)

/-- The Stieltjes integral process against the zero process vanishes. -/
@[simp]
theorem stieltjesIntegralProcess_zero_right :
    B.stieltjesIntegralProcess V (0 : ι → Ω → F) = 0 :=
  stieltjesIntegralProcess_const_right 0

/-- Adding a process constant in time to the integrator does not change the Stieltjes integral
process. -/
@[simp]
theorem stieltjesIntegralProcess_add_const_right (c : Ω → F) :
    B.stieltjesIntegralProcess V (fun t ω ↦ A t ω + c ω) = B.stieltjesIntegralProcess V A := by
  ext t ω
  exact stieltjesIntegral_add_const_right (c ω)

end ContinuousLinearMap

namespace TauCeti

/-! ### Paths -/

/-- The Stieltjes integral process of a process which is Stieltjes integrable against a process of
finite variation has finite variation. -/
theorem StieltjesIntegrable.hasFiniteVariation_stieltjesIntegralProcess
    (hVA : StieltjesIntegrable V A) (hA : HasFiniteVariation A) (B : E →L[ℝ] F →L[ℝ] G) :
    HasFiniteVariation (B.stieltjesIntegralProcess V A) where
  isRightContinuous ω := (hA.locallyBoundedVariationOn ω).isRightContinuous_stieltjesIntegral
    (hA.isRightContinuous ω) (hVA ω)
  locallyBoundedVariationOn ω :=
    (hA.locallyBoundedVariationOn ω).locallyBoundedVariationOn_stieltjesIntegral
      (hA.isRightContinuous ω) (hVA ω)

/-- The Stieltjes integral process of a process which is Stieltjes integrable against a process of
finite variation has càdlàg paths. The values need not be in a complete space. -/
theorem StieltjesIntegrable.isCadlag_stieltjesIntegralProcess (hVA : StieltjesIntegrable V A)
    (hA : HasFiniteVariation A) (B : E →L[ℝ] F →L[ℝ] G) (ω : Ω) :
    IsCadlag (B.stieltjesIntegralProcess V A · ω) :=
  (hA.locallyBoundedVariationOn ω).isCadlag_stieltjesIntegral (hA.isRightContinuous ω) (hVA ω)

/-- **Dominated convergence** for the Stieltjes integral process, on a path. Let `μ` be the
variation of the Stieltjes measure of the path of `A` up to `T`. If eventually the paths of the
`W n` are `μ`-almost everywhere strongly measurable and dominated by a common `μ`-integrable
function, and if `W n → V` `μ`-almost everywhere, then the integrals of the `W n` converge to that
of `V` uniformly on `[⊥, T]`. -/
theorem HasFiniteVariation.tendstoUniformlyOn_stieltjesIntegralProcess (hA : HasFiniteVariation A)
    {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated] {W : κ → ι → Ω → E} {ω : Ω} {T : ι}
    (bound : ι → ℝ)
    (hW : ∀ᶠ n in l,
      AEStronglyMeasurable (W n · ω) (stieltjesMeasureIic (A · ω) T).variation)
    (h_le : ∀ᶠ n in l, ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) T).variation, ‖W n s ω‖ ≤ bound s)
    (h_bound : Integrable bound (stieltjesMeasureIic (A · ω) T).variation)
    (h_lim : ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) T).variation,
      Tendsto (W · s ω) l (𝓝 (V s ω))) :
    TendstoUniformlyOn (fun n t ↦ B.stieltjesIntegralProcess (W n) A t ω)
      (B.stieltjesIntegralProcess V A · ω) l (Iic T) :=
  (hA.locallyBoundedVariationOn ω).tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence
    (hA.isRightContinuous ω) bound hW h_le h_bound h_lim

/-! ### Stopping -/

end TauCeti

namespace ContinuousLinearMap

/-- Stopping the Stieltjes integral process at a random time amounts to stopping the integrator. The
time need not be a stopping time. -/
theorem stoppedProcess_stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) (τ : Ω → WithTop ι) :
    stoppedProcess (B.stieltjesIntegralProcess V A) τ =
      B.stieltjesIntegralProcess V (stoppedProcess A τ) := by
  ext t ω
  cases h : τ ω with
  | top => simp [stoppedProcess_apply, stieltjesIntegralProcess_apply, h]
  | coe a =>
    have h_path : (stoppedProcess A τ · ω) = fun s ↦ A (min s a) ω :=
      funext fun s ↦ by rw [stoppedProcess_of_eq h, WithTop.untopD_coe, min_comm a]
    rw [stieltjesIntegralProcess_apply, h_path, stieltjesIntegral_comp_min B (V · ω) (A · ω),
      stoppedProcess_of_eq h, WithTop.untopD_coe, min_comm a, stieltjesIntegralProcess_apply]

/-- Stopping the Stieltjes integral process at a random time `τ` and replacing it by `0` where
`τ = ⊥` amounts to doing so with the integrator. -/
theorem stopIndicator_stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) (τ : Ω → WithTop ι) :
    stopIndicator τ (B.stieltjesIntegralProcess V A) =
      B.stieltjesIntegralProcess V (stopIndicator τ A) := by
  ext t ω
  by_cases hτ : ⊥ < τ ω
  · have h (s : ι) : stopIndicator τ A s ω = stoppedProcess A τ s ω := by
      rw [stopIndicator_apply, ite_eq_left hτ, stoppedProcess_apply]
    rw [stopIndicator_apply, ite_eq_left hτ,
      ← stoppedProcess_apply (B.stieltjesIntegralProcess V A),
      stoppedProcess_stieltjesIntegralProcess, stieltjesIntegralProcess_apply,
      stieltjesIntegralProcess_apply]
    simp only [h]
  · have h (s : ι) : stopIndicator τ A s ω = 0 :=
      stopIndicator_apply_of_eq_bot (not_bot_lt_iff.1 hτ)
    simp [stieltjesIntegralProcess_apply, h, stopIndicator_apply_of_eq_bot (not_bot_lt_iff.1 hτ)]

end ContinuousLinearMap

namespace TauCeti

/-- Stopping the Stieltjes integral process at a random time `τ` amounts to replacing the integrand
by `0` after `τ`. -/
theorem HasFiniteVariation.stieltjesIntegralProcess_ite_le (hA : HasFiniteVariation A)
    (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (τ : Ω → WithTop ι) :
    B.stieltjesIntegralProcess (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) A =
      stoppedProcess (B.stieltjesIntegralProcess V A) τ := by
  ext t ω
  cases h : τ ω with
  | top => simp [stoppedProcess_apply, ContinuousLinearMap.stieltjesIntegralProcess_apply, h]
  | coe a =>
    have h_path : (fun s : ι ↦ if (s : WithTop ι) ≤ τ ω then V s ω else 0) =
        (Iic a).indicator (V · ω) := by
      ext s
      simp [indicator_apply, h]
    rw [ContinuousLinearMap.stieltjesIntegralProcess_apply, h_path,
      (hA.locallyBoundedVariationOn ω).stieltjesIntegral_indicator_Iic (hA.isRightContinuous ω),
      stoppedProcess_of_eq h, WithTop.untopD_coe, min_comm a,
      ContinuousLinearMap.stieltjesIntegralProcess_apply]

end TauCeti

end Integral

/-! ### Progressive integrands -/

namespace MeasureTheory

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- A strongly progressive process whose paths are bounded on each interval `[⊥, t]` is Stieltjes
integrable against every process. -/
theorem IsStronglyProgressive.stieltjesIntegrable_of_bddAbove (hV : IsStronglyProgressive 𝓕 V)
    (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) : StieltjesIntegrable V A :=
  TauCeti.stieltjesIntegrable_of_bddAbove
    (fun _ ↦ hV.stronglyMeasurable_uncurry.comp_measurable measurable_prodMk_right) h

variable [OrderBot ι] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Let `A` be a strongly adapted process of finite variation. The Stieltjes integral process of a
strongly progressive process which is Stieltjes integrable against `A` is strongly adapted. The
space of values of the integrand need not be separable. -/
theorem StronglyAdapted.stieltjesIntegralProcess (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hV : IsStronglyProgressive 𝓕 V)
    (hVA : StieltjesIntegrable V A) (B : E →L[ℝ] F →L[ℝ] G) :
    StronglyAdapted 𝓕 (B.stieltjesIntegralProcess V A) := by
  have hv (ω : Ω) := (hA_fv.locallyBoundedVariationOn ω).boundedVariationOn_comp_min
  have h_eq (ω : Ω) (t : ι) := (hA_fv.locallyBoundedVariationOn ω).stieltjesMeasureIic_eq t
  have h := hV.stronglyAdapted_setIntegral_stieltjesMeasure hA hv hA_fv.isRightContinuous ⊥
    (fun ω t ↦ h_eq ω t ▸ (hVA ω t).restrict) B
  simpa only [← h_eq, ← stieltjesIntegral_def,
    ← ContinuousLinearMap.stieltjesIntegralProcess_apply] using h

end MeasureTheory
