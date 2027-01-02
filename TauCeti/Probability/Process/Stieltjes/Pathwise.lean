/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Integral
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.LeftLimProcess
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.MeasureTheory.VectorMeasure.DistributionFunction
import TauCeti.Probability.Process.Stieltjes.VectorMeasure
import TauCeti.Topology.Order.LeftRightLim

/-!
# The Stieltjes integral process

Let `A : ι → Ω → F` be a process with values in a Banach space, `V : ι → Ω → E` a second process and
`B : E →L[ℝ] F →L[ℝ] G` a continuous bilinear map. The Stieltjes integral process is defined path
by path: `t ↦ ∫_{(⊥, t]} B (V s ω) (dA s ω)`, the integral `TauCeti.stieltjesIntegral` of the path
of `V` against the path of `A`. It is used when the paths of `A` are right-continuous and of locally
bounded variation (`TauCeti.HasFiniteVariation`), and the paths of `V` are integrable on every
`(⊥, t]` against the variation of `dA` (`TauCeti.StieltjesIntegrable`).

The index is a linear order with a bottom element which need not be densely ordered, so that `ℕ` and
`ℝ≥0` are treated together. No separability of `E` is assumed.

Facts about a single path are obtained by rewriting with `TauCeti.stieltjesIntegralProcess_path`
and applying the results on `TauCeti.stieltjesIntegral`: for instance the dominated convergence
theorem, uniformly up to a time, is
`LocallyBoundedVariationOn.tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence`, the
bound on the variation over an interval is
`LocallyBoundedVariationOn.eVariationOn_stieltjesIntegral_Icc_le`, and the bound on the norm by the
total variation of the integrator is `TauCeti.eNorm_stieltjesIntegral_le_mul_eVariationOn`.

## Main definitions

* `TauCeti.StieltjesIntegrable V A`: for all `ω` and `t`, the path of `V` is integrable against the
  Stieltjes vector measure of the path of `A` up to `t`.
* `TauCeti.stieltjesIntegralProcess B V A`: the pathwise Stieltjes integral process.

## Main statements

* `TauCeti.hasFiniteVariation_stieltjesIntegralProcess`: the integral process has finite variation.
* `TauCeti.stieltjesIntegralProcess_sub_leftLimProcess`: its jump at `t` is `B (V t) (ΔA t)`.
* `TauCeti.stronglyAdapted_stieltjesIntegralProcess`: if `A` is adapted and `V` is progressive, the
  integral process is adapted.
* `TauCeti.HasFiniteVariation.isStronglyPredictable_stieltjesIntegralProcess`: if `A` and `V` are
  predictable, so is the integral process.
* `MeasureTheory.IsStronglyProgressive.stieltjesIntegrable`: a progressive process whose paths are
  bounded up to every time is integrable against every process.
* `TauCeti.StieltjesIntegrable.of_norm_le`: domination by an integrable process.
* `TauCeti.stoppedProcess_stieltjesIntegralProcess` and
  `TauCeti.stopIndicator_stieltjesIntegralProcess`: stopping the integral amounts to stopping the
  integrator; `TauCeti.stieltjesIntegralProcess_indicator_le`: it also amounts to restricting the
  integrand to the times `t ≤ τ`.
* `TauCeti.HasIntegrableVariation.hasIntegrableVariation_stieltjesIntegralProcess` and
  `TauCeti.HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_stieltjesIntegralProcess`:
  integrals of bounded processes keep (locally) integrable variation.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §15.1 and §23.2.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/Integral.lean` by Rémy Degenne, declarations `StieltjesIntegrable`,
`stieltjesIntegralProcess` and the results about them, except associativity and the dominated
convergence theorem. Here the jumps are described with the left-limit process, and predictability of
the integral is added. Linearity in the integrator, the stopping identities and the integrability
criteria need fewer hypotheses, and the bounded integrands of the integrable variation results may
have any bound.
-/

public section

open Filter MeasureTheory MeasureTheory.VectorMeasure ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι Ω E E' F G : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F] [CompleteSpace F]
  {V W : ι → Ω → E} {A A' : ι → Ω → F}

/-! ### Integrability of a process against another one -/

/-- The process `V` is integrable against `dA` up to every time: for all `ω` and `t`, the path of
`V` is integrable against the Stieltjes vector measure of the path of `A` up to `t`.

If the path of `A` does not have bounded variation up to `t`, this measure is zero and the condition
is void, so the condition is meant for processes `A` with paths of locally bounded variation. -/
def StieltjesIntegrable (V : ι → Ω → E) (A : ι → Ω → F) : Prop :=
  ∀ ω t, (stieltjesMeasureIic (A · ω) t).Integrable (V · ω)

/-- The definition of `StieltjesIntegrable`. -/
theorem stieltjesIntegrable_iff :
    StieltjesIntegrable V A ↔ ∀ ω t, (stieltjesMeasureIic (A · ω) t).Integrable (V · ω) :=
  Iff.rfl

/-- The zero process is integrable against every process. -/
theorem stieltjesIntegrable_zero (A : ι → Ω → F) : StieltjesIntegrable (0 : ι → Ω → E) A :=
  fun _ _ ↦ integrable_zero _ _ _

/-- A sum of processes integrable against `dA` is integrable against `dA`. -/
theorem StieltjesIntegrable.add (hV : StieltjesIntegrable V A) (hW : StieltjesIntegrable W A) :
    StieltjesIntegrable (V + W) A :=
  fun ω t ↦ (hV ω t).add (hW ω t)

/-- The opposite of a process integrable against `dA` is integrable against `dA`. -/
theorem StieltjesIntegrable.neg (hV : StieltjesIntegrable V A) : StieltjesIntegrable (-V) A :=
  fun ω t ↦ (hV ω t).neg

/-- A difference of processes integrable against `dA` is integrable against `dA`. -/
theorem StieltjesIntegrable.sub (hV : StieltjesIntegrable V A) (hW : StieltjesIntegrable W A) :
    StieltjesIntegrable (V - W) A :=
  fun ω t ↦ (hV ω t).sub (hW ω t)

/-- A scalar multiple of a process integrable against `dA` is integrable against `dA`. -/
theorem StieltjesIntegrable.const_smul {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (hV : StieltjesIntegrable V A) (c : 𝕜) : StieltjesIntegrable (c • V) A :=
  fun ω t ↦ (hV ω t).smul c

/-- Every process is integrable against a process which is constant in time. -/
theorem stieltjesIntegrable_const (V : ι → Ω → E) (c : Ω → F) :
    StieltjesIntegrable V (fun _ ↦ c) := fun ω t ↦ by
  simp [VectorMeasure.Integrable]

/-- Integrability against `dA` does not change when a process constant in time is added to `A`. -/
theorem stieltjesIntegrable_add_const_iff (c : Ω → F) :
    StieltjesIntegrable V (fun t ω ↦ A t ω + c ω) ↔ StieltjesIntegrable V A := by
  simp only [StieltjesIntegrable, stieltjesMeasureIic_add_const]

/-- A process with measurable paths which are bounded up to every time is integrable against every
process. -/
theorem stieltjesIntegrable_of_forall_norm_le
    (hV : ∀ ω t, AEStronglyMeasurable (V · ω) (stieltjesMeasureIic (A · ω) t).variation)
    (hV_bdd : ∀ ω t, ∃ C, ∀ s ≤ t, ‖V s ω‖ ≤ C) : StieltjesIntegrable V A := fun ω t ↦ by
  obtain ⟨C, hC⟩ := hV_bdd ω t
  refine ⟨hV ω t, .of_bounded (C := C) ?_⟩
  -- the measure is carried by `Iic t`
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (variation_stieltjesMeasureIic_Ioi (A · ω) t)] with s hs
  exact hC s (not_lt.1 hs)

section Progressive

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}

/-- The paths of a progressively measurable process are almost everywhere strongly measurable for
the variation of the Stieltjes vector measure of any function up to `t`. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic
    {β : Type*} [TopologicalSpace β] {U : ι → Ω → β} (hU : IsStronglyProgressive ℱ U)
    (f : ι → F) (ω : Ω) (t : ι) :
    AEStronglyMeasurable (U · ω) (stieltjesMeasureIic f t).variation := by
  -- the measure is carried by `Iic t`, where `U` agrees with the process stopped at `t`
  have h : StronglyMeasurable fun s ↦ U (min s t) ω := by
    let : MeasurableSpace Ω := ℱ t
    exact (hU t).comp_measurable (((measurable_id.min measurable_const).subtype_mk
      (h := fun s ↦ min_le_right s t)).prodMk (measurable_const (a := ω)))
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (variation_stieltjesMeasureIic_Ioi f t)]
    with s hs
  rw [min_eq_left (not_lt.1 hs)]

/-- A progressively measurable process whose paths are bounded up to every time is integrable
against every process. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.stieltjesIntegrable
    (hV : IsStronglyProgressive ℱ V) (hV_bdd : ∀ ω t, ∃ C, ∀ s ≤ t, ‖V s ω‖ ≤ C) :
    StieltjesIntegrable V A :=
  stieltjesIntegrable_of_forall_norm_le
    (fun ω t ↦ hV.aestronglyMeasurable_stieltjesMeasureIic _ ω t) hV_bdd

end Progressive

/-- A process `U` with measurable paths and `‖U‖ ≤ c * ‖V‖`, for a process `V` integrable against
`dA`, is integrable against `dA`. For a progressively measurable `U`, the measurability of the paths
is `MeasureTheory.IsStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic`. -/
theorem StieltjesIntegrable.of_norm_le (hV : StieltjesIntegrable V A) {U : ι → Ω → E'}
    (hU : ∀ ω t, AEStronglyMeasurable (U · ω) (stieltjesMeasureIic (A · ω) t).variation)
    {c : ℝ} (hUV : ∀ t ω, ‖U t ω‖ ≤ c * ‖V t ω‖) : StieltjesIntegrable U A := fun ω t ↦
  ((hV ω t).norm.const_mul c).mono' (hU ω t) (ae_of_all _ fun s ↦ hUV s ω)

variable [OrderBot ι]

/-- A process integrable against `dA` is integrable against `d(1_{τ > ⊥} A^τ)`. -/
theorem StieltjesIntegrable.stopIndicator (hV : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable V (stopIndicator τ A) := fun ω t ↦ by
  rcases stopIndicator_path_cases τ A ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨a, -, h⟩ <;> rw [h]
  · simp [VectorMeasure.Integrable]
  · exact hV ω t
  · rw [stieltjesMeasureIic_comp_min (A · ω)]
    exact hV ω (min t a)

/-! ### Jumps of the integrator -/

section Jumps

variable {t : ι} {ω : Ω}

omit [CompactIccSpace ι] [OrderBot ι] in
/-- If a path of a process is `s ↦ ν (Iic s) + c` before `t`, for a vector measure `ν`, then its
left-limit process at `t` is `ν (Iio t) + c`. -/
private theorem leftLimProcess_eq_apply_Iio_add {M : Type*} [NormedAddCommGroup M]
    {ν : VectorMeasure ι M} {X : ι → Ω → M} {c : M} (ht : ¬ IsMin t)
    (h : ∀ s < t, X s ω = ν (Iic s) + c) : leftLimProcess X t ω = ν (Iio t) + c := by
  refine leftLimProcess_eq_of_tendsto ht (Tendsto.congr (fun s ↦ (h s s.property).symm)
    (Tendsto.add_const c ?_))
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    rw [show ν (Iio t) = ν (Iic s) by rw [hs.Iio_eq]]
    exact hs.tendsto_coe_Iio_atTop fun x ↦ ν (Iic x)
  · exact (tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).2 (tendsto_apply_Iic_nhdsLT ν t)

/-- The mass which the Stieltjes vector measure of a path up to `t` gives to `{t}` is the jump of
the process at `t`. -/
theorem stieltjesMeasureIic_singleton_eq_sub_leftLimProcess
    (hA : LocallyBoundedVariationOn (A · ω) univ) (t : ι) :
    stieltjesMeasureIic (A · ω) t {t} = A t ω - leftLimProcess A t ω := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  have hg := hA.boundedVariationOn_comp_min t
  -- the stopped path is constant from `t` on
  have h_right : (fun s ↦ A (min s t) ω).rightLim t = A t ω := by
    have h : ContinuousWithinAt (fun s ↦ A (min s t) ω) (Ici t) t :=
      continuousWithinAt_const.congr (fun y hy ↦ by rw [min_eq_right (mem_Ici.1 hy)])
        (by rw [min_self])
    rw [h.rightLim_eq, min_self]
  rw [hA.stieltjesMeasureIic_eq]
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    have h_s : (fun u ↦ A (min u t) ω).rightLim s = A s ω := by
      rw [rightLim_eq_of_eq_bot _ hs.nhdsGT, min_eq_left hs.le]
    rw [hg.stieltjesMeasure_singleton_of_covBy hs, h_right, h_s, leftLimProcess_of_covBy hs]
  · rw [hg.stieltjesMeasure_singleton_of_forall_not_covBy (by simpa [isBot_iff_eq_bot])
      (not_exists.1 hcov), h_right, leftLimProcess_of_not_covBy (not_exists.1 hcov),
      TauCeti.leftLim_congr (g := (A · ω)) fun s hs ↦ by rw [min_eq_left hs]]

end Jumps

/-! ### The integral process -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B C : E →L[ℝ] F →L[ℝ] G} {t : ι} {ω : Ω}

/-- The pathwise Stieltjes integral process `t ↦ ∫_{(⊥, t]} B (V s ω) (dA s ω)` of the process `V`
against the process `A`. -/
noncomputable def stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) : ι → Ω → G :=
  fun t ω ↦ stieltjesIntegral B (V · ω) (A · ω) t

/-- The value of the Stieltjes integral process at `(t, ω)` is the Stieltjes integral of the path
of `V` against the path of `A`. -/
theorem stieltjesIntegralProcess_apply (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (A : ι → Ω → F)
    (t : ι) (ω : Ω) :
    stieltjesIntegralProcess B V A t ω = stieltjesIntegral B (V · ω) (A · ω) t :=
  (rfl)

/-- The path of the Stieltjes integral process at `ω` is the Stieltjes integral, as a function of
its upper bound, of the path of `V` against the path of `A`. -/
theorem stieltjesIntegralProcess_path (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (A : ι → Ω → F)
    (ω : Ω) :
    (stieltjesIntegralProcess B V A · ω) = stieltjesIntegral B (V · ω) (A · ω) :=
  (rfl)

/-- The Stieltjes integral process vanishes at `⊥`. -/
@[simp]
theorem stieltjesIntegralProcess_bot : stieltjesIntegralProcess B V A ⊥ = 0 := by
  ext ω
  simp [stieltjesIntegralProcess_apply]

/-! ### Linearity -/

/-- The integral of the zero process is zero. -/
@[simp]
theorem stieltjesIntegralProcess_zero_left : stieltjesIntegralProcess B 0 A = 0 := by
  ext t ω
  exact stieltjesIntegral_zero_left

/-- The Stieltjes integral process is additive in the integrand. -/
theorem stieltjesIntegralProcess_add_left (hV : StieltjesIntegrable V A)
    (hW : StieltjesIntegrable W A) :
    stieltjesIntegralProcess B (V + W) A =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess B W A := by
  ext t ω
  exact stieltjesIntegral_add (hV ω t) (hW ω t)

/-- The integral of `-V` is the opposite of that of `V`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_left :
    stieltjesIntegralProcess B (-V) A = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg

/-- The integral of a difference of integrands is the difference of the integrals. -/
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

/-- The integral against a process which is constant in time is zero. -/
@[simp]
theorem stieltjesIntegralProcess_const_right (c : Ω → F) :
    stieltjesIntegralProcess B V (fun _ ↦ c) = 0 := by
  ext t ω
  exact stieltjesIntegral_const_right (c ω)

/-- The integral against the zero process is zero. -/
@[simp]
theorem stieltjesIntegralProcess_zero_right : stieltjesIntegralProcess B V (0 : ι → Ω → F) = 0 :=
  stieltjesIntegralProcess_const_right 0

/-- Adding a process which is constant in time to the integrator does not change the integral. -/
@[simp]
theorem stieltjesIntegralProcess_add_const_right (c : Ω → F) :
    stieltjesIntegralProcess B V (fun t ω ↦ A t ω + c ω) = stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_add_const_right (c ω)

/-- The Stieltjes integral process is additive in the integrator. -/
theorem stieltjesIntegralProcess_add_right (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') :
    stieltjesIntegralProcess B V (A + A') =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess B V A' := by
  ext t ω
  exact (hA ω).stieltjesIntegral_add_right (hA' ω) (hVA ω t) (hVA' ω t)

/-- The integral against `-A` is the opposite of the integral against `A`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_right :
    stieltjesIntegralProcess B V (-A) = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg_right

/-- The integral against a difference of integrators is the difference of the integrals. -/
theorem stieltjesIntegralProcess_sub_right (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') :
    stieltjesIntegralProcess B V (A - A') =
      stieltjesIntegralProcess B V A - stieltjesIntegralProcess B V A' := by
  ext t ω
  exact (hA ω).stieltjesIntegral_sub_right (hA' ω) (hVA ω t) (hVA' ω t)

/-- The Stieltjes integral process commutes with scalar multiplication of the integrator. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_right (c : ℝ) :
    stieltjesIntegralProcess B V (c • A) = c • stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_const_smul_right c

/-- The integral for the zero bilinear map is zero. -/
@[simp]
theorem stieltjesIntegralProcess_zero_cbm :
    stieltjesIntegralProcess (0 : E →L[ℝ] F →L[ℝ] G) V A = 0 := by
  ext t ω
  exact stieltjesIntegral_zero_cbm

/-- The Stieltjes integral process is additive in the bilinear map. -/
theorem stieltjesIntegralProcess_add_cbm :
    stieltjesIntegralProcess (B + C) V A =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess C V A := by
  ext t ω
  simp only [Pi.add_apply, stieltjesIntegralProcess_apply, stieltjesIntegral_def]
  by_cases h : ((stieltjesMeasureIic (A · ω) t).restrict (Ioc ⊥ t)).Integrable (V · ω)
  · exact VectorMeasure.integral_add_cbm h
  · simp [VectorMeasure.integral_undef h]

/-- The integral for `-B` is the opposite of that for `B`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_cbm :
    stieltjesIntegralProcess (-B) V A = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg_cbm


/-- The integral for a difference of bilinear maps is the difference of the integrals. -/
theorem stieltjesIntegralProcess_sub_cbm :
    stieltjesIntegralProcess (B - C) V A =
      stieltjesIntegralProcess B V A - stieltjesIntegralProcess C V A := by
  rw [sub_eq_add_neg, stieltjesIntegralProcess_add_cbm, stieltjesIntegralProcess_neg_cbm,
    sub_eq_add_neg]

/-- The Stieltjes integral process commutes with scalar multiplication of the bilinear map. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_cbm (c : ℝ) :
    stieltjesIntegralProcess (c • B) V A = c • stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_const_smul_cbm c

/-! ### Paths and jumps -/

/-- The Stieltjes integral process against a process of finite variation has finite variation. -/
theorem hasFiniteVariation_stieltjesIntegralProcess (hA : HasFiniteVariation A)
    (hVA : StieltjesIntegrable V A) : HasFiniteVariation (stieltjesIntegralProcess B V A) where
  isRightContinuous ω := by
    rw [stieltjesIntegralProcess_path]
    exact (hA.locallyBoundedVariationOn ω).isRightContinuous_stieltjesIntegral
      (hA.isRightContinuous ω) (hVA ω)
  locallyBoundedVariationOn ω := by
    rw [stieltjesIntegralProcess_path]
    exact (hA.locallyBoundedVariationOn ω).locallyBoundedVariationOn_stieltjesIntegral
      (hA.isRightContinuous ω) (hVA ω)

/-- **Jumps of the Stieltjes integral process**: the jump of `∫ B (V, dA)` at `t` is
`B (V t) (ΔA t)`, where the jump `ΔX t` of a process `X` is `X t - X₋ t`. -/
theorem stieltjesIntegralProcess_sub_leftLimProcess [CompleteSpace G]
    (hA : LocallyBoundedVariationOn (A · ω) univ) (hA_rc : IsRightContinuous (A · ω))
    (hV : (stieltjesMeasureIic (A · ω) t).Integrable (V · ω)) :
    stieltjesIntegralProcess B V A t ω - leftLimProcess (stieltjesIntegralProcess B V A) t ω =
      B (V t ω) (A t ω - leftLimProcess A t ω) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  set ρ := (stieltjesMeasureIic (A · ω) t).withDensity (V · ω) B with hρ
  have hIic (s : ι) (hs : s ≤ t) : stieltjesIntegralProcess B V A s ω = ρ (Iic s) :=
    hA.stieltjesIntegral_eq_withDensity_Iic hA_rc hV hs
  have hleft : leftLimProcess (stieltjesIntegralProcess B V A) t ω = ρ (Iio t) := by
    rw [leftLimProcess_eq_apply_Iio_add (ν := ρ) (c := 0) (by simpa using ht)
      fun s hs ↦ by rw [hIic s hs.le, add_zero], add_zero]
  rw [hIic t le_rfl, hleft, ← Iio_union_right, VectorMeasure.of_union (by simp) measurableSet_Iio
    (measurableSet_singleton t), add_sub_cancel_left, hρ, VectorMeasure.withDensity_apply hV,
    VectorMeasure.integral_singleton,
    stieltjesMeasureIic_singleton_eq_sub_leftLimProcess hA]

/-! ### Measurability -/

section Measurability

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}

/-- The Stieltjes integral of a progressively measurable process against an adapted process of
finite variation is adapted. -/
theorem stronglyAdapted_stieltjesIntegralProcess (hA : StronglyAdapted ℱ A)
    (hA_fv : HasFiniteVariation A) (hV : IsStronglyProgressive ℱ V)
    (hVA : StieltjesIntegrable V A) :
    StronglyAdapted ℱ (stieltjesIntegralProcess B V A) := by
  have hv (ω : Ω) (t : ι) :=
    (hA_fv.locallyBoundedVariationOn ω).boundedVariationOn_comp_min t
  have hμ (ω : Ω) (t : ι) :
      stieltjesMeasureIic (A · ω) t = (hv ω t).stieltjesMeasure :=
    (hA_fv.locallyBoundedVariationOn ω).stieltjesMeasureIic_eq t
  have h := hV.stronglyAdapted_setIntegral_stieltjesMeasure hA hv hA_fv.isRightContinuous ⊥
    (fun ω t ↦ hμ ω t ▸ (hVA ω t).restrict) B
  simp only [← hμ, ← stieltjesIntegral_def] at h
  exact h

/-- The Stieltjes integral of a predictable process against a predictable process of finite
variation is predictable. -/
theorem HasFiniteVariation.isStronglyPredictable_stieltjesIntegralProcess
    (hA_fv : HasFiniteVariation A) (hA : IsStronglyPredictable ℱ A)
    (hV : IsStronglyPredictable ℱ V) (hVA : StieltjesIntegrable V A) :
    IsStronglyPredictable ℱ (stieltjesIntegralProcess B V A) := by
  by_cases hG : CompleteSpace G
  swap
  · have h0 : stieltjesIntegralProcess B V A = fun _ _ ↦ 0 := by
      ext t ω
      rw [stieltjesIntegralProcess_apply, stieltjesIntegral_def,
        VectorMeasure.integral_of_not_completeSpace hG]
    rw [h0]
    exact stronglyMeasurable_const
  -- the integral is its left-limit process plus its jumps
  have h_left : IsStronglyPredictable ℱ
      (leftLimProcess (stieltjesIntegralProcess B V A)) :=
    (stronglyAdapted_stieltjesIntegralProcess hA.stronglyAdapted hA_fv hV.isStronglyProgressive
      hVA).isStronglyPredictable_leftLimProcess_of_isCadlag
      (hasFiniteVariation_stieltjesIntegralProcess hA_fv hVA).isCadlag
  have hA_left : IsStronglyPredictable ℱ (leftLimProcess A) :=
    hA.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hA_fv.isCadlag
  have h : stieltjesIntegralProcess B V A = fun t ω ↦
      leftLimProcess (stieltjesIntegralProcess B V A) t ω +
        B (V t ω) (A t ω - leftLimProcess A t ω) := by
    ext t ω
    rw [← stieltjesIntegralProcess_sub_leftLimProcess (hA_fv.locallyBoundedVariationOn ω)
      (hA_fv.isRightContinuous ω) (hVA ω t), add_sub_cancel]
  rw [h]
  exact StronglyMeasurable.add h_left
    (B.continuous₂.comp_stronglyMeasurable (hV.prodMk (StronglyMeasurable.sub hA hA_left)))

end Measurability

/-! ### Stopping -/

/-- Stopping the Stieltjes integral process at a random time `τ` amounts to stopping the
integrator. -/
theorem stoppedProcess_stieltjesIntegralProcess (τ : Ω → WithTop ι) :
    stoppedProcess (stieltjesIntegralProcess B V A) τ =
      stieltjesIntegralProcess B V (stoppedProcess A τ) := by
  ext t ω
  cases hτ : τ ω with
  | top =>
    have h (X : ι → Ω → F) (s : ι) : stoppedProcess X τ s ω = X s ω :=
      stoppedProcess_eq_of_le (hτ ▸ le_top)
    rw [stoppedProcess_eq_of_le (hτ ▸ le_top), stieltjesIntegralProcess_apply,
      stieltjesIntegralProcess_apply]
    simp only [h]
  | coe a =>
    have h : (fun s ↦ stoppedProcess A τ s ω) = fun s ↦ A (min s a) ω := by
      ext s
      rcases le_total s a with hsa | has
      · rw [stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.2 hsa), min_eq_left hsa]
      · rw [stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.2 has), min_eq_right has, hτ,
          WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [stieltjesIntegralProcess_apply, h, stieltjesIntegral_comp_min B (V · ω) (A · ω) a t]
    rcases le_total t a with hta | hat
    · rw [stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.2 hta), min_eq_left hta,
        stieltjesIntegralProcess_apply]
    · rw [stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.2 hat), min_eq_right hat, hτ,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
        stieltjesIntegralProcess_apply]

/-- Replacing the integral process by `1_{τ > ⊥} (∫ B (V, dA))^τ` amounts to replacing the
integrator by `1_{τ > ⊥} A^τ`. -/
theorem stopIndicator_stieltjesIntegralProcess (τ : Ω → WithTop ι) :
    stopIndicator τ (stieltjesIntegralProcess B V A) =
      stieltjesIntegralProcess B V (stopIndicator τ A) := by
  ext t ω
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · have h0 : (fun s ↦ stopIndicator τ A s ω) = fun _ ↦ 0 :=
      funext fun _ ↦ stopIndicator_apply_of_eq_bot h
    rw [stopIndicator_apply_of_eq_bot h, stieltjesIntegralProcess_apply, h0,
      stieltjesIntegral_const_right]
  have hmem : ω ∈ {ω | ⊥ < τ ω} := h
  have hA : (fun s ↦ stopIndicator τ A s ω) = fun s ↦ stoppedProcess A τ s ω :=
    funext fun s ↦ by rw [stopIndicator_eq_indicator, indicator_of_mem hmem]
  rw [stopIndicator_eq_indicator, indicator_of_mem hmem, stoppedProcess_stieltjesIntegralProcess,
    stieltjesIntegralProcess_apply, stieltjesIntegralProcess_apply, hA]

/-- Restricting the integrand to the times `t ≤ τ` amounts to replacing the integral process by
`1_{τ > ⊥} (∫ B (V, dA))^τ`. -/
theorem stieltjesIntegralProcess_indicator_le (hA : HasFiniteVariation A) (τ : Ω → WithTop ι) :
    stieltjesIntegralProcess B (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) A =
      stopIndicator τ (stieltjesIntegralProcess B V A) := by
  ext t ω
  rw [stieltjesIntegralProcess_apply]
  cases hτ : τ ω with
  | top =>
    rw [stopIndicator_apply_of_le (hτ ▸ bot_lt_top) (hτ ▸ le_top),
      stieltjesIntegralProcess_apply]
    simp
  | coe a =>
    have h : (fun s : ι ↦ if (s : WithTop ι) ≤ a then V s ω else 0) =
        (Iic a).indicator (V · ω) := by
      ext s
      simp [indicator_apply]
    rw [h, (hA.locallyBoundedVariationOn ω).stieltjesIntegral_indicator_Iic
      (hA.isRightContinuous ω)]
    rcases eq_bot_or_bot_lt a with rfl | ha
    · rw [stopIndicator_apply_of_eq_bot (by simpa using hτ), min_bot_right, stieltjesIntegral_bot]
    · have hτa : ⊥ < τ ω := hτ ▸ WithTop.coe_lt_coe.2 ha
      rw [stopIndicator_apply, ite_eq_left hτa, hτ, ← WithTop.coe_min,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
        stieltjesIntegralProcess_apply]

/-! ### Integrable and locally integrable variation -/

section IntegrableVariation

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}

/-- The integral of a bounded process against a process of integrable variation has integrable
variation. -/
theorem HasIntegrableVariation.hasIntegrableVariation_stieltjesIntegralProcess
    (hA : HasIntegrableVariation A P) (hVA : StieltjesIntegrable V A) {c : ℝ}
    (hc : ∀ t ω, ‖V t ω‖ ≤ c) :
    HasIntegrableVariation (stieltjesIntegralProcess B V A) P where
  hasFiniteVariation :=
    hasFiniteVariation_stieltjesIntegralProcess hA.hasFiniteVariation hVA
  lintegral_eVariationOn_lt_top := by
    have h (ω : Ω) : eVariationOn (stieltjesIntegralProcess B V A · ω) univ ≤
        ‖B‖ₑ * ENNReal.ofReal c * eVariationOn (A · ω) univ := by
      rw [stieltjesIntegralProcess_path]
      have hA_fv := hA.hasFiniteVariation
      exact (hA_fv.locallyBoundedVariationOn ω).eVariationOn_stieltjesIntegral_univ_le
        (hA_fv.isRightContinuous ω) (hVA ω) fun s _ ↦ hc s ω
    have htop : ‖B‖ₑ * ENNReal.ofReal c ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    refine (lintegral_mono h).trans_lt ?_
    rw [lintegral_const_mul' _ _ htop]
    exact ENNReal.mul_lt_top htop.lt_top hA.lintegral_eVariationOn_lt_top

/-- The integral of a bounded process against a process of locally integrable variation has locally
integrable variation. -/
theorem HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_stieltjesIntegralProcess
    (hA : HasLocallyIntegrableVariation A ℱ P) (hVA : StieltjesIntegrable V A) {c : ℝ}
    (hc : ∀ t ω, ‖V t ω‖ ≤ c) :
    HasLocallyIntegrableVariation (stieltjesIntegralProcess B V A) ℱ P := by
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hA
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_stieltjesIntegralProcess]
  exact (h n).hasIntegrableVariation_stieltjesIntegralProcess (hVA.stopIndicator (τ n)) hc

end IntegrableVariation

end TauCeti
