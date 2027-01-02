/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Integral
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Stieltjes.VectorMeasure
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.Order.Cadlag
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
`LocallyBoundedVariationOn.eVariationOn_stieltjesIntegral_Icc_le` (for a bounded integrand,
`LocallyBoundedVariationOn.eVariationOn_stieltjesIntegral_Icc_le_mul_eVariationOn`), and the bound
on the norm by the variation of the integrator up to `t` is
`TauCeti.eNorm_stieltjesIntegral_le_mul_eVariationOn`.

## Main definitions

* `TauCeti.StieltjesIntegrable V A`: for all `ω` and `t`, the path of `V` is integrable against the
  Stieltjes vector measure of the path of `A` up to `t`.
* `TauCeti.stieltjesIntegralProcess B V A`: the pathwise Stieltjes integral process.

## Main statements

* `TauCeti.stieltjesIntegralProcess_eq_setIntegral`: for `A` with paths of locally bounded
  variation, the integral process is given by set integrals against the Stieltjes vector measures of
  the stopped paths, the form used in the martingale theorems for Stieltjes integrals.
* `TauCeti.hasFiniteVariation_stieltjesIntegralProcess`: the integral process has finite variation.
* `TauCeti.HasFiniteVariation.stieltjesIntegralProcess_sub_leftLimProcess`: when `G` is complete,
  `A` has finite variation and `V` is integrable against `dA`, the jump of the integral at `t` is
  `B (V t) (ΔA t)`. The single-path version is
  `LocallyBoundedVariationOn.stieltjesIntegralProcess_sub_leftLimProcess`.
* `MeasureTheory.StronglyAdapted.stieltjesIntegralProcess`: if `A` is strongly adapted and of finite
  variation, and `V` is strongly progressive and integrable against `dA`, the integral process is
  strongly adapted.
* `TauCeti.HasFiniteVariation.isStronglyPredictable_stieltjesIntegralProcess`: if `A` is strongly
  predictable and of finite variation, and `V` is strongly predictable and integrable against `dA`,
  the integral process is strongly predictable.
* `MeasureTheory.IsStronglyProgressive.stieltjesIntegrable`: a strongly progressive process whose
  paths are bounded up to every time is integrable against every process.
* `TauCeti.StieltjesIntegrable.of_norm_le`: domination by an integrable process.
* `TauCeti.StieltjesIntegrable.add_right`, `TauCeti.StieltjesIntegrable.neg_right`,
  `TauCeti.StieltjesIntegrable.sub_right` and `TauCeti.StieltjesIntegrable.const_smul_right`:
  integrability is preserved by these operations on the integrator.
* `TauCeti.StieltjesIntegrable.stoppedProcess` and `TauCeti.StieltjesIntegrable.ite_le`:
  integrability is preserved by stopping the integrator and by restricting the integrand to the
  times `t ≤ τ`.
* `TauCeti.stoppedProcess_stieltjesIntegralProcess` and
  `TauCeti.stopIndicator_stieltjesIntegralProcess`: stopping the integral amounts to stopping the
  integrator; `TauCeti.stieltjesIntegralProcess_ite_le_eq_stopIndicator`: for `A` of finite
  variation, replacing the integral by `1_{τ > ⊥} (∫ B (V, dA))^τ` also amounts to restricting the
  integrand to the times `t ≤ τ`.
* `TauCeti.HasIntegrableVariation.hasIntegrableVariation_stieltjesIntegralProcess` and
  `TauCeti.HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_stieltjesIntegralProcess`:
  if `V` is integrable against `dA` and bounded after `⊥` by a constant, uniformly in `ω` almost
  surely, the integral keeps (locally) integrable variation.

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
@[simp]
theorem stieltjesIntegrable_zero_left (A : ι → Ω → F) : StieltjesIntegrable (0 : ι → Ω → E) A :=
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
@[simp]
theorem stieltjesIntegrable_const_right (V : ι → Ω → E) (c : Ω → F) :
    StieltjesIntegrable V (fun _ ↦ c) := fun ω t ↦ by
  simp [VectorMeasure.Integrable]

/-- Every process is integrable against the zero process. -/
@[simp]
theorem stieltjesIntegrable_zero_right (V : ι → Ω → E) :
    StieltjesIntegrable V (0 : ι → Ω → F) :=
  stieltjesIntegrable_const_right V 0

/-- Integrability against `dA` does not change when a process constant in time is added to `A`. -/
@[simp]
theorem stieltjesIntegrable_add_const_right_iff (c : Ω → F) :
    StieltjesIntegrable V (fun t ω ↦ A t ω + c ω) ↔ StieltjesIntegrable V A := by
  simp only [StieltjesIntegrable, stieltjesMeasureIic_add_const]

/-- A process whose paths are almost everywhere strongly measurable for the variation of the
Stieltjes vector measure of `A` up to every time, and are bounded up to every time, is integrable
against `dA`. -/
theorem stieltjesIntegrable_of_forall_norm_le
    (hV : ∀ ω t, AEStronglyMeasurable (V · ω) (stieltjesMeasureIic (A · ω) t).variation)
    (hV_bdd : ∀ ω t, ∃ C, ∀ s ≤ t, ‖V s ω‖ ≤ C) : StieltjesIntegrable V A := fun ω t ↦
  have ⟨_, hC⟩ := hV_bdd ω t
  integrable_stieltjesMeasureIic_of_norm_le (hV ω t) hC

section Progressive

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}

/-- A strongly progressive process whose paths are bounded up to every time is integrable against
every process. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.stieltjesIntegrable
    (hV : IsStronglyProgressive ℱ V) (hV_bdd : ∀ ω t, ∃ C, ∀ s ≤ t, ‖V s ω‖ ≤ C) :
    StieltjesIntegrable V A :=
  stieltjesIntegrable_of_forall_norm_le (fun ω _ ↦
    (hV.stronglyMeasurable_uncurry.of_uncurry_right (y := ω)).aestronglyMeasurable) hV_bdd

end Progressive

/-- A process `U` whose paths are almost everywhere strongly measurable for the variation of the
Stieltjes vector measure of `A` up to every time, and satisfy `‖U‖ ≤ c * ‖V‖` almost everywhere for
it, for a process `V` integrable against `dA`, is integrable against `dA`. For a strongly
progressive `U`, the measurability of the paths follows from
`MeasureTheory.IsStronglyProgressive.stronglyMeasurable_uncurry`. -/
theorem StieltjesIntegrable.of_norm_le (hV : StieltjesIntegrable V A) {U : ι → Ω → E'}
    (hU : ∀ ω t, AEStronglyMeasurable (U · ω) (stieltjesMeasureIic (A · ω) t).variation)
    {c : ℝ}
    (hUV : ∀ ω t, ∀ᵐ s ∂(stieltjesMeasureIic (A · ω) t).variation, ‖U s ω‖ ≤ c * ‖V s ω‖) :
    StieltjesIntegrable U A := fun ω t ↦
  ((hV ω t).norm.const_mul c).mono' (hU ω t) (hUV ω t)

variable [OrderBot ι]

/-- A process integrable against `dA` is integrable against `d(1_{τ > ⊥} A^τ)`. -/
theorem StieltjesIntegrable.stopIndicator (hV : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable V (stopIndicator τ A) := fun ω t ↦ by
  rcases stopIndicator_path_cases τ A ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨a, -, h⟩ <;> rw [h]
  · simp [VectorMeasure.Integrable]
  · exact hV ω t
  · rw [stieltjesMeasureIic_comp_min (A · ω)]
    exact hV ω (min t a)

omit [OrderBot ι] in
/-- A process integrable against `dA` is integrable against `dA^τ`, for the stopped process
`A^τ`. -/
theorem StieltjesIntegrable.stoppedProcess [Nonempty ι] (hV : StieltjesIntegrable V A)
    (τ : Ω → WithTop ι) :
    StieltjesIntegrable V (stoppedProcess A τ) := fun ω t ↦ by
  simp only [stoppedProcess_of_eq (τ := τ) (ω := ω) rfl]
  cases τ ω with
  | top => simpa using hV ω t
  | coe a =>
    simp only [WithTop.untopD_coe, min_comm a]
    rw [stieltjesMeasureIic_comp_min (A · ω)]
    exact hV ω (min t a)

omit [OrderBot ι] in
/-- Restricting a process integrable against `dA` to the times `t ≤ τ` gives a process integrable
against `dA`. -/
theorem StieltjesIntegrable.ite_le (hV : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) A :=
  fun ω t ↦ by
    cases h : τ ω with
    | top => simpa [h] using hV ω t
    | coe a =>
      simp only [h, WithTop.coe_le_coe]
      exact ((hV ω t).indicator (measurableSet_Iic (a := a))).congr
        (ae_of_all _ fun s ↦ by simp [indicator_apply])

/-! ### Integrability against combinations of integrators -/

/-- A process integrable against `dA` and `dA'`, for `A` and `A'` with paths of locally bounded
variation, is integrable against `d(A + A')`. -/
theorem StieltjesIntegrable.add_right (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) : StieltjesIntegrable V (A + A') :=
  fun ω t ↦ by
    have h : (fun s ↦ (A + A') s ω) = (A · ω) + (A' · ω) := rfl
    rw [h, (hA ω).stieltjesMeasureIic_add (hA' ω)]
    exact (hVA ω t).add_vectorMeasure (hVA' ω t)

omit [OrderBot ι] in
/-- A process integrable against `dA` is integrable against `d(-A)`. -/
theorem StieltjesIntegrable.neg_right (hVA : StieltjesIntegrable V A) :
    StieltjesIntegrable V (-A) := fun ω t ↦ by
  have h : (fun s ↦ (-A) s ω) = -(A · ω) := rfl
  rw [h, stieltjesMeasureIic_neg]
  exact (hVA ω t).neg_vectorMeasure

/-- A process integrable against `dA` and `dA'`, for `A` and `A'` with paths of locally bounded
variation, is integrable against `d(A - A')`. -/
theorem StieltjesIntegrable.sub_right (hVA : StieltjesIntegrable V A)
    (hVA' : StieltjesIntegrable V A') (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) : StieltjesIntegrable V (A - A') := by
  rw [sub_eq_add_neg]
  exact hVA.add_right hVA'.neg_right hA fun ω ↦ (hA' ω).neg

omit [OrderBot ι] in
/-- A process integrable against `dA` is integrable against `d(c • A)`, for a scalar `c`. -/
theorem StieltjesIntegrable.const_smul_right {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    (hVA : StieltjesIntegrable V A) (c : 𝕜) : StieltjesIntegrable V (c • A) := fun ω t ↦ by
  have h : (fun s ↦ (c • A) s ω) = c • (A · ω) := rfl
  rw [h, stieltjesMeasureIic_const_smul]
  refine ((hVA ω t).smul_measure_nnreal (c := ‖c‖₊)).mono_measure ?_
  simp [VectorMeasure.variation_smul]

/-! ### Jumps of the integrator -/

/-- For a path of locally bounded variation up to `t`, the mass which its Stieltjes vector measure
up to `t` gives to `{t}` is the jump of the process at `t`. -/
theorem _root_.LocallyBoundedVariationOn.stieltjesMeasureIic_singleton_eq_sub_leftLimProcess
    {t : ι} {ω : Ω} (hA : LocallyBoundedVariationOn (A · ω) (Iic t)) :
    stieltjesMeasureIic (A · ω) t {t} = A t ω - leftLimProcess A t ω := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  have hg := hA.boundedVariationOn_comp_min_of_Iic
  have h_right : (fun s ↦ A (min s t) ω).rightLim t = A t ω :=
    (continuousWithinAt_Ici_comp_min_const (A · ω) le_rfl).rightLim_eq.trans (by rw [min_self])
  rw [stieltjesMeasureIic_of_boundedVariationOn hg]
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    have h_s : (fun u ↦ A (min u t) ω).rightLim s = A s ω := by
      rw [rightLim_eq_of_eq_bot _ hs.nhdsGT, min_eq_left hs.le]
    rw [hg.stieltjesMeasure_singleton_of_covBy hs, h_right, h_s, leftLimProcess_of_covBy hs]
  · rw [hg.stieltjesMeasure_singleton_of_forall_not_covBy (by simpa [isBot_iff_eq_bot])
      (not_exists.1 hcov), h_right, leftLimProcess_of_not_covBy (not_exists.1 hcov),
      TauCeti.leftLim_congr (g := (A · ω)) fun s hs ↦ by rw [min_eq_left hs]]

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

/-- For `A` with paths of locally bounded variation, the Stieltjes integral process is at time `t`
the integral over `(⊥, t]` against the Stieltjes vector measure of the path of `A` stopped at
`t`. -/
theorem stieltjesIntegralProcess_eq_setIntegral
    (hA : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) :
    stieltjesIntegralProcess B V A = fun t ω ↦
      ∫ᵛ s in Ioc ⊥ t, V s ω ∂[B; ((hA ω).boundedVariationOn_comp_min t).stieltjesMeasure] := by
  ext t ω
  rw [stieltjesIntegralProcess_apply, stieltjesIntegral_def, (hA ω).stieltjesMeasureIic_eq]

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

/-- The Stieltjes integral process is additive in integrands which are integrable against `dA`. -/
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

/-- The integral of a difference of integrands which are integrable against `dA` is the difference
of the integrals. -/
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

/-- The Stieltjes integral process is additive in integrators with paths of locally bounded
variation, for an integrand integrable against both. -/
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

/-- For integrators with paths of locally bounded variation and an integrand integrable against
both, the integral against their difference is the difference of the integrals. -/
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
@[simp]
theorem stieltjesIntegralProcess_add_cbm :
    stieltjesIntegralProcess (B + C) V A =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess C V A := by
  ext t ω
  exact stieltjesIntegral_add_cbm

/-- The integral for `-B` is the opposite of that for `B`. -/
@[simp]
theorem stieltjesIntegralProcess_neg_cbm :
    stieltjesIntegralProcess (-B) V A = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg_cbm

/-- The integral for a difference of bilinear maps is the difference of the integrals. -/
@[simp]
theorem stieltjesIntegralProcess_sub_cbm :
    stieltjesIntegralProcess (B - C) V A =
      stieltjesIntegralProcess B V A - stieltjesIntegralProcess C V A := by
  ext t ω
  exact stieltjesIntegral_sub_cbm

/-- The Stieltjes integral process commutes with scalar multiplication of the bilinear map. -/
@[simp]
theorem stieltjesIntegralProcess_const_smul_cbm (c : ℝ) :
    stieltjesIntegralProcess (c • B) V A = c • stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_const_smul_cbm c

/-! ### Paths and jumps -/

/-- The Stieltjes integral process of a process integrable against `dA`, against a process `A` of
finite variation, has finite variation. -/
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

/-- **Jumps of the Stieltjes integral process** along a path: let the path of `A` have locally
bounded variation up to `t` and be right-continuous once stopped at `t`, let the path of `V` be
integrable against `dA` up to `t`, and let `G` be complete. Then the jump of `∫ B (V, dA)` at `t` is
`B (V t) (ΔA t)`, where the jump `ΔX t` of a process `X` is `X t - X₋ t`. -/
theorem _root_.LocallyBoundedVariationOn.stieltjesIntegralProcess_sub_leftLimProcess
    [CompleteSpace G] (hA : LocallyBoundedVariationOn (A · ω) (Iic t))
    (hA_rc : IsRightContinuous fun s ↦ A (min s t) ω)
    (hV : (stieltjesMeasureIic (A · ω) t).Integrable (V · ω)) :
    stieltjesIntegralProcess B V A t ω - leftLimProcess (stieltjesIntegralProcess B V A) t ω =
      B (V t ω) (A t ω - leftLimProcess A t ω) := by
  set f : ι → F := fun s ↦ A (min s t) ω with hf_def
  have hf : LocallyBoundedVariationOn f univ :=
    hA.boundedVariationOn_comp_min_of_Iic.locallyBoundedVariationOn
  -- the path of `A` stopped at `t` has the same measure up to `t`
  have hfμ : stieltjesMeasureIic f t = stieltjesMeasureIic (A · ω) t := by
    rw [hf_def, stieltjesMeasureIic_comp_min (A · ω), min_self]
  have hv (s : ι) : (stieltjesMeasureIic f s).Integrable (V · ω) := by
    have h := hf.integrable_stieltjesMeasureIic_of_le hA_rc (min_le_right s t) (by rwa [hfμ])
    rwa [hf_def, stieltjesMeasureIic_comp_min (A · ω), min_assoc, min_self,
      ← stieltjesMeasureIic_comp_min (A · ω)] at h
  -- up to `t`, the integral process is the integral against the stopped path
  let J : ι → Ω → G := fun s _ ↦ stieltjesIntegral B (V · ω) f s
  have hIJ (s : ι) (hs : s ≤ t) : stieltjesIntegralProcess B V A s ω = J s ω := by
    rw [stieltjesIntegralProcess_apply]
    exact ((stieltjesIntegral_comp_min B (V · ω) (A · ω) t s).trans (by rw [min_eq_left hs])).symm
  have hJ_bv : LocallyBoundedVariationOn (J · ω) (Iic t) := fun a b _ _ ↦
    (hf.locallyBoundedVariationOn_stieltjesIntegral hA_rc hv a b (mem_univ _)
      (mem_univ _)).mono (inter_subset_inter_left _ (subset_univ _))
  rw [hIJ t le_rfl, leftLimProcess_congr (Y := J) (ω' := ω) hIJ,
    ← hJ_bv.stieltjesMeasureIic_singleton_eq_sub_leftLimProcess,
    hf.stieltjesMeasureIic_stieltjesIntegral hA_rc (hv t), hfμ, VectorMeasure.withDensity_apply hV,
    VectorMeasure.integral_singleton, hA.stieltjesMeasureIic_singleton_eq_sub_leftLimProcess]

/-- **Jumps of the Stieltjes integral process**: when `G` is complete, `A` has finite variation and
`V` is integrable against `dA`, the jump of `∫ B (V, dA)` at `t` is `B (V t) (ΔA t)`, where the jump
`ΔX t` of a process `X` is `X t - X₋ t`. -/
theorem HasFiniteVariation.stieltjesIntegralProcess_sub_leftLimProcess [CompleteSpace G]
    (hA : HasFiniteVariation A) (hVA : StieltjesIntegrable V A) (t : ι) (ω : Ω) :
    stieltjesIntegralProcess B V A t ω - leftLimProcess (stieltjesIntegralProcess B V A) t ω =
      B (V t ω) (A t ω - leftLimProcess A t ω) :=
  LocallyBoundedVariationOn.stieltjesIntegralProcess_sub_leftLimProcess
    (fun a b _ _ ↦ (hA.locallyBoundedVariationOn ω a b (mem_univ _) (mem_univ _)).mono
      (inter_subset_inter_left _ (subset_univ _)))
    ((hA.isRightContinuous ω).comp_min_const t) (hVA ω t)

/-! ### Measurability -/

section Measurability

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}

/-- The Stieltjes integral of a strongly progressive process integrable against `dA`, against a
strongly adapted process `A` of finite variation, is strongly adapted. -/
theorem _root_.MeasureTheory.StronglyAdapted.stieltjesIntegralProcess (hA : StronglyAdapted ℱ A)
    (hA_fv : HasFiniteVariation A) (hV : IsStronglyProgressive ℱ V)
    (hVA : StieltjesIntegrable V A) :
    StronglyAdapted ℱ (TauCeti.stieltjesIntegralProcess B V A) := by
  have hv := hA_fv.locallyBoundedVariationOn
  rw [stieltjesIntegralProcess_eq_setIntegral hv]
  exact hV.stronglyAdapted_setIntegral_stieltjesMeasure hA
    (fun ω ↦ (hv ω).boundedVariationOn_comp_min) hA_fv.isRightContinuous ⊥
    (fun ω t ↦ (hv ω).stieltjesMeasureIic_eq t ▸ (hVA ω t).restrict) B

/-- The Stieltjes integral of a strongly predictable process integrable against `dA`, against a
strongly predictable process `A` of finite variation, is strongly predictable. -/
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
    exact isStronglyPredictable_const ℱ 0
  -- the integral is its left-limit process plus its jumps
  have h_left : IsStronglyPredictable ℱ
      (leftLimProcess (stieltjesIntegralProcess B V A)) :=
    (hA.stronglyAdapted.stieltjesIntegralProcess hA_fv hV.isStronglyProgressive
      hVA).isStronglyPredictable_leftLimProcess_of_isCadlag
      (hasFiniteVariation_stieltjesIntegralProcess hA_fv hVA).isCadlag
  have hA_left : IsStronglyPredictable ℱ (leftLimProcess A) :=
    hA.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hA_fv.isCadlag
  have h : stieltjesIntegralProcess B V A = fun t ω ↦
      leftLimProcess (stieltjesIntegralProcess B V A) t ω +
        B (V t ω) (A t ω - leftLimProcess A t ω) := by
    ext t ω
    rw [← hA_fv.stieltjesIntegralProcess_sub_leftLimProcess hVA, add_sub_cancel]
  rw [h]
  exact h_left.add (hV.continuous_comp₂ (hA.sub hA_left) B.continuous₂)

end Measurability

/-! ### Stopping -/

/-- Stopping the Stieltjes integral process at a random time `τ` amounts to stopping the
integrator. -/
theorem stoppedProcess_stieltjesIntegralProcess (τ : Ω → WithTop ι) :
    stoppedProcess (stieltjesIntegralProcess B V A) τ =
      stieltjesIntegralProcess B V (stoppedProcess A τ) := by
  ext t ω
  rw [stoppedProcess_of_eq (τ := τ) rfl, stieltjesIntegralProcess_apply,
    stieltjesIntegralProcess_apply]
  simp only [stoppedProcess_of_eq (τ := τ) (ω := ω) rfl]
  cases τ ω with
  | top => simp
  | coe a =>
    simp only [WithTop.untopD_coe, min_comm a]
    exact (stieltjesIntegral_comp_min B (V · ω) (A · ω) a t).symm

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
  have hA : (fun s ↦ stopIndicator τ A s ω) = fun s ↦ stoppedProcess A τ s ω :=
    funext (stopIndicator_apply_of_bot_lt h A)
  rw [stopIndicator_apply_of_bot_lt h, stoppedProcess_stieltjesIntegralProcess,
    stieltjesIntegralProcess_apply, stieltjesIntegralProcess_apply, hA]

/-- For `A` of finite variation, restricting the integrand to the times `t ≤ τ` amounts to
replacing the integral process by `1_{τ > ⊥} (∫ B (V, dA))^τ`. -/
theorem stieltjesIntegralProcess_ite_le_eq_stopIndicator (hA : HasFiniteVariation A)
    (τ : Ω → WithTop ι) :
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
    · have hτ_pos : ⊥ < τ ω := hτ ▸ WithTop.coe_lt_coe.2 ha
      rw [stopIndicator_apply_of_bot_lt hτ_pos, stoppedProcess_of_eq hτ, WithTop.untopD_coe,
        min_comm, stieltjesIntegralProcess_apply]

/-! ### Integrable and locally integrable variation -/

section IntegrableVariation

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ}

/-- Let `A` have integrable variation and `V` be integrable against `dA`. If there is a constant `c`
such that almost surely `‖V t‖ ≤ c` for all `t > ⊥`, then the integral of `V` against `A` has
integrable variation. -/
theorem HasIntegrableVariation.hasIntegrableVariation_stieltjesIntegralProcess
    (hA : HasIntegrableVariation A P) (hVA : StieltjesIntegrable V A) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → ‖V t ω‖ ≤ c) :
    HasIntegrableVariation (stieltjesIntegralProcess B V A) P where
  hasFiniteVariation :=
    hasFiniteVariation_stieltjesIntegralProcess hA.hasFiniteVariation hVA
  lintegral_eVariationOn_lt_top := by
    have h : ∀ᵐ ω ∂P, eVariationOn (stieltjesIntegralProcess B V A · ω) univ ≤
        ‖B‖ₑ * ENNReal.ofReal c * eVariationOn (A · ω) univ := by
      filter_upwards [hc] with ω hω
      rw [stieltjesIntegralProcess_path]
      exact eVariationOn_stieltjesIntegral_univ_le_mul_eVariationOn
        (hA.hasFiniteVariation.isRightContinuous ω) (hVA ω) hω
    have htop : ‖B‖ₑ * ENNReal.ofReal c ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    refine (lintegral_mono_ae h).trans_lt ?_
    rw [lintegral_const_mul' _ _ htop]
    exact ENNReal.mul_lt_top htop.lt_top hA.lintegral_eVariationOn_lt_top

/-- Let `A` have locally integrable variation and `V` be integrable against `dA`. If there is a
constant `c` such that almost surely `‖V t‖ ≤ c` for all `t > ⊥`, then the integral of `V` against
`A` has locally integrable variation. -/
theorem HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_stieltjesIntegralProcess
    (hA : HasLocallyIntegrableVariation A ℱ P) (hVA : StieltjesIntegrable V A) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → ‖V t ω‖ ≤ c) :
    HasLocallyIntegrableVariation (stieltjesIntegralProcess B V A) ℱ P := by
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hA
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_stieltjesIntegralProcess]
  exact (h n).hasIntegrableVariation_stieltjesIntegralProcess (hVA.stopIndicator (τ n)) hc

end IntegrableVariation

end TauCeti
