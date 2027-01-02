/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Covariation.Basic
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.StochasticIntegral.Extension.RiemannSum
import TauCeti.Probability.Process.Covariation.Path
import TauCeti.Topology.Order.Cadlag

/-!
# Covariation and integration by parts

If one can integrate against two strongly adapted processes `U` and `X`, then they have a
covariation, which is given by the integration by parts formula: for a continuous bilinear map `C`,

`[U, X] t = C (U t) (X t) - C (U ⊥) (X ⊥) - ∫ C (U₋, dX) - ∫ C (dU, X₋)`.

This is proved here for every extension of the elementary integral
(`TauCeti.IsElementaryIntegralExtension`) whose domain contains the predictable processes with
locally bounded paths, with the covariation `ContinuousLinearMap.IsCovariation`, defined by the
convergence of the sums of products of increments. All the properties of the covariation can then be
read on the right-hand side. As an example, `‖X t‖² - 2 ∫ ⟪X₋, dX⟫` is almost surely a nondecreasing
function of `t`, which its expression does not show.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.isCovariation`: the integration by parts formula, for
  processes with paths bounded on every `[⊥, t]` and with left values.
* `TauCeti.IsElementaryIntegralExtension.isCovariation_of_isCadlag`: the same for càdlàg
  processes on a time index with compact intervals.
* `TauCeti.IsElementaryIntegralExtension.isCovariation_self`,
  `TauCeti.IsElementaryIntegralExtension.isCovariation_self_of_isCadlag`: the quadratic variation of
  a process with values in a real inner product space.
* `TauCeti.IsElementaryIntegralExtension.ae_norm_sq_sub_two_mul_le`,
  `TauCeti.IsElementaryIntegralExtension.ae_monotone_norm_sq_sub_two_mul`: the monotonicity of
  `‖X t‖² - 2 ∫ ⟪X₋, dX⟫`, for a fixed pair of times and for almost every path.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§25–26.
* P. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Springer, 2005,
  Chapter II, §6.

## Provenance

The statements are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne,
files by Rémy Degenne: `BrownianMotion/Ito/QuadVariation.lean`, declaration
`IsSemimartingale.ae_monotone_semimartQuadVariation`, and `BrownianMotion/Ito/Covariation.lean`,
declaration `IsSemimartingale.tendstoInMeasure_sum_inner`, for semimartingales and the integral
built there from a control process. Here they are proved for an arbitrary extension of the
elementary integral.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  {P : Measure Ω}

section Covariation

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C : E →L[ℝ] F →L[ℝ] G} {U U' : ι → Ω → E} {X X' : ι → Ω → F}
  {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
  {J : (ι → Ω → F) → ι → Ω → G} {S' : Set (ι → Ω → F)}

/-- **Integration by parts.** Let `U` and `X` be strongly adapted processes with paths bounded on
every `[⊥, t]` and with left values `U'` and `X'`, and let `C` be a continuous bilinear map. Let
`I`, an extension of the elementary integral against `X`, and `J`, one against `U` for the bilinear
map `C` with its arguments exchanged, have domains which contain the predictable processes with
paths bounded on every `[⊥, t]`. Then `U` and `X` have the covariation
`C (U t) (X t) - C (U ⊥) (X ⊥) - ∫ C (U', dX) - ∫ C (dU, X')`. -/
theorem isCovariation (hI : IsElementaryIntegralExtension C X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hJ : IsElementaryIntegralExtension C.flip U 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hU : StronglyAdapted 𝓕 U) (hUb : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t))
    (hU_bot : U' ⊥ = U ⊥) (hU' : ∀ t ω, Tendsto (fun x : Iio t ↦ U x ω) atTop (𝓝 (U' t ω)))
    (hX : StronglyAdapted 𝓕 X) (hXb : ∀ ω t, BddAbove ((fun s ↦ ‖X s ω‖) '' Iic t))
    (hX_bot : X' ⊥ = X ⊥) (hX' : ∀ t ω, Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (X' t ω))) :
    C.IsCovariation U X P fun t ω ↦
      C (U t ω) (X t ω) - C (U ⊥ ω) (X ⊥ ω) - I U' t ω - J X' t ω :=
  ContinuousLinearMap.isCovariation_iff.2 fun _ hD ↦
    hI.tendstoUcp_sum_sub_leftStep_sub_leftStep hS hJ hS' hU hUb hU_bot hU' hX hXb hX_bot hX' hD

/-- **Integration by parts for càdlàg processes.** On a time index with compact intervals, let `U`
and `X` be strongly adapted processes with càdlàg paths. Let `I`, an extension of the elementary
integral against `X`, and `J`, one against `U` for the bilinear map `C` with its arguments
exchanged, have domains which contain the predictable processes with paths bounded on every
`[⊥, t]`. Then `U` and `X` have the covariation
`C (U t) (X t) - C (U ⊥) (X ⊥) - ∫ C (U₋, dX) - ∫ C (dU, X₋)`. -/
theorem isCovariation_of_isCadlag [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
    (hI : IsElementaryIntegralExtension C X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hJ : IsElementaryIntegralExtension C.flip U 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hU : StronglyAdapted 𝓕 U) (hUc : ∀ ω, IsCadlag (U · ω))
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    C.IsCovariation U X P fun t ω ↦ C (U t ω) (X t ω) - C (U ⊥ ω) (X ⊥ ω) -
      I (leftLimProcess U) t ω - J (leftLimProcess X) t ω :=
  hI.isCovariation hS hJ hS' hU (fun ω ↦ (hUc ω).bddAbove_norm_image_Iic) (leftLimProcess_bot U)
    (fun t ω ↦ tendsto_coe_Iio_leftLimProcess ((hUc ω).tendsto_nhdsLT t))
    hX (fun ω ↦ (hXc ω).bddAbove_norm_image_Iic) (leftLimProcess_bot X)
    fun t ω ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT t)

end Covariation

/-! ### Quadratic variation -/

section Square

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X X' : ι → Ω → F}
  {I : (ι → Ω → F) → ι → Ω → ℝ} {S : Set (ι → Ω → F)}

/-- Let `X` be a strongly adapted process with values in a real inner product space, with paths
bounded on every `[⊥, t]` and with left values `X'`. Let `I`, an extension of the elementary
integral against `X` for the inner product, have a domain which contains the predictable processes
with paths bounded on every `[⊥, t]`. Then `X` has the quadratic variation `‖X t‖² - ‖X ⊥‖² - 2 ∫
⟪X', dX⟫`. -/
theorem isCovariation_self (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hX : StronglyAdapted 𝓕 X) (hXb : ∀ ω t, BddAbove ((fun s ↦ ‖X s ω‖) '' Iic t))
    (hbot : X' ⊥ = X ⊥) (hX' : ∀ t ω, Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (X' t ω))) :
    (innerSL ℝ).IsCovariation X X P
      fun t ω ↦ ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * I X' t ω := by
  refine ContinuousLinearMap.isCovariation_iff.2 fun D hD ↦ ?_
  simpa only [innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq] using
    hI.tendstoUcp_sum_norm_sub_leftStep_sq hS hX hXb hbot hX' hD

/-- **Quadratic variation of a càdlàg process.** On a time index with compact intervals, let `X` be
a strongly adapted process with càdlàg paths, with values in a real inner product space. Let `I`, an
extension of the elementary integral against `X` for the inner product, have a domain which contains
the predictable processes with paths bounded on every `[⊥, t]`. Then `X` has the quadratic variation
`‖X t‖² - ‖X ⊥‖² - 2 ∫ ⟪X₋, dX⟫`. -/
theorem isCovariation_self_of_isCadlag [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
    (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    (innerSL ℝ).IsCovariation X X P
      fun t ω ↦ ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * I (leftLimProcess X) t ω :=
  hI.isCovariation_self hS hX (fun ω ↦ (hXc ω).bddAbove_norm_image_Iic) (leftLimProcess_bot X)
    fun t ω ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT t)

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- Let `X` be a strongly adapted process with paths bounded on every `[⊥, t]` and with left values
`X'`, and let `I`, an extension of the elementary integral against `X` for the inner product, have a
domain which contains the predictable processes with paths bounded on every `[⊥, t]`. Then for each
fixed pair of times `s ≤ t`, almost surely
`‖X s‖² - 2 ∫_{(⊥, s]} ⟪X', dX⟫ ≤ ‖X t‖² - 2 ∫_{(⊥, t]} ⟪X', dX⟫`. -/
theorem ae_norm_sq_sub_two_mul_le
    (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hX : StronglyAdapted 𝓕 X) (hXb : ∀ ω t, BddAbove ((fun s ↦ ‖X s ω‖) '' Iic t))
    (hbot : X' ⊥ = X ⊥) (hX' : ∀ t ω, Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (X' t ω)))
    {s t : ι} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ‖X s ω‖ ^ 2 - 2 * I X' s ω ≤ ‖X t ω‖ ^ 2 - 2 * I X' t ω := by
  filter_upwards [(hI.isCovariation_self hS hX hXb hbot hX').ae_apply_le
    (fun x ↦ real_inner_self_nonneg) hst] with ω hω
  linarith

/-- On a time index with compact intervals, let `X` be a strongly adapted process with càdlàg paths,
and let `I`, an extension of the elementary integral against `X` for the inner product, have a
domain which contains the predictable processes with paths bounded on every `[⊥, t]`. Then almost
every path of `‖X t‖² - 2 ∫_{(⊥, t]} ⟪X₋, dX⟫` is nondecreasing. -/
theorem ae_monotone_norm_sq_sub_two_mul [CompactIccSpace ι]
    (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ ‖X t ω‖ ^ 2 - 2 * I (leftLimProcess X) t ω := by
  filter_upwards [(hI.isCovariation_self_of_isCadlag hS hX hXc).ae_monotone
    (fun x ↦ real_inner_self_nonneg) (ae_of_all _ fun ω ↦ (hXc ω).isRightContinuous)]
    with ω hω s t hst
  have := hω hst
  dsimp only at this ⊢
  linarith

end Square

end TauCeti.IsElementaryIntegralExtension
