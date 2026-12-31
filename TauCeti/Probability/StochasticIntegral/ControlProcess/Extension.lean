/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.StochasticIntegral.ControlProcess.DominatedConvergence
import TauCeti.Probability.StochasticIntegral.Extension.Integrator
import TauCeti.Probability.StochasticIntegral.Extension.Path
import TauCeti.Probability.StochasticIntegral.Extension.Stopping

/-!
# The stochastic integral is the extension of the elementary integral

Let `A` be a control process of `X`. The stochastic integral `ContinuousLinearMap.stochIntegral`,
restricted to the processes integrable with respect to `A`, is an extension of the elementary
integral of simple processes in the sense of `TauCeti.IsElementaryIntegralExtension`: it is linear
and satisfies the dominated convergence theorem. By the uniqueness of such extensions, every
construction of a stochastic integral which has these properties agrees with it on `X`-integrable
processes.

The properties of the extensions of the elementary integral then apply to the stochastic integral.
This gives the regularity and the jumps of its paths, its behaviour under stopping, and its
linearity in the integrator.

## Main statements

* `ContinuousLinearMap.IsControlProcess.isElementaryIntegralExtension_stochIntegral`: the stochastic
  integral is an extension of the elementary integral to the processes integrable with respect to a
  control process.
* `TauCeti.IsElementaryIntegralExtension.indist_stochIntegral`: **uniqueness**. Every extension of
  the elementary integral agrees with the stochastic integral on the `X`-integrable processes of its
  domain.
* `ContinuousLinearMap.ae_isCadlag_stochIntegral`,
  `ContinuousLinearMap.ae_continuous_stochIntegral`: the integral has càdlàg paths if `X` does, and
  continuous paths if `X` does.
* `ContinuousLinearMap.IsStochIntegrable.ae_forall_stochIntegral_sub_leftLimProcess_eq`: the
  **jump formula** `Δ(∫ B(V, dX)) = B(V, ΔX)`.
* `ContinuousLinearMap.IsStochIntegrable.stochIntegral_ite_le`,
  `ContinuousLinearMap.IsStochIntegrable.stochIntegral_stoppedProcess_right`: the integral stopped
  at a stopping time `τ` is the integral of `1_{⟦⊥, τ⟧} V`, and also the integral of `V` against the
  stopped process `X^τ`.
* `ContinuousLinearMap.IsStochIntegrable.stochIntegral_add_right`, `stochIntegral_sub_right`,
  `ContinuousLinearMap.stochIntegral_smul_right`, `stochIntegral_neg_right`: linearity in the
  integrator.

The integrators are assumed to have almost everywhere strongly measurable values and almost surely
right-continuous paths, the space `G` in which the integrals take values is assumed to be complete,
and the measure is assumed to be finite.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter IX, §4.

## Provenance

The statements are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
files `Characterization.lean` (declarations `isElementaryIntegralExtension_stochIntegral` and
`IsElementaryIntegralExtension.ae_eq_stochIntegral`), `Jump.lean`, `Stopping.lean` and
`Linearity.lean` of `BrownianMotion/Integral`, by Rémy Degenne. There the properties of the paths,
stopping and linearity in the integrator are proved for the stochastic integral. Here they are
deduced from those of arbitrary extensions of the elementary integral.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E} {τ : Ω → WithTop ι}

/-! ### The extension theorem and uniqueness -/

section Extension

variable [CompleteSpace G] [IsFiniteMeasure P]

/-- **The stochastic integral is an extension of the elementary integral.** If `A` is a control
process of `X`, then the stochastic integral against `X`, defined on the processes integrable with
respect to `A`, extends the elementary integral, is linear, and satisfies the dominated convergence
theorem. -/
theorem ContinuousLinearMap.IsControlProcess.isElementaryIntegralExtension_stochIntegral
    (hA : B.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    IsElementaryIntegralExtension B X 𝓕 P (fun V ↦ B.stochIntegral V X 𝓕 P)
      {V | IsControlIntegrable 𝓕 A V} where
  mem_simple W := W.isControlIntegrable
  simple W := hA.stochIntegral_simpleProcess hX hX_rc W
  add_mem hV hW := hV.add hW
  add hV hW := hA.stochIntegral_add hX hX_rc hV hW
  smul_mem c hV := hV.smul c
  smul c _ := stochIntegral_smul hX hX_rc c _
  congr hV hW h := hA.stochIntegral_congr_ae hX hX_rc hV hW <| h.mono fun _ hω ↦ ae_of_all _ hω
  mem_of_tendsto hW hΦ h_le h_lim := hΦ.norm.of_tendsto (fun n ↦ (hW n).isStronglyPredictable)
    (fun n t _ ω ↦ h_le n t ω) h_lim
  tendstoUcp hW hΦ h_le h_lim := hA.tendstoUcp_stochIntegral hX hX_rc hW
    (hΦ.norm.of_tendsto (fun n ↦ (hW n).isStronglyPredictable) (fun n t _ ω ↦ h_le n t ω) h_lim)
    hΦ.norm (ae_of_all _ fun ω n ↦ ae_of_all _ fun t ↦ h_le n t ω)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ h_lim t ω)

/-- **Uniqueness of the stochastic integral.** Every extension `I` of the elementary integral
against `X` agrees with the stochastic integral, up to indistinguishability, on the `X`-integrable
processes which belong to its domain. -/
theorem TauCeti.IsElementaryIntegralExtension.indist_stochIntegral
    {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : B.IsStochIntegrable V X 𝓕 P)
    (hVS : V ∈ S) : I V ≡ᵐ[P] B.stochIntegral V X 𝓕 P :=
  let ⟨_, hA, hVA⟩ := ContinuousLinearMap.isStochIntegrable_iff.1 hV
  hI.indist (hA.isElementaryIntegralExtension_stochIntegral hX hX_rc) hV.isStronglyPredictable
    hVS hVA

end Extension

namespace ContinuousLinearMap

/-! ### Integrability with respect to other integrators -/

namespace IsStochIntegrable

/-- The restriction of an `X`-integrable process to the times `t ≤ τ` is `X`-integrable, for every
stopping time `τ`. -/
theorem ite_le (hV : B.IsStochIntegrable V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    B.IsStochIntegrable (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) X 𝓕 P :=
  hV.mono (hV.isStronglyPredictable.ite_le hτ) fun t _ ω ↦ by split_ifs <;> simp

/-- An `X`-integrable process is integrable with respect to `X` stopped at any random time. -/
theorem stoppedProcess_right (hV : B.IsStochIntegrable V X 𝓕 P) (τ : Ω → WithTop ι) :
    B.IsStochIntegrable V (stoppedProcess X τ) 𝓕 P :=
  let ⟨_, hA, h⟩ := isStochIntegrable_iff.1 hV
  (hA.stoppedProcess τ).isStochIntegrable h

/-- An `X`-integrable process is integrable with respect to every scalar multiple of `X`. -/
theorem smul_right (hV : B.IsStochIntegrable V X 𝓕 P) (c : ℝ) :
    B.IsStochIntegrable V (c • X) 𝓕 P :=
  let ⟨_, hA, h⟩ := isStochIntegrable_iff.1 hV
  (hA.smul c).isStochIntegrable (h.const_mul_control (abs_nonneg c))

/-- An `X`-integrable process is integrable with respect to `-X`. -/
theorem neg_right (hV : B.IsStochIntegrable V X 𝓕 P) : B.IsStochIntegrable V (-X) 𝓕 P :=
  let ⟨_, hA, h⟩ := isStochIntegrable_iff.1 hV
  hA.neg.isStochIntegrable h

/-- A process which is integrable with respect to `X` and to `Y` is integrable with respect to
`X + Y`, if `X` has almost everywhere strongly measurable values and almost surely right-continuous
paths. -/
theorem add_right (hVX : B.IsStochIntegrable V X 𝓕 P) (hVY : B.IsStochIntegrable V Y 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    B.IsStochIntegrable V (X + Y) 𝓕 P :=
  let ⟨_, hA₁, h₁⟩ := isStochIntegrable_iff.1 hVX
  let ⟨_, hA₂, h₂⟩ := isStochIntegrable_iff.1 hVY
  (hA₁.add hX_rc hX hA₂).isStochIntegrable <| (h₁.add_control h₂ hA₁.monotone hA₁.isRightContinuous
    hA₂.monotone hA₂.isRightContinuous).const_mul_control zero_le_two

/-- A process which is integrable with respect to `X` and to `Y` is integrable with respect to
`X - Y`, if `X` has almost everywhere strongly measurable values and almost surely right-continuous
paths. -/
theorem sub_right (hVX : B.IsStochIntegrable V X 𝓕 P) (hVY : B.IsStochIntegrable V Y 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    B.IsStochIntegrable V (X - Y) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hVX.add_right hVY.neg_right hX hX_rc

end IsStochIntegrable

variable [CompleteSpace G] [IsFiniteMeasure P]

/-! ### Paths and jumps -/

/-- The stochastic integral against a process with almost surely càdlàg paths has almost surely
càdlàg paths. The integrand need not be `X`-integrable, as the integral is `0` otherwise. -/
theorem ae_isCadlag_stochIntegral (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_cadlag : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, IsCadlag (B.stochIntegral V X 𝓕 P · ω) := by
  by_cases hV : B.IsStochIntegrable V X 𝓕 P
  · obtain ⟨A, hA, hVA⟩ := isStochIntegrable_iff.1 hV
    exact (hA.isElementaryIntegralExtension_stochIntegral hX
      (hX_cadlag.mono fun _ h ↦ h.isRightContinuous)).ae_isCadlag hX_cadlag
        hVA.isStronglyPredictable hVA
  · rw [stochIntegral_of_not_isStochIntegrable hV]
    exact ae_of_all _ fun _ ↦ continuous_const.isCadlag

/-- The stochastic integral against a process with almost surely continuous paths has almost surely
continuous paths. The integrand need not be `X`-integrable, as the integral is `0` otherwise. -/
theorem ae_continuous_stochIntegral (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, Continuous (B.stochIntegral V X 𝓕 P · ω) := by
  by_cases hV : B.IsStochIntegrable V X 𝓕 P
  · obtain ⟨A, hA, hVA⟩ := isStochIntegrable_iff.1 hV
    exact (hA.isElementaryIntegralExtension_stochIntegral hX
      (hX_cont.mono fun _ h ↦ h.isCadlag.isRightContinuous)).ae_continuous hX_cont
        hVA.isStronglyPredictable hVA
  · rw [stochIntegral_of_not_isStochIntegrable hV]
    exact ae_of_all _ fun _ ↦ continuous_const

/-- **Jumps of the stochastic integral.** If `X` has almost surely càdlàg paths and `V` is
`X`-integrable, then almost surely, at every time `t`, the jump of the integral is `B (V t, ΔX t)`.
The left values are those of the left-limit process `MeasureTheory.leftLimProcess`, that is, the
value at the predecessor of `t` if there is one. -/
theorem IsStochIntegrable.ae_forall_stochIntegral_sub_leftLimProcess_eq
    (hV : B.IsStochIntegrable V X 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_cadlag : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, B.stochIntegral V X 𝓕 P t ω - leftLimProcess (B.stochIntegral V X 𝓕 P) t ω =
      B (V t ω) (X t ω - leftLimProcess X t ω) :=
  let ⟨_, hA, hVA⟩ := isStochIntegrable_iff.1 hV
  (hA.isElementaryIntegralExtension_stochIntegral hX
    (hX_cadlag.mono fun _ h ↦ h.isRightContinuous)).ae_forall_sub_leftLimProcess_eq
      (hX_cadlag.mono fun _ h ↦ h.tendsto_nhdsLT) hV.isStronglyPredictable hVA

variable (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))

include hX hX_rc

/-! ### Stopping -/

/-- **Stopping the integrand.** For an `X`-integrable process `V` and a stopping time `τ`, the
integral of the restriction of `V` to the times `t ≤ τ` is the integral of `V` stopped at `τ`. -/
theorem IsStochIntegrable.stochIntegral_ite_le (hV : B.IsStochIntegrable V X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    B.stochIntegral (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) X 𝓕 P ≡ᵐ[P]
      stoppedProcess (B.stochIntegral V X 𝓕 P) τ :=
  let ⟨_, hA, hVA⟩ := isStochIntegrable_iff.1 hV
  (hA.isElementaryIntegralExtension_stochIntegral hX hX_rc).indist_ite_le hX_rc
    hV.isStronglyPredictable hVA hτ

/-- **Stopping the integrator.** For an `X`-integrable process `V` and a stopping time `τ`, the
integral of `V` against `X` stopped at `τ` is the integral of `V` against `X`, stopped at `τ`. -/
theorem IsStochIntegrable.stochIntegral_stoppedProcess_right (hV : B.IsStochIntegrable V X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    B.stochIntegral V (stoppedProcess X τ) 𝓕 P ≡ᵐ[P] stoppedProcess (B.stochIntegral V X 𝓕 P) τ :=
  let ⟨_, hA, hVA⟩ := isStochIntegrable_iff.1 hV
  ((hA.stoppedProcess τ).isElementaryIntegralExtension_stochIntegral
      (hτ.aestronglyMeasurable_stoppedProcess hX hX_rc)
      (hX_rc.mono fun _ h ↦ h.stoppedProcess)).indist_stoppedProcess_integrator
    (hA.isElementaryIntegralExtension_stochIntegral hX hX_rc) hV.isStronglyPredictable hVA hVA

/-! ### Linearity in the integrator -/

/-- **Additivity of the stochastic integral** in the integrator, for an integrand which is
integrable with respect to both integrators. -/
theorem IsStochIntegrable.stochIntegral_add_right (hVX : B.IsStochIntegrable V X 𝓕 P)
    (hVY : B.IsStochIntegrable V Y 𝓕 P) (hY : ∀ t, AEStronglyMeasurable (Y t) P)
    (hY_rc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) :
    B.stochIntegral V (X + Y) 𝓕 P ≡ᵐ[P] B.stochIntegral V X 𝓕 P + B.stochIntegral V Y 𝓕 P :=
  let ⟨_, hA₁, h₁⟩ := isStochIntegrable_iff.1 hVX
  let ⟨_, hA₂, h₂⟩ := isStochIntegrable_iff.1 hVY
  let ⟨_, hA, h⟩ := isStochIntegrable_iff.1 (hVX.add_right hVY hX hX_rc)
  (hA.isElementaryIntegralExtension_stochIntegral (fun t ↦ (hX t).add (hY t))
      (by filter_upwards [hX_rc, hY_rc] with ω h h' using h.add h')).indist_add_integrator
    (hA₁.isElementaryIntegralExtension_stochIntegral hX hX_rc)
    (hA₂.isElementaryIntegralExtension_stochIntegral hY hY_rc) hVX.isStronglyPredictable h h₁ h₂

/-- **Homogeneity of the stochastic integral** in the integrator. No integrability is required. -/
theorem stochIntegral_smul_right (c : ℝ) (V : ι → Ω → E) :
    B.stochIntegral V (c • X) 𝓕 P ≡ᵐ[P] c • B.stochIntegral V X 𝓕 P := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul]
    exact ae_of_all _ fun ω t ↦ congr($(stochIntegral_const_right B V 0 𝓕 P) t ω)
  by_cases hV : B.IsStochIntegrable V X 𝓕 P
  · obtain ⟨A, hA, h⟩ := isStochIntegrable_iff.1 hV
    obtain ⟨A', hA', h'⟩ := isStochIntegrable_iff.1 (hV.smul_right c)
    exact (hA'.isElementaryIntegralExtension_stochIntegral (fun t ↦ (hX t).const_smul c)
      (hX_rc.mono fun _ h ↦ h.const_smul c)).indist_smul_integrator
        (hA.isElementaryIntegralExtension_stochIntegral hX hX_rc) h.isStronglyPredictable h' h
  · have hV' : ¬ B.IsStochIntegrable V (c • X) 𝓕 P := fun h ↦
      hV (by simpa only [inv_smul_smul₀ hc] using h.smul_right c⁻¹)
    rw [stochIntegral_of_not_isStochIntegrable hV, stochIntegral_of_not_isStochIntegrable hV',
      smul_zero]

/-- The stochastic integral against `-X` is the opposite of the stochastic integral against `X`. No
integrability is required. -/
theorem stochIntegral_neg_right (V : ι → Ω → E) :
    B.stochIntegral V (-X) 𝓕 P ≡ᵐ[P] -B.stochIntegral V X 𝓕 P := by
  simpa only [neg_smul, one_smul] using stochIntegral_smul_right (B := B) (𝓕 := 𝓕) hX hX_rc (-1) V

/-- The stochastic integral commutes with the subtraction of the integrators, for an integrand which
is integrable with respect to both of them. -/
theorem IsStochIntegrable.stochIntegral_sub_right (hVX : B.IsStochIntegrable V X 𝓕 P)
    (hVY : B.IsStochIntegrable V Y 𝓕 P) (hY : ∀ t, AEStronglyMeasurable (Y t) P)
    (hY_rc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) :
    B.stochIntegral V (X - Y) 𝓕 P ≡ᵐ[P] B.stochIntegral V X 𝓕 P - B.stochIntegral V Y 𝓕 P := by
  simpa only [sub_eq_add_neg] using
    (hVX.stochIntegral_add_right hX hX_rc hVY.neg_right (fun t ↦ (hY t).neg)
      (hY_rc.mono fun _ h ↦ h.neg)).trans
      ((Indistinguishable.refl P _).add (stochIntegral_neg_right hY hY_rc V))

end ContinuousLinearMap
