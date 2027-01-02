/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.StochasticIntegral.ControlProcess.Associativity
import TauCeti.Probability.StochasticIntegral.ControlProcess.FiniteVariation

/-!
# Controlled integrators

A process `X` is a **controlled integrator** for a continuous bilinear map `B` if it has almost
everywhere strongly measurable values, almost surely right-continuous paths, and a control process
for `B`. These are the hypotheses under which the stochastic integral `∫ B(V, dX)` against `X` is
meaningful and has its algebraic properties: for processes without a control process the integral
is `0`.

Controlled integrators are stable under sums, multiples, stopping, and replacement by an
indistinguishable process. If the continuous linear maps `L` and `M` intertwine `B` and `B'`, then
`L ∘ X` is a controlled integrator for `B'` when `X` is one for `B`. The stochastic integral against
a process with almost everywhere strongly measurable values and almost surely right-continuous paths
is a controlled integrator for the scalar multiplication, if its values lie in a complete space.
Strongly adapted processes of finite variation are controlled integrators.

## Main definitions

* `ContinuousLinearMap.IsControlledIntegrator B X 𝓕 P`.

## Main statements

* `ContinuousLinearMap.IsControlledIntegrator.add`, `sub`, `neg`, `const_smul`, `stoppedProcess`,
  `congr`, `comp_of_intertwining`: stability properties.
* `ContinuousLinearMap.isControlledIntegrator_neg_iff`: a process is a controlled integrator if and
  only if its opposite is one.
* `TauCeti.HasFiniteVariation.isControlledIntegrator`: strongly adapted processes of finite
  variation are controlled integrators.
* `ContinuousLinearMap.isControlledIntegrator_stochIntegral`: the stochastic integral against a
  process with almost everywhere strongly measurable values and almost surely right-continuous paths
  is a controlled integrator for the scalar multiplication.
-/

public section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F F' G G' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F} {V : ι → Ω → E}

/-- A process `X` is a **controlled integrator** for the continuous bilinear map `B` if it has
almost everywhere strongly measurable values, almost surely right-continuous paths, and a control
process for `B`. -/
structure IsControlledIntegrator (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : Prop where
  /-- The values of a controlled integrator are almost everywhere strongly measurable. -/
  aestronglyMeasurable (t : ι) : AEStronglyMeasurable (X t) P
  /-- The paths of a controlled integrator are almost surely right-continuous. -/
  ae_isRightContinuous : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)
  /-- A controlled integrator has a control process. -/
  exists_isControlProcess : ∃ A : ι → Ω → ℝ, B.IsControlProcess X A 𝓕 P

/-- A process constant in time, with an almost everywhere strongly measurable value, is a
controlled integrator. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.isControlledIntegrator_const {c : Ω → F}
    (hc : AEStronglyMeasurable c P) : B.IsControlledIntegrator (fun _ ↦ c) 𝓕 P :=
  ⟨fun _ ↦ hc, ae_of_all _ fun _ ↦ IsRightContinuous.const,
    0, isControlProcess_const_zero B c 𝓕 P⟩

namespace IsControlledIntegrator

/-- A predictable process whose paths are bounded on each interval `[⊥, t]` is integrable with
respect to a controlled integrator. -/
theorem isStochIntegrable_of_bddAbove (hX : B.IsControlledIntegrator X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    B.IsStochIntegrable V X 𝓕 P :=
  let ⟨_, hA⟩ := hX.exists_isControlProcess
  hA.isStochIntegrable_of_bddAbove hV h

/-- A bounded predictable process is integrable with respect to a controlled integrator. -/
theorem isStochIntegrable (hX : B.IsControlledIntegrator X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    {C : ℝ} (hC : ∀ t ω, ‖V t ω‖ ≤ C) : B.IsStochIntegrable V X 𝓕 P :=
  hX.isStochIntegrable_of_bddAbove hV fun ω _ ↦ ⟨C, forall_mem_image.2 fun s _ ↦ hC s ω⟩

/-- A process indistinguishable from a controlled integrator is a controlled integrator. -/
theorem congr (hX : B.IsControlledIntegrator X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    B.IsControlledIntegrator Y 𝓕 P := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess
  refine ⟨fun t ↦ (hX.aestronglyMeasurable t).congr (h.mono fun _ hω ↦ hω t), ?_, A,
    hA.congr (h.mono fun _ hω t ↦ by simp only [hω])⟩
  filter_upwards [h, hX.ae_isRightContinuous] with ω hω hX_rc
  exact funext hω ▸ hX_rc

/-- The opposite of a controlled integrator is a controlled integrator. -/
protected theorem neg (hX : B.IsControlledIntegrator X 𝓕 P) :
    B.IsControlledIntegrator (-X) 𝓕 P :=
  let ⟨A, hA⟩ := hX.exists_isControlProcess
  ⟨fun t ↦ (hX.aestronglyMeasurable t).neg, hX.ae_isRightContinuous.mono fun _ h ↦ h.neg,
    A, hA.neg⟩

/-- The opposite of a process is a controlled integrator if and only if the process is one. -/
@[simp]
theorem _root_.ContinuousLinearMap.isControlledIntegrator_neg_iff :
    B.IsControlledIntegrator (-X) 𝓕 P ↔ B.IsControlledIntegrator X 𝓕 P :=
  ⟨fun h ↦ neg_neg X ▸ h.neg, .neg⟩

/-- A multiple of a controlled integrator by a real number is a controlled integrator. -/
protected theorem const_smul (hX : B.IsControlledIntegrator X 𝓕 P) (c : ℝ) :
    B.IsControlledIntegrator (c • X) 𝓕 P :=
  let ⟨_, hA⟩ := hX.exists_isControlProcess
  ⟨fun t ↦ (hX.aestronglyMeasurable t).const_smul c,
    hX.ae_isRightContinuous.mono fun _ h ↦ h.const_smul c, _, hA.smul c⟩

/-- The sum of two controlled integrators is a controlled integrator. -/
protected theorem add [CompactIccSpace ι] (hX : B.IsControlledIntegrator X 𝓕 P)
    (hY : B.IsControlledIntegrator Y 𝓕 P) : B.IsControlledIntegrator (X + Y) 𝓕 P := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess
  obtain ⟨A', hA'⟩ := hY.exists_isControlProcess
  refine ⟨fun t ↦ (hX.aestronglyMeasurable t).add (hY.aestronglyMeasurable t), ?_, _,
    hA.add hX.ae_isRightContinuous hX.aestronglyMeasurable hA'⟩
  filter_upwards [hX.ae_isRightContinuous, hY.ae_isRightContinuous] with ω h h' using h.add h'

/-- The difference of two controlled integrators is a controlled integrator. -/
protected theorem sub [CompactIccSpace ι] (hX : B.IsControlledIntegrator X 𝓕 P)
    (hY : B.IsControlledIntegrator Y 𝓕 P) : B.IsControlledIntegrator (X - Y) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- A controlled integrator stopped at a stopping time, for any filtration `𝓖`, is a controlled
integrator. -/
protected theorem stoppedProcess (hX : B.IsControlledIntegrator X 𝓕 P)
    {𝓖 : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓖 τ) :
    B.IsControlledIntegrator (stoppedProcess X τ) 𝓕 P :=
  let ⟨A, hA⟩ := hX.exists_isControlProcess
  ⟨hτ.aestronglyMeasurable_stoppedProcess hX.aestronglyMeasurable hX.ae_isRightContinuous,
    hX.ae_isRightContinuous.mono fun _ h ↦ h.stoppedProcess, A, hA.stoppedProcess τ⟩

/-- **Images of controlled integrators by linear maps.** Let `L : F →L[ℝ] F'` and
`M : G →L[ℝ] G'` intertwine `B` and `B'`. If `X` is a controlled integrator for `B`, then `L ∘ X`
is a controlled integrator for `B'`. -/
theorem comp_of_intertwining {B' : E →L[ℝ] F' →L[ℝ] G'} (hX : B.IsControlledIntegrator X 𝓕 P)
    (L : F →L[ℝ] F') (M : G →L[ℝ] G') (h : ∀ e x, B' e (L x) = M (B e x)) :
    B'.IsControlledIntegrator (fun t ω ↦ L (X t ω)) 𝓕 P :=
  let ⟨_, hA⟩ := hX.exists_isControlProcess
  ⟨fun t ↦ L.continuous.comp_aestronglyMeasurable (hX.aestronglyMeasurable t),
    hX.ae_isRightContinuous.mono fun _ hω ↦ hω.continuous_comp L.continuous, _,
    hA.comp_of_intertwining L M le_rfl h⟩

end IsControlledIntegrator

end ContinuousLinearMap

/-! ### Processes of finite variation -/

section FiniteVariation

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [CompactIccSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {X : ι → Ω → F}

/-- A strongly adapted process of finite variation is a controlled integrator, for every continuous
bilinear map and every measure. -/
theorem TauCeti.HasFiniteVariation.isControlledIntegrator (hX : HasFiniteVariation X)
    (hX_adapted : StronglyAdapted 𝓕 X) (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    B.IsControlledIntegrator X 𝓕 P :=
  ⟨fun t ↦ ((hX_adapted t).mono (𝓕.le t)).aestronglyMeasurable,
    ae_of_all _ hX.isRightContinuous, _, hX.isControlProcess hX_adapted B P⟩

end FiniteVariation

/-! ### Integrals as controlled integrators -/

namespace ContinuousLinearMap

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **The stochastic integral is a controlled integrator.** If `X` has almost everywhere strongly
measurable values and almost surely right-continuous paths, then `∫ B(V, dX)` is a controlled
integrator for the scalar multiplication, for every process `V`. The measure need not be finite. -/
theorem isControlledIntegrator_stochIntegral (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (V : ι → Ω → E) :
    (lsmul ℝ ℝ).IsControlledIntegrator (B.stochIntegral V X 𝓕 P) 𝓕 P := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, hW, h⟩
  · rw [h]
    exact (aestronglyMeasurable_const (b := (0 : G))).isControlledIntegrator_const
  refine ⟨aestronglyMeasurable_stochIntegral hX, ae_isRightContinuous_stochIntegral hX hX_rc, _,
    hW.isControlProcess.of_tendsto_integral (B₁ := lsmul ℝ ℝ) (B₂ := B) (B₃ := lsmul ℝ ℝ)
      (B₄ := B) hX_rc hX (fun a v x ↦ by simp) opNorm_lsmul_le hW.toIsControlIntegrable
      hW.isStoppingTime_controlTime (ae_of_all _ hW.eventually_lt_controlTime)
      hW.tendsto_controlNormSq ?_⟩
  filter_upwards [hW.ae_tendstoLocallyUniformly hX hX_rc] with ω hω t
  simpa only [h] using hω.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)

end ContinuousLinearMap
