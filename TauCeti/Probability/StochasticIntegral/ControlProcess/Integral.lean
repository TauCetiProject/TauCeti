/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Approximation
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.IntegralLimit

/-!
# The stochastic integral against a process with a control process

Let `X : ι → Ω → F` be a process, `B : E →L[ℝ] F →L[ℝ] G` a continuous bilinear map and
`V : ι → Ω → E` a predictable process. We say that `V` is `X`-integrable if `X` has a control
process `A` such that `∫_{(⊥, t]} ‖V‖² dA < ∞` for all `t` and all `ω`. The stochastic integral
`∫ B(V, dX)` is then the pointwise limit of the elementary integrals `W n ●[B] X`, for a sequence
`W` of simple processes chosen once and for all which approximates `V` for the control seminorms of
one control process. By `ContinuousLinearMap.IsApproxSeq.indist` the choices do not matter, up to
indistinguishability.

The definition makes sense for all processes, with the value `0` if `V` is not `X`-integrable. The
theorems about the paths assume that the measure is finite, that `G` is complete, and that `X` has
almost everywhere strongly measurable values and almost surely right-continuous paths. The
filtration need not be complete nor right-continuous: the integral against an adapted process is
adapted, as a pointwise limit of adapted processes, and only its paths are right-continuous almost
surely.

## Main definitions

* `ContinuousLinearMap.IsStochIntegrable B V X 𝓕 P`: `V` is integrable with respect to some control
  process of `X`.
* `ContinuousLinearMap.stochIntegral B V X 𝓕 P`: the stochastic integral `∫ B(V, dX)`.

## Main statements

* `ContinuousLinearMap.IsApproxSeq.ae_tendsto_stochIntegral`: the elementary integrals along every
  approximating sequence, for every control process, converge almost surely to the stochastic
  integral.
* `ContinuousLinearMap.IsControlProcess.indist_stochIntegral_of_tendsto`: characterization of the
  stochastic integral by approximation at stopping times which exhaust the time axis.
* `ContinuousLinearMap.stochIntegral_bot`, `stochIntegral_const_right`,
  `stronglyAdapted_stochIntegral`, `IsStochIntegrable.ae_isRightContinuous_stochIntegral`: the
  integral vanishes at `⊥` and for an integrator constant in time, is adapted, and has almost surely
  right-continuous paths.
* `ContinuousLinearMap.IsControlProcess.stochIntegral_simpleProcess`: the stochastic integral
  extends the elementary integral.
* `ContinuousLinearMap.IsStochIntegrable.stochIntegral_congr_of_bot_lt`,
  `IsStochIntegrable.stochIntegral_congr`: the integral depends only on the integrand after `⊥` and
  on the increments of the integrator.
* `ContinuousLinearMap.IsControlProcess.stochIntegral_add`, `stochIntegral_sub`,
  `IsStochIntegrable.stochIntegral_smul`, `IsStochIntegrable.stochIntegral_neg`: linearity in the
  integrand. For sums, the integrands are integrable with respect to a common control process; this
  is the case if one of them is locally bounded (`IsStochIntegrable.stochIntegral_add_of_bddAbove`).

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1 and
  §26.1 to §26.3.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/Integral/Construction.lean` (the declarations `IsStochIntegrable` and
`stochIntegral`, and the first lemmas about them) and `BrownianMotion/Integral/Properties.lean` (the
sections on the regularity and the characterization of the integral), by Rémy Degenne.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X X' : ι → Ω → F} {A : ι → Ω → ℝ} {V V₁ V₂ : ι → Ω → E}
  {W : ℕ → SimpleProcess E 𝓕} {Y : ι → Ω → G}

/-! ### Integrable processes -/

/-- A process `V` is **`X`-integrable** for the continuous bilinear map `B` if it is integrable with
respect to some control process `A` of `X`: `V` is predictable and `∫_{(⊥, t]} ‖V‖² dA < ∞` for all
`t` and `ω`. -/
def IsStochIntegrable (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ A : ι → Ω → ℝ, B.IsControlProcess X A 𝓕 P ∧ IsControlIntegrable 𝓕 A V

/-- Unfolding `IsStochIntegrable`. -/
theorem isStochIntegrable_iff : B.IsStochIntegrable V X 𝓕 P ↔
    ∃ A : ι → Ω → ℝ, B.IsControlProcess X A 𝓕 P ∧ IsControlIntegrable 𝓕 A V := .rfl

/-- A process integrable with respect to a control process of `X` is `X`-integrable. -/
theorem IsControlProcess.isStochIntegrable (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) : B.IsStochIntegrable V X 𝓕 P := ⟨A, hA, hV⟩

/-- A process with an approximating sequence is `X`-integrable. -/
theorem IsApproxSeq.isStochIntegrable (h : B.IsApproxSeq X A V W P) :
    B.IsStochIntegrable V X 𝓕 P := ⟨A, h.isControlProcess, h.toIsControlIntegrable⟩

/-- A simple process is `X`-integrable for every process `X` which has a control process. -/
theorem _root_.TauCeti.SimpleProcess.isStochIntegrable (hA : B.IsControlProcess X A 𝓕 P)
    (U : SimpleProcess E 𝓕) : B.IsStochIntegrable U X 𝓕 P := ⟨A, hA, U.isControlIntegrable⟩

/-- A predictable process whose paths are bounded on each interval `[⊥, t]` is `X`-integrable for
every process `X` which has a control process. -/
theorem IsControlProcess.isStochIntegrable_of_bddAbove (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    B.IsStochIntegrable V X 𝓕 P := ⟨A, hA, hV.isControlIntegrable_of_bddAbove h⟩

namespace IsStochIntegrable

/-- An `X`-integrable process is predictable. -/
theorem isStronglyPredictable (hV : B.IsStochIntegrable V X 𝓕 P) : IsStronglyPredictable 𝓕 V :=
  let ⟨_, _, h⟩ := hV
  h.isStronglyPredictable

/-- For a finite measure, an `X`-integrable process has an approximating sequence, for some control
process of `X`. -/
theorem exists_isApproxSeq [IsFiniteMeasure P] (hV : B.IsStochIntegrable V X 𝓕 P) :
    ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA.exists_isApproxSeq h⟩

/-- A predictable process whose norm is at most the norm of an `X`-integrable process, except
possibly at `⊥`, is `X`-integrable. -/
theorem mono (hV₂ : B.IsStochIntegrable V₂ X 𝓕 P) (hV₁ : IsStronglyPredictable 𝓕 V₁)
    (h : ∀ ⦃t⦄, ⊥ < t → ∀ ω, ‖V₁ t ω‖ ≤ ‖V₂ t ω‖) : B.IsStochIntegrable V₁ X 𝓕 P :=
  let ⟨A, hA, h₂⟩ := hV₂
  ⟨A, hA, h₂.mono hV₁ h⟩

/-- A scalar multiple of an `X`-integrable process is `X`-integrable. -/
theorem smul (hV : B.IsStochIntegrable V X 𝓕 P) (c : ℝ) : B.IsStochIntegrable (c • V) X 𝓕 P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA, h.smul c⟩

/-- The opposite of an `X`-integrable process is `X`-integrable. -/
theorem neg (hV : B.IsStochIntegrable V X 𝓕 P) : B.IsStochIntegrable (-V) X 𝓕 P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA, h.neg⟩

/-- The sum of an `X`-integrable process and of a predictable process whose paths are bounded on
each interval `[⊥, t]` is `X`-integrable. -/
theorem add_of_bddAbove (hV₁ : B.IsStochIntegrable V₁ X 𝓕 P) (hV₂ : IsStronglyPredictable 𝓕 V₂)
    (h : ∀ ω t, BddAbove ((fun s ↦ ‖V₂ s ω‖) '' Iic t)) : B.IsStochIntegrable (V₁ + V₂) X 𝓕 P :=
  let ⟨A, hA, h₁⟩ := hV₁
  ⟨A, hA, h₁.add (hV₂.isControlIntegrable_of_bddAbove h)⟩

/-- Integrability depends only on the increments of the integrator. -/
theorem congr (hV : B.IsStochIntegrable V X 𝓕 P)
    (h : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ X' t ω - X' ⊥ ω) :
    B.IsStochIntegrable V X' 𝓕 P :=
  let ⟨A, hA, h'⟩ := hV
  ⟨A, hA.congr h, h'⟩

end IsStochIntegrable

/-! ### Definition of the integral -/

open scoped Classical in
/-- The **stochastic integral** `∫ B(V, dX)` of a process `V` against a process `X`, for a
continuous bilinear map `B`. If `V` has an approximating sequence `W` of simple processes, for some
control process of `X`, it is the pointwise limit of the elementary integrals `W n ●[B] X` along a
sequence `W` chosen once and for all, and it is `0` otherwise. -/
noncomputable def stochIntegral (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : ι → Ω → G :=
  if h : ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P then
    fun t ω ↦ limUnder atTop fun n ↦ (h.choose_spec.choose n ●[B] X) t ω
  else 0

/-- The stochastic integral is zero, or a pointwise limit along an approximating sequence. -/
private theorem stochIntegral_eq_zero_or (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    (¬ ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P) ∧
        B.stochIntegral V X 𝓕 P = 0 ∨
      ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P ∧
        B.stochIntegral V X 𝓕 P = fun t ω ↦ limUnder atTop fun n ↦ (W n ●[B] X) t ω := by
  by_cases h : ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P
  · exact .inr ⟨_, _, h.choose_spec.choose_spec, by rw [stochIntegral, dite_eq_left h]⟩
  · exact .inl ⟨h, by rw [stochIntegral, dite_eq_right h]⟩

/-- The stochastic integral of a process which is not `X`-integrable is `0`. -/
theorem stochIntegral_of_not_isStochIntegrable (h : ¬ B.IsStochIntegrable V X 𝓕 P) :
    B.stochIntegral V X 𝓕 P = 0 := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with h' | ⟨A, W, hW, -⟩
  · exact h'.2
  · exact absurd hW.isStochIntegrable h

/-- The stochastic integral vanishes at `⊥`. -/
@[simp]
theorem stochIntegral_bot (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : B.stochIntegral V X 𝓕 P ⊥ = 0 := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, -, h⟩
  · simp [h]
  · ext ω
    simpa [h] using (tendsto_const_nhds (x := (0 : G)) (f := atTop (α := ℕ))).limUnder_eq

/-- The stochastic integral against a process constant in time is `0`. -/
@[simp]
theorem stochIntegral_const_right (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (c : Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : B.stochIntegral V (fun _ ↦ c) 𝓕 P = 0 := by
  rcases stochIntegral_eq_zero_or B V (fun _ ↦ c) 𝓕 P with ⟨-, h⟩ | ⟨A, W, -, h⟩
  · exact h
  · ext t ω
    simpa [h] using (tendsto_const_nhds (x := (0 : G)) (f := atTop (α := ℕ))).limUnder_eq

/-! ### Measurability -/

/-- The values of the stochastic integral against a process with strongly measurable values are
strongly measurable. -/
theorem stronglyMeasurable_stochIntegral [CompleteSpace G] (hX : ∀ t, StronglyMeasurable (X t))
    (t : ι) : StronglyMeasurable (B.stochIntegral V X 𝓕 P t) := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, -, h⟩
  · rw [h]
    exact stronglyMeasurable_zero
  · rw [h]
    exact .limUnder fun n ↦ (W n).stronglyMeasurable_integral hX t

/-- The stochastic integral against an adapted process is adapted. The filtration need not be
complete. -/
theorem stronglyAdapted_stochIntegral [CompleteSpace G] (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (B.stochIntegral V X 𝓕 P) := by
  intro t
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, -, h⟩
  · rw [h]
    exact stronglyMeasurable_zero
  · rw [h]
    let : MeasurableSpace Ω := 𝓕 t
    exact .limUnder fun n ↦ (W n).stronglyAdapted_integral hX t

/-! ### Characterization by approximation -/

section Characterization

variable [CompleteSpace G] [IsFiniteMeasure P] (hX : ∀ t, AEStronglyMeasurable (X t) P)
  (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))

include hX hX_rc

/-- The elementary integrals along every approximating sequence of `V`, for every control process of
`X`, converge almost surely to the stochastic integral, at every time. -/
theorem IsApproxSeq.ae_tendsto_stochIntegral (h : B.IsApproxSeq X A V W P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop
      (𝓝 (B.stochIntegral V X 𝓕 P t ω)) := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨h', -⟩ | ⟨A', W', hW', h_eq⟩
  · exact absurd ⟨A, W, h⟩ h'
  have h_lim := h.ae_tendsto hX hX_rc
  filter_upwards [h_lim, h.indist hX hX_rc hW' h_lim (hW'.ae_tendsto hX hX_rc)] with ω hω h_eq' t
  simpa only [h_eq, h_eq' t] using hω t

/-- Along an approximating sequence, almost surely the elementary integrals converge to the
stochastic integral uniformly strictly before every localizing time. -/
theorem IsApproxSeq.ae_tendstoUniformlyOn_stochIntegral (h : B.IsApproxSeq X A V W P) :
    ∀ᵐ ω ∂P, ∀ k, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω)
      (fun t ↦ B.stochIntegral V X 𝓕 P t ω) atTop
      {t | (t : WithTop ι) < controlTime A V k ω} := by
  filter_upwards [h.ae_tendstoUniformlyOn hX hX_rc, h.ae_tendsto_stochIntegral hX hX_rc]
    with ω h_unif h_lim k
  exact (h_unif k).congr_right fun t _ ↦ (h_lim t).limUnder_eq

/-- **Characterization of the stochastic integral by approximation.** Let `V` be integrable with
respect to a control process `A` of `X`, and let `ρ k` be countably many stopping times such that
almost surely every time `t` is strictly before some `ρ k`. If the squared control seminorms of
`W n - V` at every `ρ k` tend to `0`, and the elementary integrals `W n ●[B] X` converge almost
surely to `Y`, then `Y` is indistinguishable from the stochastic integral of `V`. -/
theorem IsControlProcess.indist_stochIntegral_of_tendsto (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) {κ : Type*} [Countable κ] {ρ : κ → Ω → WithTop ι}
    (hρ : ∀ k, IsStoppingTime 𝓕 (ρ k)) (hρ_lt : ∀ᵐ ω ∂P, ∀ t : ι, ∃ k, (t : WithTop ι) < ρ k ω)
    (hW : ∀ k, Tendsto (fun n ↦ P.controlNormSq A (ρ k) (⇑(W n) - V)) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω))) :
    Y ≡ᵐ[P] B.stochIntegral V X 𝓕 P := by
  obtain ⟨U, hU⟩ := hA.exists_isApproxSeq hV
  refine hA.indist_of_tendsto_controlNormSq_sub hX hX_rc
    (ρ := fun (p : κ × ℕ) ω ↦ min (ρ p.1 ω) (controlTime A V p.2 ω))
    (fun p ↦ (hρ p.1).min (hU.isStoppingTime_controlTime p.2)) ?_ hV.isStronglyPredictable
    (fun p ↦ ?_) (fun p ↦ ?_) hY (hU.ae_tendsto_stochIntegral hX hX_rc)
  · filter_upwards [hρ_lt] with ω hω t
    obtain ⟨k, hk⟩ := hω t
    obtain ⟨j, hj⟩ := (hU.eventually_lt_controlTime ω t).exists
    exact ⟨(k, j), lt_min hk hj⟩
  · exact Measure.tendsto_controlNormSq_of_le (hW p.1) (ae_of_all _ fun ω ↦ min_le_left _ _)
  · exact Measure.tendsto_controlNormSq_of_le (hU.tendsto_controlNormSq p.2)
      (ae_of_all _ fun ω ↦ min_le_right _ _)

/-- **The stochastic integral extends the elementary integral**: for a simple process `U`, the
integral `∫ B(U, dX)` is indistinguishable from `U ●[B] X`. -/
theorem IsControlProcess.stochIntegral_simpleProcess (hA : B.IsControlProcess X A 𝓕 P)
    (U : SimpleProcess E 𝓕) : B.stochIntegral U X 𝓕 P ≡ᵐ[P] (U ●[B] X) := by
  filter_upwards [(U.isApproxSeq_const hA).ae_tendsto_stochIntegral hX hX_rc] with ω hω t
  exact tendsto_nhds_unique (hω t) tendsto_const_nhds

/-! ### Regularity -/

namespace IsStochIntegrable

/-- The stochastic integral of an `X`-integrable process has almost surely right-continuous
paths. -/
theorem ae_isRightContinuous_stochIntegral (hV : B.IsStochIntegrable V X 𝓕 P) :
    ∀ᵐ ω ∂P, IsRightContinuous (B.stochIntegral V X 𝓕 P · ω) := by
  obtain ⟨A, W, h⟩ := hV.exists_isApproxSeq
  have h_rc (k : ℕ) := SimpleProcess.ae_continuousWithinAt_Ioi_of_tendstoUniformlyOn_integral hX_rc
    (ae_all_iff.1 (h.ae_tendstoUniformlyOn_stochIntegral hX hX_rc) k)
  filter_upwards [ae_all_iff.2 h_rc] with ω hω t
  obtain ⟨k, hk⟩ := (h.eventually_lt_controlTime ω t).exists
  exact hω k t (mem_nhdsWithin_of_mem_nhds
    ((isOpen_Iio.preimage WithTop.continuous_coe).mem_nhds hk))

/-- The values of the stochastic integral of an `X`-integrable process are almost everywhere
strongly measurable, if those of `X` are. -/
theorem aestronglyMeasurable_stochIntegral (hV : B.IsStochIntegrable V X 𝓕 P) (t : ι) :
    AEStronglyMeasurable (B.stochIntegral V X 𝓕 P t) P := by
  obtain ⟨A, W, h⟩ := hV.exists_isApproxSeq
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (W n).aestronglyMeasurable_integral hX t)
    ((h.ae_tendsto_stochIntegral hX hX_rc).mono fun ω hω ↦ hω t)

/-! ### Dependence on the integrand and on the integrator -/

/-- The value of the integrand at `⊥` plays no role: a predictable process equal to an
`X`-integrable process after `⊥` has the same stochastic integral. -/
theorem stochIntegral_congr_of_bot_lt (hV₁ : B.IsStochIntegrable V₁ X 𝓕 P)
    (hV₂ : IsStronglyPredictable 𝓕 V₂) (h : ∀ ⦃t⦄, ⊥ < t → ∀ ω, V₁ t ω = V₂ t ω) :
    B.stochIntegral V₁ X 𝓕 P ≡ᵐ[P] B.stochIntegral V₂ X 𝓕 P := by
  obtain ⟨A, W, hW⟩ := hV₁.exists_isApproxSeq
  refine hW.isControlProcess.indist_stochIntegral_of_tendsto hX hX_rc
    (hW.toIsControlIntegrable.mono hV₂ fun t ht ω ↦ (congrArg _ (h ht ω)).ge)
    hW.isStoppingTime_controlTime
    (ae_of_all _ fun ω t ↦ (hW.eventually_lt_controlTime ω t).exists) (W := W) (fun k ↦ ?_)
    (hW.ae_tendsto_stochIntegral hX hX_rc)
  refine (hW.tendsto_controlNormSq k).congr fun n ↦ Measure.controlNormSq_congr_eNorm <|
    ae_of_all _ fun ω t ht _ ↦ ?_
  simp only [Pi.sub_apply, h ht ω]

/-- The stochastic integral depends only on the increments of the integrator: if `X - X_⊥` and
`X' - X'_⊥` are indistinguishable, then so are the integrals against `X` and `X'`. The paths of `X'`
are then almost surely right-continuous, like those of `X`. -/
theorem stochIntegral_congr (hV : B.IsStochIntegrable V X 𝓕 P)
    (hX' : ∀ t, AEStronglyMeasurable (X' t) P)
    (h : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ X' t ω - X' ⊥ ω) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] B.stochIntegral V X' 𝓕 P := by
  obtain ⟨A, W, hW⟩ := hV.exists_isApproxSeq
  have hX'_rc : ∀ᵐ ω ∂P, IsRightContinuous (X' · ω) := by
    filter_upwards [hX_rc, h] with ω hω h_eq t
    have h' : (X' · ω) = fun s ↦ X s ω + (X' ⊥ ω - X ⊥ ω) := funext fun s ↦ by
      rw [add_sub_left_comm, h_eq s, add_sub_cancel]
    rw [h']
    exact (hω t).add continuousWithinAt_const
  have hW' : B.IsApproxSeq X' A V W P :=
    ⟨hW.toIsControlIntegrable, hW.isControlProcess.congr h, hW.exists_controlNormSq_le⟩
  filter_upwards [hW.ae_tendsto_stochIntegral hX hX_rc, hW'.ae_tendsto_stochIntegral hX' hX'_rc, h]
    with ω h₁ h₂ hω t
  exact tendsto_nhds_unique (h₁ t) ((h₂ t).congr fun n ↦
    ((W n).integral_apply_eq_of_sub_bot fun s _ ↦ hω s).symm)

end IsStochIntegrable

/-! ### Linearity in the integrand -/

/-- **Additivity of the stochastic integral** in the integrand, for integrands which are integrable
with respect to a common control process. -/
theorem IsControlProcess.stochIntegral_add (hA : B.IsControlProcess X A 𝓕 P)
    (hV₁ : IsControlIntegrable 𝓕 A V₁) (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    B.stochIntegral (V₁ + V₂) X 𝓕 P ≡ᵐ[P]
      B.stochIntegral V₁ X 𝓕 P + B.stochIntegral V₂ X 𝓕 P := by
  obtain ⟨W₁, h₁⟩ := hA.exists_isApproxSeq hV₁
  obtain ⟨W₂, h₂⟩ := hA.exists_isApproxSeq hV₂
  have hρ (k : ℕ) := (h₁.isStoppingTime_controlTime k).min (h₂.isStoppingTime_controlTime k)
  refine (hA.indist_stochIntegral_of_tendsto hX hX_rc (hV₁.add hV₂) (W := fun n ↦ W₁ n + W₂ n) hρ
    (ae_of_all _ fun ω t ↦ ?_) (fun k ↦ ?_) ?_).symm
  · obtain ⟨k, hk₁, hk₂⟩ :=
      ((h₁.eventually_lt_controlTime ω t).and (h₂.eventually_lt_controlTime ω t)).exists
    exact ⟨k, lt_min hk₁ hk₂⟩
  · simp only [SimpleProcess.coe_add, add_sub_add_comm]
    exact hA.tendsto_controlNormSq_add (hρ k)
      (fun n ↦ (W₁ n).isStronglyPredictable.sub hV₁.isStronglyPredictable)
      (fun n ↦ (W₂ n).isStronglyPredictable.sub hV₂.isStronglyPredictable)
      (Measure.tendsto_controlNormSq_of_le (h₁.tendsto_controlNormSq k)
        (ae_of_all _ fun ω ↦ min_le_left _ _))
      (Measure.tendsto_controlNormSq_of_le (h₂.tendsto_controlNormSq k)
        (ae_of_all _ fun ω ↦ min_le_right _ _))
  · filter_upwards [h₁.ae_tendsto_stochIntegral hX hX_rc, h₂.ae_tendsto_stochIntegral hX hX_rc]
      with ω hω₁ hω₂ t
    simp only [SimpleProcess.integral_add_left, Pi.add_apply]
    exact (hω₁ t).add (hω₂ t)

namespace IsStochIntegrable

/-- **Homogeneity of the stochastic integral** in the integrand. -/
theorem stochIntegral_smul (hV : B.IsStochIntegrable V X 𝓕 P) (c : ℝ) :
    B.stochIntegral (c • V) X 𝓕 P ≡ᵐ[P] c • B.stochIntegral V X 𝓕 P := by
  obtain ⟨A, W, h⟩ := hV.exists_isApproxSeq
  refine (h.isControlProcess.indist_stochIntegral_of_tendsto hX hX_rc
    (h.toIsControlIntegrable.smul c) (W := fun n ↦ c • W n) h.isStoppingTime_controlTime
    (ae_of_all _ fun ω t ↦ (h.eventually_lt_controlTime ω t).exists) (fun k ↦ ?_) ?_).symm
  · simp only [SimpleProcess.coe_smul, ← smul_sub, Measure.controlNormSq_smul]
    simpa using ENNReal.Tendsto.const_mul (a := ‖c‖ₑ ^ 2) (h.tendsto_controlNormSq k)
      (.inr (by simp))
  · filter_upwards [h.ae_tendsto_stochIntegral hX hX_rc] with ω hω t
    simp only [SimpleProcess.integral_smul_left, Pi.smul_apply]
    exact (hω t).const_smul c

/-- The stochastic integral of `-V` is the opposite of the stochastic integral of `V`. -/
theorem stochIntegral_neg (hV : B.IsStochIntegrable V X 𝓕 P) :
    B.stochIntegral (-V) X 𝓕 P ≡ᵐ[P] -B.stochIntegral V X 𝓕 P := by
  simpa only [neg_smul, one_smul] using hV.stochIntegral_smul hX hX_rc (-1)

/-- Additivity of the stochastic integral in the integrand, when one of the integrands is
`X`-integrable and the other is a predictable process whose paths are bounded on each interval
`[⊥, t]`. -/
theorem stochIntegral_add_of_bddAbove (hV₁ : B.IsStochIntegrable V₁ X 𝓕 P)
    (hV₂ : IsStronglyPredictable 𝓕 V₂) (h : ∀ ω t, BddAbove ((fun s ↦ ‖V₂ s ω‖) '' Iic t)) :
    B.stochIntegral (V₁ + V₂) X 𝓕 P ≡ᵐ[P]
      B.stochIntegral V₁ X 𝓕 P + B.stochIntegral V₂ X 𝓕 P :=
  let ⟨_, hA, h₁⟩ := hV₁
  hA.stochIntegral_add hX hX_rc h₁ (hV₂.isControlIntegrable_of_bddAbove h)

end IsStochIntegrable

/-- The stochastic integral of `V₁ - V₂` is the difference of the stochastic integrals, for
integrands which are integrable with respect to a common control process. -/
theorem IsControlProcess.stochIntegral_sub (hA : B.IsControlProcess X A 𝓕 P)
    (hV₁ : IsControlIntegrable 𝓕 A V₁) (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    B.stochIntegral (V₁ - V₂) X 𝓕 P ≡ᵐ[P]
      B.stochIntegral V₁ X 𝓕 P - B.stochIntegral V₂ X 𝓕 P := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (hA.stochIntegral_add hX hX_rc hV₁ hV₂.neg).trans <|
    .add .rfl ((hA.isStochIntegrable hV₂).stochIntegral_neg hX hX_rc)

end Characterization

end ContinuousLinearMap
