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
import TauCeti.Topology.Order.Cadlag.UniformLimit

/-!
# The stochastic integral against a process with a control process

Let `X : ι → Ω → F` be a process, `B : E →L[ℝ] F →L[ℝ] G` a continuous bilinear map and
`V : ι → Ω → E` a predictable process. We say that `V` is `X`-integrable if `X` has a control
process `A` such that `∫_{(⊥, t]} ‖V‖² dA < ∞` for all `t` and all `ω`. The stochastic integral
`∫ B(V, dX)` is then defined pointwise, as `limUnder atTop fun n ↦ (W n ●[B] X) t ω`, for a sequence
`W` of simple processes chosen once and for all which approximates `V` for the control seminorms of
one control process. Where the elementary integrals `(W n ●[B] X) t ω` do not converge, `limUnder`
is an arbitrary value. If `G` is complete and `X` has almost everywhere strongly measurable values
and almost surely right-continuous paths, then almost surely they converge at all times. If moreover
the measure is finite, then by `ContinuousLinearMap.IsApproxSeq.indist` the choices do not matter,
up to indistinguishability.

The definition makes sense for all processes, with the value `0` if `V` has no approximating
sequence, in particular if `V` is not `X`-integrable. The filtration need not be complete nor
right-continuous: if `G` is complete, then the integral against a strongly adapted process is
strongly adapted. If moreover the paths of `X` are almost surely right-continuous, then so are those
of the integral.

## Main definitions

* `ContinuousLinearMap.IsStochIntegrable B V X 𝓕 P`: `V` is integrable with respect to some control
  process of `X`.
* `ContinuousLinearMap.stochIntegral B V X 𝓕 P`: the stochastic integral `∫ B(V, dX)`.

## Main statements

* `ContinuousLinearMap.stochIntegral_eq_zero_or`: the stochastic integral is `0` if there is no
  approximating sequence, and otherwise it is the pointwise `limUnder` of the elementary integrals
  along one of them.
* `ContinuousLinearMap.IsApproxSeq.ae_tendsto_stochIntegral`: the elementary integrals along every
  approximating sequence, for every control process, converge almost surely to the stochastic
  integral.
* `ContinuousLinearMap.IsControlProcess.indist_stochIntegral_of_tendsto`: characterization of the
  stochastic integral by approximation at stopping times which exhaust the time axis.
* `ContinuousLinearMap.stochIntegral_bot`, `stochIntegral_const_right`: the integral vanishes at `⊥`
  and for an integrator constant in time.
* `ContinuousLinearMap.stochIntegral_eq_zero_of_not_exists_isControlProcess`: the integral against
  a process without a control process is `0`.
* `MeasureTheory.StronglyAdapted.stochIntegral`: if `G` is complete, then the integral against a
  strongly adapted process is strongly adapted.
* `ContinuousLinearMap.ae_isRightContinuous_stochIntegral`,
  `aestronglyMeasurable_stochIntegral`: the integral has almost surely right-continuous paths, and
  almost everywhere strongly measurable values, if the integrator does.
* `ContinuousLinearMap.ae_isCadlag_stochIntegral`,
  `ContinuousLinearMap.ae_continuous_stochIntegral`: the integral has almost surely càdlàg paths if
  the integrator does, and almost surely continuous paths if the integrator does. The measure need
  not be finite.
* `ContinuousLinearMap.IsStochIntegrable.ite_le`, `stoppedProcess_right`, `stopIndicator_right`,
  `smul_right`, `neg_right`, `add_right`, `sub_right`: integrability of the restriction of the
  integrand to the times before a stopping time, and with respect to stopped integrators, multiples,
  sums and differences.
* `ContinuousLinearMap.IsStochIntegrable.comp_of_intertwining`,
  `stochIntegral_comp_of_intertwining`: let `L : F →L[ℝ] F'` and `M : G →L[ℝ] G'` intertwine `B`
  and `B'`, and let `V` be `X`-integrable for `B`. Then `V` is `L ∘ X`-integrable for `B'`, and its
  integral is the image by `M` of the integral against `X`.
* `ContinuousLinearMap.IsControlProcess.stochIntegral_simpleProcess`: the stochastic integral
  extends the elementary integral.
* `MeasureTheory.IsStronglyPredictable.stochIntegral_congr_of_bot_lt`,
  `ProbabilityTheory.Indistinguishable.stochIntegral_congr`: the integral depends only on the
  integrand after `⊥` and on the increments of the integrator.
* `ContinuousLinearMap.IsControlProcess.stochIntegral_add`, `stochIntegral_sub`,
  `ContinuousLinearMap.stochIntegral_smul`, `stochIntegral_neg`: linearity in the integrand.
  Homogeneity holds for all integrands. For sums, the integrands are integrable with respect to a
  common control process; this is the case if one of them is `X`-integrable and the other is
  predictable, with every path bounded on each interval `[⊥, t]`
  (`IsStochIntegrable.stochIntegral_add_of_bddAbove`).

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1 and
  §26.1 to §26.3.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/Integral/Construction.lean` (the declarations `IsStochIntegrable` and
`stochIntegral`, and the first lemmas about them), `BrownianMotion/Integral/Properties.lean` (the
sections on the regularity and the characterization of the integral) and
`BrownianMotion/Integral/Jump.lean` (the statement of `ae_isCadlag_stochIntegral`), by Rémy Degenne.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X X' : ι → Ω → F} {A : ι → Ω → ℝ} {V V₁ V₂ : ι → Ω → E}

/-! ### Integrable processes -/

section Integrable

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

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

/-- A predictable process whose norm is at most the norm of an `X`-integrable process, except
possibly at `⊥`, is `X`-integrable. -/
theorem mono (hV₂ : B.IsStochIntegrable V₂ X 𝓕 P) (hV₁ : IsStronglyPredictable 𝓕 V₁)
    (h : ∀ ⦃t⦄, ⊥ < t → ∀ ω, ‖V₁ t ω‖ ≤ ‖V₂ t ω‖) : B.IsStochIntegrable V₁ X 𝓕 P :=
  let ⟨A, hA, h₂⟩ := hV₂
  ⟨A, hA, h₂.mono hV₁ h⟩

/-- A scalar multiple of an `X`-integrable process is `X`-integrable. -/
theorem smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hV : B.IsStochIntegrable V X 𝓕 P) (c : 𝕜) : B.IsStochIntegrable (c • V) X 𝓕 P :=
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

/-- The restriction of an `X`-integrable process to the times `t ≤ τ` is `X`-integrable, for every
stopping time `τ`. -/
theorem ite_le {τ : Ω → WithTop ι} (hV : B.IsStochIntegrable V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    B.IsStochIntegrable (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) X 𝓕 P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA, h.ite_le hτ⟩

/-! ### Integrability with respect to other integrators -/

/-- An `X`-integrable process is integrable with respect to `X` stopped at any random time. -/
theorem stoppedProcess_right (hV : B.IsStochIntegrable V X 𝓕 P) (τ : Ω → WithTop ι) :
    B.IsStochIntegrable V (stoppedProcess X τ) 𝓕 P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA.stoppedProcess τ, h⟩

/-- An `X`-integrable process is integrable with respect to `1_{τ > ⊥} X^τ`, for any random time
`τ`. -/
theorem stopIndicator_right (hV : B.IsStochIntegrable V X 𝓕 P) (τ : Ω → WithTop ι) :
    B.IsStochIntegrable V (stopIndicator τ X) 𝓕 P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA.stopIndicator τ, h⟩

/-- An `X`-integrable process is integrable with respect to every scalar multiple of `X`. -/
theorem smul_right (hV : B.IsStochIntegrable V X 𝓕 P) (c : ℝ) :
    B.IsStochIntegrable V (c • X) 𝓕 P :=
  let ⟨_, hA, h⟩ := hV
  ⟨_, hA.smul c, h.const_mul_control (abs_nonneg c)⟩

/-- An `X`-integrable process is integrable with respect to `-X`. -/
theorem neg_right (hV : B.IsStochIntegrable V X 𝓕 P) : B.IsStochIntegrable V (-X) 𝓕 P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA.neg, h⟩

/-- A process which is integrable with respect to `X` and to `X'` is integrable with respect to
`X + X'`, if `X` has almost everywhere strongly measurable values and almost surely right-continuous
paths. -/
theorem add_right [CompactIccSpace ι] (hVX : B.IsStochIntegrable V X 𝓕 P)
    (hVX' : B.IsStochIntegrable V X' 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) : B.IsStochIntegrable V (X + X') 𝓕 P :=
  let ⟨_, hA₁, h₁⟩ := hVX
  let ⟨_, hA₂, h₂⟩ := hVX'
  ⟨_, hA₁.add hX_rc hX hA₂, (h₁.add_control h₂ hA₁.monotone hA₁.isRightContinuous
    hA₂.monotone hA₂.isRightContinuous).const_mul_control zero_le_two⟩

/-- A process which is integrable with respect to `X` and to `X'` is integrable with respect to
`X - X'`, if `X` has almost everywhere strongly measurable values and almost surely right-continuous
paths. -/
theorem sub_right [CompactIccSpace ι] (hVX : B.IsStochIntegrable V X 𝓕 P)
    (hVX' : B.IsStochIntegrable V X' 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) : B.IsStochIntegrable V (X - X') 𝓕 P := by
  simpa only [sub_eq_add_neg] using hVX.add_right hVX'.neg_right hX hX_rc

/-- Let `L : F →L[ℝ] F'` and `M : G →L[ℝ] G'` intertwine `B` and `B'`. A process which is
`X`-integrable for `B` is `L ∘ X`-integrable for `B'`. -/
theorem comp_of_intertwining {F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {B' : E →L[ℝ] F' →L[ℝ] G'}
    (hV : B.IsStochIntegrable V X 𝓕 P) (L : F →L[ℝ] F') (M : G →L[ℝ] G')
    (h : ∀ e x, B' e (L x) = M (B e x)) :
    B'.IsStochIntegrable V (fun t ω ↦ L (X t ω)) 𝓕 P :=
  let ⟨_, hA, hVA⟩ := hV
  ⟨_, hA.comp_of_intertwining L M le_rfl h, hVA.const_mul_control (norm_nonneg M)⟩

end IsStochIntegrable

end Integrable

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}
  {W : ℕ → SimpleProcess E 𝓕} {Y : ι → Ω → G}

/-- A process with an approximating sequence is `X`-integrable. -/
theorem IsApproxSeq.isStochIntegrable (h : B.IsApproxSeq X A V W P) :
    B.IsStochIntegrable V X 𝓕 P := ⟨A, h.isControlProcess, h.toIsControlIntegrable⟩

/-- For a finite measure, an `X`-integrable process has an approximating sequence, for some control
process of `X`. -/
theorem IsStochIntegrable.exists_isApproxSeq [IsFiniteMeasure P]
    (hV : B.IsStochIntegrable V X 𝓕 P) :
    ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P :=
  let ⟨A, hA, h⟩ := hV
  ⟨A, hA.exists_isApproxSeq h⟩

/-! ### Definition of the integral -/

open scoped Classical in
/-- The **stochastic integral** `∫ B(V, dX)` of a process `V` against a process `X`, for a
continuous bilinear map `B`. If `V` has an approximating sequence `W` of simple processes, for some
control process of `X`, then its value at `t` and `ω` is `limUnder atTop fun n ↦ (W n ●[B] X) t ω`
for a sequence `W` chosen once and for all. This is an arbitrary value if the elementary integrals
do not converge at `t` and `ω`; see `IsApproxSeq.ae_tendsto_stochIntegral` for their almost sure
convergence. If `V` has no approximating sequence, then the stochastic integral is `0`. -/
noncomputable def stochIntegral (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : ι → Ω → G :=
  if h : ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P then
    fun t ω ↦ limUnder atTop fun n ↦ (h.choose_spec.choose n ●[B] X) t ω
  else 0

/-- **Characterization of the chosen version of the stochastic integral**, without assumptions.
Either `V` has no approximating sequence and the stochastic integral is `0`, or it is the pointwise
`limUnder` of the elementary integrals along some approximating sequence. The value of `limUnder` is
arbitrary where the elementary integrals do not converge. -/
theorem stochIntegral_eq_zero_or (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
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

/-- If `X` has no control process, then the stochastic integral against `X` is `0`. -/
theorem stochIntegral_eq_zero_of_not_exists_isControlProcess
    (h : ¬ ∃ A : ι → Ω → ℝ, B.IsControlProcess X A 𝓕 P) (V : ι → Ω → E) :
    B.stochIntegral V X 𝓕 P = 0 :=
  stochIntegral_of_not_isStochIntegrable fun hV ↦
    let ⟨A, hA, _⟩ := hV
    h ⟨A, hA⟩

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

/-- The stochastic integral depends only on the increments of the integrator: if `X - X_⊥` and
`X' - X'_⊥` are indistinguishable, then so are the integrals against `X` and `X'`. No regularity of
the integrators, completeness or finiteness of the measure is required. -/
theorem _root_.ProbabilityTheory.Indistinguishable.stochIntegral_congr
    (h : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ X' t ω - X' ⊥ ω) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] B.stochIntegral V X' 𝓕 P := by
  -- `X` and `X'` have the same approximating sequences, so the same sequence is chosen for both
  have h_iff (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕) :
      B.IsApproxSeq X A V W P ↔ B.IsApproxSeq X' A V W P :=
    ⟨fun hW ↦ ⟨hW.toIsControlIntegrable, hW.isControlProcess.congr h, hW.exists_controlNormSq_le⟩,
      fun hW ↦ ⟨hW.toIsControlIntegrable, hW.isControlProcess.congr h.symm,
        hW.exists_controlNormSq_le⟩⟩
  have h_ex := exists_congr fun A ↦ exists_congr (h_iff A)
  by_cases hs : ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), B.IsApproxSeq X A V W P
  · have hs' := h_ex.1 hs
    have h_A : hs.choose = hs'.choose := by
      congr! 1
      exact funext fun A ↦ propext (exists_congr (h_iff A))
    have h_seq : hs.choose_spec.choose = hs'.choose_spec.choose := by
      congr! 1
      rw [h_A]
      exact funext fun W ↦ propext (h_iff _ W)
    rw [stochIntegral, stochIntegral, dite_eq_left hs, dite_eq_left hs', ← h_seq]
    filter_upwards [h] with ω hω t
    simp only [(hs.choose_spec.choose _).integral_apply_eq_of_sub_bot (t := t) fun s _ ↦ hω s]
  · rw [stochIntegral, stochIntegral, dite_eq_right hs, dite_eq_right (mt h_ex.2 hs)]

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

/-- If `G` is complete, then the stochastic integral against a strongly adapted process is strongly
adapted. The filtration need not be complete. -/
theorem _root_.MeasureTheory.StronglyAdapted.stochIntegral [CompleteSpace G]
    (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (B.stochIntegral V X 𝓕 P) := by
  intro t
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, -, h⟩
  · rw [h]
    exact stronglyMeasurable_zero
  · rw [h]
    let : MeasurableSpace Ω := 𝓕 t
    exact .limUnder fun n ↦ (W n).stronglyAdapted_integral hX t

/-- The values of the stochastic integral are almost everywhere strongly measurable, if those of `X`
are. -/
theorem aestronglyMeasurable_stochIntegral [CompleteSpace G]
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (t : ι) :
    AEStronglyMeasurable (B.stochIntegral V X 𝓕 P t) P := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, -, h⟩
  · rw [h]
    exact aestronglyMeasurable_zero
  · have hW (n : ℕ) := (W n).aestronglyMeasurable_integral (B := B) hX t
    refine ⟨fun ω ↦ limUnder atTop fun n ↦ (hW n).mk _ ω,
      .limUnder fun n ↦ (hW n).stronglyMeasurable_mk, ?_⟩
    filter_upwards [ae_all_iff.2 fun n ↦ (hW n).ae_eq_mk] with ω hω
    simp only [h, hω]

/-! ### Regularity of the paths -/

/-- The stochastic integral has almost surely right-continuous paths, if `X` does and has almost
everywhere strongly measurable values. -/
theorem ae_isRightContinuous_stochIntegral [CompleteSpace G]
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂P, IsRightContinuous (B.stochIntegral V X 𝓕 P · ω) := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, hW, h⟩
  · rw [h]
    exact ae_of_all _ fun _ ↦ IsRightContinuous.const
  rw [h]
  have h_rc (k : ℕ) := SimpleProcess.ae_continuousWithinAt_Ioi_of_tendstoUniformlyOn_integral hX_rc
    (Y := fun t ω ↦ limUnder atTop fun n ↦ (W n ●[B] X) t ω)
    (ae_all_iff.1 (hW.ae_tendstoUniformlyOn hX hX_rc) k)
  filter_upwards [ae_all_iff.2 h_rc] with ω hω t
  obtain ⟨k, hk⟩ := (hW.eventually_lt_controlTime ω t).exists
  exact hω k t (mem_nhdsWithin_of_mem_nhds
    ((isOpen_Iio.preimage WithTop.continuous_coe).mem_nhds hk))

/-- The stochastic integral against a process with almost surely càdlàg paths has almost surely
càdlàg paths. The integrand need not be `X`-integrable, and the measure need not be finite. -/
theorem ae_isCadlag_stochIntegral [CompleteSpace G] (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_cadlag : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, IsCadlag (B.stochIntegral V X 𝓕 P · ω) := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, hW, h⟩
  · rw [h]
    exact ae_of_all _ fun _ ↦ continuous_const.isCadlag
  rw [h]
  filter_upwards [hW.ae_tendstoLocallyUniformly hX
    (hX_cadlag.mono fun _ hω ↦ hω.isRightContinuous), hX_cadlag] with ω h_lim hω
  exact h_lim.isCadlag (.of_forall fun n ↦ (W n).isCadlag_integral hω)

/-- The stochastic integral against a process with almost surely continuous paths has almost surely
continuous paths. The integrand need not be `X`-integrable, and the measure need not be finite. -/
theorem ae_continuous_stochIntegral [CompleteSpace G] (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, Continuous (B.stochIntegral V X 𝓕 P · ω) := by
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h⟩ | ⟨A, W, hW, h⟩
  · rw [h]
    exact ae_of_all _ fun _ ↦ continuous_const
  rw [h]
  filter_upwards [hW.ae_tendstoLocallyUniformly hX
    (hX_cont.mono fun _ hω ↦ hω.isCadlag.isRightContinuous), hX_cont] with ω h_lim hω
  exact h_lim.continuous (.of_forall fun n ↦ (W n).continuous_integral hω)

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
    (fun p ↦ (hρ p.1).min (hU.isStoppingTime_controlTime p.2)) ?_
    (hV.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)
    (fun p ↦ ?_) (fun p ↦ ?_) hY (hU.ae_tendsto_stochIntegral hX hX_rc)
  · filter_upwards [hρ_lt] with ω hω t
    obtain ⟨k, hk⟩ := hω t
    obtain ⟨j, hj⟩ := (hU.eventually_lt_controlTime ω t).exists
    exact ⟨(k, j), lt_min hk hj⟩
  · exact Tendsto.controlNormSq_of_le (hW p.1) (ae_of_all _ fun ω ↦ min_le_left _ _)
  · exact Tendsto.controlNormSq_of_le (hU.tendsto_controlNormSq p.2)
      (ae_of_all _ fun ω ↦ min_le_right _ _)

/-- **The stochastic integral commutes with intertwining linear maps of the integrator.** Let
`L : F →L[ℝ] F'` and `M : G →L[ℝ] G'` intertwine `B` and `B'`, and let `V` be `X`-integrable for
`B`. Then `∫ B'(V, d(L ∘ X))` is `M (∫ B(V, dX))`, up to indistinguishability. -/
theorem IsStochIntegrable.stochIntegral_comp_of_intertwining {F' G' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [CompleteSpace G'] {B' : E →L[ℝ] F' →L[ℝ] G'} (hV : B.IsStochIntegrable V X 𝓕 P)
    (L : F →L[ℝ] F')
    (M : G →L[ℝ] G') (h : ∀ e x, B' e (L x) = M (B e x)) :
    B'.stochIntegral V (fun t ω ↦ L (X t ω)) 𝓕 P ≡ᵐ[P]
      fun t ω ↦ M (B.stochIntegral V X 𝓕 P t ω) := by
  obtain ⟨A, hA, hVA⟩ := isStochIntegrable_iff.1 hV
  -- a common control process of `X` and of `L ∘ X`
  have hA₁ := hA.const_mul (le_max_left 1 ‖M‖)
  have hA₂ := hA.comp_of_intertwining L M (le_max_right 1 ‖M‖) h
  obtain ⟨W, hW⟩ := hA₁.exists_isApproxSeq
    (hVA.const_mul_control (zero_le_one.trans (le_max_left 1 ‖M‖)))
  have hW' : B'.IsApproxSeq (fun t ω ↦ L (X t ω)) (fun t ω ↦ max 1 ‖M‖ * A t ω) V W P :=
    ⟨hW.toIsControlIntegrable, hA₂, hW.exists_controlNormSq_le⟩
  have h_simple (n : ℕ) (t : ι) (ω : Ω) :
      (W n ●[B'] fun t ω ↦ L (X t ω)) t ω = M ((W n ●[B] X) t ω) := by
    simp only [SimpleProcess.integral_apply, map_sum, ← map_sub, h]
  filter_upwards [hW.ae_tendsto_stochIntegral hX hX_rc,
    hW'.ae_tendsto_stochIntegral (fun t ↦ L.continuous.comp_aestronglyMeasurable (hX t))
      (hX_rc.mono fun _ hω ↦ hω.continuous_comp L.continuous)] with ω h₁ h₂ t
  exact tendsto_nhds_unique (h₂ t)
    (((M.continuous.tendsto _).comp (h₁ t)).congr fun n ↦ (h_simple n t ω).symm)

omit [IsFiniteMeasure P] in
/-- **The stochastic integral extends the elementary integral**: for a simple process `U`, the
integral `∫ B(U, dX)` is indistinguishable from `U ●[B] X`. The measure need not be finite. -/
theorem IsControlProcess.stochIntegral_simpleProcess (hA : B.IsControlProcess X A 𝓕 P)
    (U : SimpleProcess E 𝓕) : B.stochIntegral U X 𝓕 P ≡ᵐ[P] (U ●[B] X) := by
  rcases stochIntegral_eq_zero_or B U X 𝓕 P with ⟨h, -⟩ | ⟨A', W, hW, h⟩
  · exact absurd ⟨A, _, U.isApproxSeq_const hA⟩ h
  rw [h]
  -- the constant sequence is compared with the chosen one for the same control process `A'`
  exact hW.indist_of_le hX hX_rc (U.isApproxSeq_const hW.isControlProcess)
    (ae_of_all _ fun _ _ ↦ le_rfl) (ae_of_all _ fun _ ↦ le_rfl) (hW.ae_tendsto hX hX_rc)
    (ae_of_all _ fun _ _ ↦ tendsto_const_nhds)

/-! ### Dependence on the integrand -/

/-- The value of the integrand at `⊥` plays no role: two predictable processes which are equal after
`⊥` have the same stochastic integral. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.stochIntegral_congr_of_bot_lt
    (hV₁ : IsStronglyPredictable 𝓕 V₁) (hV₂ : IsStronglyPredictable 𝓕 V₂)
    (h : ∀ ⦃t⦄, ⊥ < t → ∀ ω, V₁ t ω = V₂ t ω) :
    B.stochIntegral V₁ X 𝓕 P ≡ᵐ[P] B.stochIntegral V₂ X 𝓕 P := by
  by_cases hV : B.IsStochIntegrable V₁ X 𝓕 P
  · obtain ⟨A, W, hW⟩ := hV.exists_isApproxSeq
    refine hW.isControlProcess.indist_stochIntegral_of_tendsto hX hX_rc
      (hW.toIsControlIntegrable.mono hV₂ fun t ht ω ↦ (congrArg _ (h ht ω)).ge)
      hW.isStoppingTime_controlTime
      (ae_of_all _ fun ω t ↦ (hW.eventually_lt_controlTime ω t).exists) (W := W) (fun k ↦ ?_)
      (hW.ae_tendsto_stochIntegral hX hX_rc)
    refine (hW.tendsto_controlNormSq k).congr fun n ↦ Measure.controlNormSq_congr_eNorm <|
      ae_of_all _ fun ω t ht _ ↦ ?_
    simp only [Pi.sub_apply, h ht ω]
  · have hV' : ¬ B.IsStochIntegrable V₂ X 𝓕 P := fun h' ↦
      hV (h'.mono hV₁ fun t ht ω ↦ (congrArg _ (h ht ω)).le)
    rw [stochIntegral_of_not_isStochIntegrable hV, stochIntegral_of_not_isStochIntegrable hV']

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
    have h_meas {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V) (U : SimpleProcess E 𝓕) :
        Measurable fun p : ι × Ω ↦ ‖(⇑U - V) p.1 p.2‖ₑ :=
      ((U.isStronglyPredictable.sub hV).stronglyMeasurable_uncurry.mono
        𝓕.predictable_le_prod).eNorm
    exact P.tendsto_controlNormSq_add hA.measurable_stieltjesMeasureOfMono (hρ k).measurable'
      (fun n ↦ h_meas hV₁.isStronglyPredictable (W₁ n))
      (fun n ↦ h_meas hV₂.isStronglyPredictable (W₂ n))
      (Tendsto.controlNormSq_of_le (h₁.tendsto_controlNormSq k)
        (ae_of_all _ fun ω ↦ min_le_left _ _))
      (Tendsto.controlNormSq_of_le (h₂.tendsto_controlNormSq k)
        (ae_of_all _ fun ω ↦ min_le_right _ _))
  · filter_upwards [h₁.ae_tendsto_stochIntegral hX hX_rc, h₂.ae_tendsto_stochIntegral hX hX_rc]
      with ω hω₁ hω₂ t
    simp only [SimpleProcess.integral_add_left, Pi.add_apply]
    exact (hω₁ t).add (hω₂ t)

/-- **Homogeneity of the stochastic integral** in the integrand. No integrability is required. -/
theorem stochIntegral_smul (c : ℝ) (V : ι → Ω → E) :
    B.stochIntegral (c • V) X 𝓕 P ≡ᵐ[P] c • B.stochIntegral V X 𝓕 P := by
  have key {U : ι → Ω → E} (hU : B.IsStochIntegrable U X 𝓕 P) (a : ℝ) :
      B.stochIntegral (a • U) X 𝓕 P ≡ᵐ[P] a • B.stochIntegral U X 𝓕 P := by
    obtain ⟨A, W, h⟩ := hU.exists_isApproxSeq
    refine (h.isControlProcess.indist_stochIntegral_of_tendsto hX hX_rc
      (h.toIsControlIntegrable.smul a) (W := fun n ↦ a • W n) h.isStoppingTime_controlTime
      (ae_of_all _ fun ω t ↦ (h.eventually_lt_controlTime ω t).exists) (fun k ↦ ?_) ?_).symm
    · simp only [SimpleProcess.coe_smul, ← smul_sub, Measure.controlNormSq_smul]
      simpa using ENNReal.Tendsto.const_mul (a := ‖a‖ₑ ^ 2) (h.tendsto_controlNormSq k)
        (.inr (by simp))
    · filter_upwards [h.ae_tendsto_stochIntegral hX hX_rc] with ω hω t
      simp only [SimpleProcess.integral_smul_left, Pi.smul_apply]
      exact (hω t).const_smul a
  by_cases hV : B.IsStochIntegrable V X 𝓕 P
  · exact key hV c
  rw [stochIntegral_of_not_isStochIntegrable hV, smul_zero]
  by_cases hcV : B.IsStochIntegrable (c • V) X 𝓕 P
  · -- then `c = 0`, and the integral of the zero process vanishes
    obtain rfl : c = 0 := by
      by_contra hc
      exact hV (by simpa only [inv_smul_smul₀ hc] using hcV.smul c⁻¹)
    simpa only [zero_smul] using key hcV 0
  · rw [stochIntegral_of_not_isStochIntegrable hcV]

/-- The stochastic integral of `-V` is the opposite of the stochastic integral of `V`. No
integrability is required. -/
theorem stochIntegral_neg (V : ι → Ω → E) :
    B.stochIntegral (-V) X 𝓕 P ≡ᵐ[P] -B.stochIntegral V X 𝓕 P := by
  simpa only [neg_smul, one_smul] using stochIntegral_smul (B := B) (𝓕 := 𝓕) hX hX_rc (-1) V

/-- Additivity of the stochastic integral in the integrand, when one of the integrands is
`X`-integrable and the other is a predictable process whose paths are bounded on each interval
`[⊥, t]`. -/
theorem IsStochIntegrable.stochIntegral_add_of_bddAbove (hV₁ : B.IsStochIntegrable V₁ X 𝓕 P)
    (hV₂ : IsStronglyPredictable 𝓕 V₂) (h : ∀ ω t, BddAbove ((fun s ↦ ‖V₂ s ω‖) '' Iic t)) :
    B.stochIntegral (V₁ + V₂) X 𝓕 P ≡ᵐ[P]
      B.stochIntegral V₁ X 𝓕 P + B.stochIntegral V₂ X 𝓕 P :=
  let ⟨_, hA, h₁⟩ := hV₁
  hA.stochIntegral_add hX hX_rc h₁ (hV₂.isControlIntegrable_of_bddAbove h)

/-- The stochastic integral of `V₁ - V₂` is the difference of the stochastic integrals, for
integrands which are integrable with respect to a common control process. -/
theorem IsControlProcess.stochIntegral_sub (hA : B.IsControlProcess X A 𝓕 P)
    (hV₁ : IsControlIntegrable 𝓕 A V₁) (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    B.stochIntegral (V₁ - V₂) X 𝓕 P ≡ᵐ[P]
      B.stochIntegral V₁ X 𝓕 P - B.stochIntegral V₂ X 𝓕 P := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (hA.stochIntegral_add hX hX_rc hV₁ hV₂.neg).trans <|
    .add .rfl (stochIntegral_neg hX hX_rc V₂)

end Characterization

end ContinuousLinearMap
