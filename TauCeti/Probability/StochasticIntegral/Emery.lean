/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TendstoUcp
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrator
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Cauchy
import TauCeti.Probability.Process.SimpleProcess.Stieltjes

/-!
# The Émery topology

A sequence of processes `Y n` converges to `Z` in the Émery topology if `Y n ⊥` converges to `Z ⊥`
in probability and the integrals `∫ K d(Y n - Z)` of the predictable real processes `K` with
`|K| ≤ 1` converge to `0` uniformly on compacts in probability, uniformly in `K`. This is stronger
than the convergence of `Y n` to `Z` uniformly on compacts in probability, and it makes the
stochastic integral continuous in the integrator.

The integrals are those of `ContinuousLinearMap.stochIntegral` for the scalar multiplication
`ContinuousLinearMap.lsmul ℝ ℝ`, which are meaningful against processes with a control process. The
definitions make sense for all processes, and are unaffected by replacing the processes by
indistinguishable ones. An integral which is not defined has the value `0`, however. So the theorems
which compare integrals with each other or with the processes assume that the integrated processes,
which are the differences `Y n - Z` or `Y n - Y m`, are controlled integrators
(`ContinuousLinearMap.IsControlledIntegrator`). By
`ContinuousLinearMap.IsControlledIntegrator.sub`, this is the case if the processes themselves are.

Then the predictable processes `K` can be replaced by the simple processes bounded by `1`, for which
the integral is a finite sum (`MeasureTheory.Filtration.tendstoEmery_iff_integralTail`). The
properties of the topology follow from algebraic identities for finite sums: linearity in the
integrator, compatibility with stopping, and compatibility with continuous linear maps.

## Main definitions

* `MeasureTheory.Filtration.TendstoEmery 𝓕 P Y Z`: the sequence `Y` converges to `Z` in the Émery
  topology.
* `MeasureTheory.Filtration.CauchyEmery 𝓕 P Y`: the sequence `Y` is Cauchy in the Émery topology.

## Main statements

* `MeasureTheory.Filtration.tendstoEmery_iff_integralTail`, `cauchyEmery_iff_integralTail`: the two
  notions can be tested on simple processes.
* `MeasureTheory.Filtration.TendstoEmery.tendstoUcp`: convergence in the Émery topology implies
  convergence uniformly on compacts in probability. Hence limits are unique
  (`MeasureTheory.Filtration.TendstoEmery.indist`).
* `MeasureTheory.Filtration.TendstoEmery.cauchyEmery`: a convergent sequence is Cauchy.
* `MeasureTheory.Filtration.TendstoEmery.add`, `neg`, `sub`, `const_smul`,
  `continuousLinearMap_comp`, `stoppedProcess`: operations which preserve the convergence.
* `MeasureTheory.Filtration.TendstoEmery.of_stoppedProcess`: the convergence can be checked on
  processes stopped at random times `σ k` with `P (σ k ≤ T) → 0`.
* `ProbabilityTheory.IsPreLocalizingSequence.tendstoEmery_of_stoppedProcess`: for a finite measure,
  the convergence is local.
* `MeasureTheory.Filtration.CauchyEmery.tendsto_measure_iSup_sub`: the increments `Y n - Y n ⊥` of a
  Cauchy sequence are Cauchy uniformly on compacts in probability.
* `MeasureTheory.Filtration.tendstoEmery_of_tendstoInMeasure_variationProcess`: if the differences
  `Y n - Z` have almost everywhere strongly measurable values and almost surely right-continuous
  paths of bounded variation on every `[⊥, T]`, `Y n ⊥` converges to `Z ⊥` in probability, and for
  every `T` the variation of `Y n - Z` on `[⊥, T]` converges to `0` in probability, then `Y n`
  converges to `Z`. No control process is assumed.

## References

* M. Émery, *Une topologie sur l'espace des semimartingales*, Séminaire de Probabilités XIII,
  Lecture Notes in Mathematics 721, Springer, 1979, 260–280.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Springer, 2003,
  Section III.6.

## Provenance

The definitions follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `BrownianMotion/SemimartingaleIntegral/Emery.lean`. That file proves the corresponding
statements for semimartingales from properties of the stochastic integral of predictable processes.
The reduction to simple processes and the proofs here were written for this file.
-/

public section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace MeasureTheory.Filtration

variable {ι Ω G G' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {Y Y' : ℕ → ι → Ω → G} {Z Z' : ι → Ω → G}

/-- The processes `Y n` converge to `Z` in the **Émery topology**: `Y n ⊥ → Z ⊥` in probability and,
for every `T` and `ε > 0`, `sup_K P (ε ≤ sup_{t ≤ T} ‖(∫ K d(Y n - Z))_t‖) → 0`, where the supremum
runs over the predictable real processes `K` with `|K| ≤ 1`. -/
def TendstoEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G) (Z : ι → Ω → G) : Prop :=
  TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥) ∧
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun n ↦ ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
      P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K (Y n - Z) 𝓕 P t ω‖ₑ}) atTop (𝓝 0)

/-- The processes `Y n` form a **Cauchy sequence in the Émery topology**: the differences
`Y n - Y m` satisfy the conditions of `MeasureTheory.Filtration.TendstoEmery` with limit `0` as
`(n, m) → ∞`. Only the differences are integrated. -/
def CauchyEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G) : Prop :=
  (∀ ε : ℝ≥0∞, 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)}) atTop (𝓝 0)) ∧
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦
      ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
        P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K (Y p.1 - Y p.2) 𝓕 P t ω‖ₑ})
      atTop (𝓝 0)

/-- Characterization of the convergence in the Émery topology, by definition. -/
theorem tendstoEmery_iff : TendstoEmery 𝓕 P Y Z ↔
    TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥) ∧ ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun n ↦
        ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
          P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K (Y n - Z) 𝓕 P t ω‖ₑ})
        atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of the Cauchy sequences in the Émery topology, by definition. -/
theorem cauchyEmery_iff : CauchyEmery 𝓕 P Y ↔
    (∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)}) atTop (𝓝 0)) ∧
    ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦
        ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
          P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K (Y p.1 - Y p.2) 𝓕 P t ω‖ₑ})
        atTop (𝓝 0) :=
  Iff.rfl

/-- A constant sequence of processes converges in the Émery topology. -/
theorem tendstoEmery_const (Z : ι → Ω → G) : TendstoEmery 𝓕 P (fun _ ↦ Z) Z := by
  refine ⟨tendstoInMeasure_const _, fun T ε hε ↦ ?_⟩
  have h_zero (K : ι → Ω → ℝ) : (lsmul ℝ ℝ).stochIntegral K (0 : ι → Ω → G) 𝓕 P = 0 :=
    stochIntegral_const_right _ K 0 𝓕 P
  simp [h_zero, hε.ne']

/-- The suprema in the definitions of the Émery topology are unchanged when the integrator is
replaced by an indistinguishable one. -/
private theorem iSup_measure_le_iSup_eNorm_stochIntegral_congr {X X' : ι → Ω → G}
    (h : X ≡ᵐ[P] X') (T : ι) (ε : ℝ≥0∞) :
    (⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
        P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X 𝓕 P t ω‖ₑ}) =
      ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
        P {ω | ε ≤ ⨆ t ≤ T, ‖(lsmul ℝ ℝ).stochIntegral K X' 𝓕 P t ω‖ₑ} := by
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ measure_congr ?_
  have h_int : (lsmul ℝ ℝ).stochIntegral K X 𝓕 P ≡ᵐ[P] (lsmul ℝ ℝ).stochIntegral K X' 𝓕 P :=
    stochIntegral_congr <| h.mono fun _ hω t ↦ by simp only [hω]
  filter_upwards [h_int] with ω hω
  simp only [hω]

namespace TendstoEmery

/-- Convergence in the Émery topology implies the convergence of the initial values in
probability. -/
theorem tendstoInMeasure_bot (h : TendstoEmery 𝓕 P Y Z) :
    TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥) :=
  h.1

/-- Every sequence of indices tending to infinity, in particular every subsequence, preserves the
convergence in the Émery topology. -/
protected theorem comp (h : TendstoEmery 𝓕 P Y Z) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoEmery 𝓕 P (fun n ↦ Y (φ n)) Z :=
  ⟨h.1.comp hφ, fun T ε hε ↦ (h.2 T ε hε).comp hφ⟩

/-- A limit in the Émery topology of processes vanishing almost surely at the time `⊥` vanishes
almost surely at the time `⊥`. -/
theorem ae_bot_eq_zero (h : TendstoEmery 𝓕 P Y Z) (hY : ∀ n, Y n ⊥ =ᵐ[P] 0) : Z ⊥ =ᵐ[P] 0 :=
  tendstoInMeasure_ae_unique (h.1.congr_left hY) (tendstoInMeasure_const _)

/-- Convergence in the Émery topology is unaffected by replacing the processes by indistinguishable
ones. -/
theorem congr_ae (h : TendstoEmery 𝓕 P Y Z) (hYY' : ∀ n, Y n ≡ᵐ[P] Y' n) (hZZ' : Z ≡ᵐ[P] Z') :
    TendstoEmery 𝓕 P Y' Z' := by
  have h_eq (n : ℕ) : Y n - Z ≡ᵐ[P] Y' n - Z' := by
    filter_upwards [hYY' n, hZZ'] with ω h₁ h₂ t
    simp only [Pi.sub_apply, h₁ t, h₂ t]
  exact ⟨h.1.congr (fun n ↦ (hYY' n).mono fun _ hω ↦ hω ⊥) (hZZ'.mono fun _ hω ↦ hω ⊥),
    fun T ε hε ↦ (h.2 T ε hε).congr fun n ↦
      iSup_measure_le_iSup_eNorm_stochIntegral_congr (h_eq n) T ε⟩

end TendstoEmery

/-- Every sequence of indices tending to infinity, in particular every subsequence, of a Cauchy
sequence in the Émery topology is Cauchy. -/
protected theorem CauchyEmery.comp (h : CauchyEmery 𝓕 P Y) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : CauchyEmery 𝓕 P (fun n ↦ Y (φ n)) := by
  have hφ₂ : Tendsto (fun p : ℕ × ℕ ↦ (φ p.1, φ p.2)) atTop atTop := by
    simpa only [prod_atTop_atTop_eq, Prod.map_def] using hφ.prodMap hφ
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · simpa only [Function.comp_def] using (h.1 ε hε).comp hφ₂
  · simpa only [Function.comp_def] using (h.2 T ε hε).comp hφ₂

/-- Being Cauchy in the Émery topology is unaffected by replacing the processes by indistinguishable
ones. -/
theorem CauchyEmery.congr_ae (h : CauchyEmery 𝓕 P Y) (hYY' : ∀ n, Y n ≡ᵐ[P] Y' n) :
    CauchyEmery 𝓕 P Y' := by
  have h_eq (n m : ℕ) : Y n - Y m ≡ᵐ[P] Y' n - Y' m := by
    filter_upwards [hYY' n, hYY' m] with ω h₁ h₂ t
    simp only [Pi.sub_apply, h₁ t, h₂ t]
  refine ⟨fun ε hε ↦ (h.1 ε hε).congr fun p ↦ measure_congr ?_,
    fun T ε hε ↦ (h.2 T ε hε).congr fun p ↦
      iSup_measure_le_iSup_eNorm_stochIntegral_congr (h_eq p.1 p.2) T ε⟩
  filter_upwards [hYY' p.1, hYY' p.2] with ω h₁ h₂
  simp only [h₁ ⊥, h₂ ⊥]

/-! ### Reduction to simple processes -/

section Simple

variable [CompleteSpace G] [CompleteSpace G']

/-- **The Émery topology is determined by the simple processes.** If the differences `Y n - Z` are
controlled integrators, then `Y n → Z` in the Émery topology if and only if `Y n ⊥ → Z ⊥` in
probability and, for every `T` and `ε > 0`, `P (ε < sup_{t ≤ T} ‖(K ● (Y n - Z)) t‖) → 0` uniformly
over the simple processes `K` with `|K| ≤ 1`. -/
theorem tendstoEmery_iff_integralTail
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) :
    TendstoEmery 𝓕 P Y Z ↔ TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥) ∧
      ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
        Tendsto (fun n ↦ (lsmul ℝ ℝ).integralTail (Y n - Z) 𝓕 P 1 T ε) atTop (𝓝 0) :=
  and_congr_right fun _ ↦ forall_congr' fun T ↦ by
    simpa only [Real.norm_eq_abs] using
      IsControlledIntegrator.tendsto_iSup_measure_le_iSup_eNorm_stochIntegral_iff hYZ 1 T

/-- If the differences `Y n - Y m` are controlled integrators, then the Cauchy property in the Émery
topology can be tested on the simple processes `K` with `|K| ≤ 1`. -/
theorem cauchyEmery_iff_integralTail
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P) :
    CauchyEmery 𝓕 P Y ↔
      (∀ ε : ℝ≥0∞, 0 < ε →
        Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)}) atTop (𝓝 0)) ∧
      ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
        Tendsto (fun p : ℕ × ℕ ↦ (lsmul ℝ ℝ).integralTail (Y p.1 - Y p.2) 𝓕 P 1 T ε)
          atTop (𝓝 0) :=
  and_congr_right fun _ ↦ forall_congr' fun T ↦ by
    simpa only [Real.norm_eq_abs] using
      IsControlledIntegrator.tendsto_iSup_measure_le_iSup_eNorm_stochIntegral_iff
        (fun p : ℕ × ℕ ↦ hY p.1 p.2) 1 T

namespace TendstoEmery

/-- **Comparison with ucp.** Convergence in the Émery topology implies convergence uniformly on
compacts in probability. -/
theorem tendstoUcp (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) : TendstoUcp P Y Z := by
  rw [tendstoEmery_iff_integralTail hYZ] at h
  -- the path is the sum of its initial value and of its increments from `⊥`
  have h_bot : TendstoUcp P (fun n (_ : ι) ↦ Y n ⊥) (fun _ ↦ Z ⊥) := by
    refine tendstoUcp_iff.2 fun T ε hε ↦ ?_
    have h_sup (n : ℕ) (ω : Ω) :
        (⨆ t ≤ T, ‖Y n ⊥ ω - Z ⊥ ω‖ₑ) = edist (Y n ⊥ ω) (Z ⊥ ω) := by
      rw [eDist_eq_eNorm_sub]
      exact biSup_const (s := Iic T) nonempty_Iic
    simpa only [h_sup] using h.1 ε hε
  have h_inc : TendstoUcp P (fun n t ω ↦ Y n t ω - Y n ⊥ ω) (fun t ω ↦ Z t ω - Z ⊥ ω) :=
    tendstoUcp_iff.2 fun T ε hε ↦ by
      simpa only [Pi.sub_apply, sub_sub_sub_comm] using
        tendsto_measure_le_iSup_eNorm_sub_bot (X := fun n ↦ Y n - Z) (h.2 T) hε
  have h_eq (X : ι → Ω → G) : ((fun t ω ↦ X t ω - X ⊥ ω) + fun _ ↦ X ⊥) = X := by
    ext t ω
    simp only [Pi.add_apply, sub_add_cancel]
  simpa only [h_eq] using h_inc.add h_bot

/-- Limits in the Émery topology are unique up to indistinguishability. -/
protected theorem indist (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z') 𝓕 P) : Z ≡ᵐ[P] Z' :=
  (h.tendstoUcp hYZ).indist (h'.tendstoUcp hYZ')

/-- A convergent sequence in the Émery topology is Cauchy. -/
theorem cauchyEmery (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) : CauchyEmery 𝓕 P Y := by
  rw [tendstoEmery_iff_integralTail hYZ] at h
  rw [cauchyEmery_iff_integralTail fun n m ↦ by
    simpa only [sub_sub_sub_cancel_right] using (hYZ n).sub (hYZ m)]
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · simpa only [prod_atTop_atTop_eq] using h.1.tendsto_measure_edist_ge_prod hε
  have h_tail := h.2 T (ε / 2) (ENNReal.half_pos hε.ne')
  have h_lim := (h_tail.comp tendsto_fst).add (h_tail.comp (tendsto_snd (f := atTop)))
  rw [add_zero, prod_atTop_atTop_eq] at h_lim
  refine tendsto_const_nhds.squeeze h_lim (fun _ ↦ zero_le) fun p ↦ ?_
  simpa only [Function.comp_apply, sub_sub_sub_cancel_right, ENNReal.add_halves] using
    integralTail_sub_le (Y p.1 - Z) (Y p.2 - Z) (ε / 2) (ε / 2)

/-! ### Operations -/

/-- Sums of sequences converging in the Émery topology converge to the sum of the limits. -/
protected theorem add (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y' n - Z') 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y n + Y' n) (Z + Z') := by
  rw [tendstoEmery_iff_integralTail hYZ] at h
  rw [tendstoEmery_iff_integralTail hYZ'] at h'
  rw [tendstoEmery_iff_integralTail fun n ↦ by
    simpa only [add_sub_add_comm] using (hYZ n).add (hYZ' n)]
  refine ⟨TendstoInMeasure.add h.1 h'.1, fun T ε hε ↦ ?_⟩
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lim := (h.2 T _ hε₂).add (h'.2 T _ hε₂)
  rw [add_zero] at h_lim
  refine tendsto_const_nhds.squeeze h_lim (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [add_sub_add_comm, ENNReal.add_halves] using
    integralTail_add_le (Y n - Z) (Y' n - Z') (ε / 2) (ε / 2)

/-- Continuous linear maps preserve the convergence in the Émery topology. -/
theorem continuousLinearMap_comp (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) (L : G →L[ℝ] G') :
    TendstoEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) (fun t ω ↦ L (Z t ω)) := by
  have hL (a : ℝ) (x : G) : lsmul ℝ ℝ a (L x) = L (lsmul ℝ ℝ a x) := by simp
  rw [tendstoEmery_iff_integralTail hYZ] at h
  rw [tendstoEmery_iff_integralTail fun n ↦ by
    simpa only [Pi.sub_def, map_sub] using (hYZ n).comp_of_intertwining L L hL]
  exact ⟨TendstoInMeasure.uniformContinuous_comp L.uniformContinuous h.1, fun T ε hε ↦
    tendsto_integralTail_sub_of_intertwining (Y := fun _ ↦ Z) L L hL (h.2 T) hε⟩

/-- Multiples by a fixed real number of processes converging in the Émery topology converge to the
multiple of the limit. -/
protected theorem const_smul (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) (a : ℝ) :
    TendstoEmery 𝓕 P (fun n ↦ a • Y n) (a • Z) := by
  simpa only [smul_apply, id_apply, Pi.smul_def] using
    h.continuousLinearMap_comp hYZ (a • ContinuousLinearMap.id ℝ G)

/-- Opposites of processes converging in the Émery topology converge to the opposite of the
limit. -/
protected theorem neg (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ -Y n) (-Z) := by
  simpa only [neg_smul, one_smul] using h.const_smul hYZ (-1)

/-- Differences of sequences converging in the Émery topology converge to the difference of the
limits. -/
protected theorem sub (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P)
    (hYZ' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y' n - Z') 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y n - Y' n) (Z - Z') := by
  have hYZ'_neg (n : ℕ) : (lsmul ℝ ℝ).IsControlledIntegrator (-Y' n - -Z') 𝓕 P := by
    simpa only [neg_sub_neg, neg_sub] using (hYZ' n).neg
  simpa only [sub_eq_add_neg] using h.add (h'.neg hYZ') hYZ hYZ'_neg

/-! ### Stopping and locality -/

/-- Stopping at an almost everywhere measurable random time, in particular at a stopping time,
preserves the convergence in the Émery topology. -/
protected theorem stoppedProcess (h : TendstoEmery 𝓕 P Y Z)
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) {τ : Ω → WithTop ι}
    (hτ : AEMeasurable τ P) :
    TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) τ) (stoppedProcess Z τ) := by
  rw [tendstoEmery_iff_integralTail hYZ] at h
  rw [tendstoEmery_iff_integralTail fun n ↦ by
    simpa only [stoppedProcess_sub] using (hYZ n).stoppedProcess hτ]
  refine ⟨by simpa only [stoppedProcess_bot] using h.1, fun T ε hε ↦ ?_⟩
  refine tendsto_const_nhds.squeeze (h.2 T ε hε) (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [stoppedProcess_sub] using
    integralTail_stoppedProcess_le (B := lsmul ℝ ℝ) (X := Y n - Z) τ

/-- **Convergence in the Émery topology can be checked on stopped processes.** Let `σ k` be almost
everywhere measurable random times such that `P (σ k ≤ T) → 0` for every `T`. If the processes
`Y n` stopped at `σ k` converge to `Z` stopped at `σ k` for every `k`, then the processes `Y n`
converge to `Z`. The times need not be stopping times, and the measure need not be finite. -/
theorem of_stoppedProcess {σ : ℕ → Ω → WithTop ι} (hσ : ∀ k, AEMeasurable (σ k) P)
    (hσ_tendsto : ∀ T : ι, Tendsto (fun k ↦ P {ω | σ k ω ≤ T}) atTop (𝓝 0))
    (h : ∀ k, TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) (σ k)) (stoppedProcess Z (σ k)))
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) :
    TendstoEmery 𝓕 P Y Z := by
  rw [tendstoEmery_iff_integralTail hYZ]
  refine ⟨by simpa only [stoppedProcess_bot] using (h 0).1, fun T ε hε ↦ ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ₂ : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hσ_tendsto T) _ hδ₂).exists
  have h_tail := ((tendstoEmery_iff_integralTail fun n ↦ by
    simpa only [stoppedProcess_sub] using (hYZ n).stoppedProcess (hσ k)).1 (h k)).2 T ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h_tail _ hδ₂] with n hn
  calc (lsmul ℝ ℝ).integralTail (Y n - Z) 𝓕 P 1 T ε
      ≤ (lsmul ℝ ℝ).integralTail (stoppedProcess (Y n - Z) (σ k)) 𝓕 P 1 T ε +
          P {ω | σ k ω ≤ T} := integralTail_le_add_measure_le _
    _ ≤ δ / 2 + δ / 2 := by
        rw [stoppedProcess_sub]
        exact add_le_add hn hk
    _ = δ := ENNReal.add_halves δ

/-- **The convergence in the Émery topology is local.** Let `σ` be a pre-localizing sequence, for a
finite measure. If the processes `Y n` stopped at `σ k` converge to `Z` stopped at `σ k` for every
`k`, then the processes `Y n` converge to `Z`. -/
theorem _root_.ProbabilityTheory.IsPreLocalizingSequence.tendstoEmery_of_stoppedProcess
    [IsFiniteMeasure P] {σ : ℕ → Ω → WithTop ι} (hσ : IsPreLocalizingSequence 𝓕 σ P)
    (h : ∀ k, TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) (σ k)) (stoppedProcess Z (σ k)))
    (hYZ : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Z) 𝓕 P) :
    TendstoEmery 𝓕 P Y Z :=
  .of_stoppedProcess (fun k ↦ (hσ.isStoppingTime k).measurable'.aemeasurable)
    hσ.tendsto_measure_le h hYZ

end TendstoEmery

namespace CauchyEmery

/-- The increments from the time `⊥` of a Cauchy sequence in the Émery topology form a Cauchy
sequence uniformly on compacts in probability. -/
theorem tendsto_measure_iSup_sub (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P) (T : ι) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ t ≤ T, ‖(Y p.1 t ω - Y p.1 ⊥ ω) - (Y p.2 t ω - Y p.2 ⊥ ω)‖ₑ})
      atTop (𝓝 0) := by
  rw [cauchyEmery_iff_integralTail hY] at h
  simpa only [Pi.sub_apply, sub_sub_sub_comm] using
    tendsto_measure_le_iSup_eNorm_sub_bot (X := fun p : ℕ × ℕ ↦ Y p.1 - Y p.2) (h.2 T) hε

/-- Continuous linear maps preserve the Cauchy sequences in the Émery topology. -/
theorem continuousLinearMap_comp (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n m, (lsmul ℝ ℝ).IsControlledIntegrator (Y n - Y m) 𝓕 P) (L : G →L[ℝ] G') :
    CauchyEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) := by
  have hL (a : ℝ) (x : G) : lsmul ℝ ℝ a (L x) = L (lsmul ℝ ℝ a x) := by simp
  rw [cauchyEmery_iff_integralTail hY] at h
  rw [cauchyEmery_iff_integralTail fun n m ↦ by
    simpa only [Pi.sub_def, map_sub] using (hY n m).comp_of_intertwining L L hL]
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ tendsto_integralTail_sub_of_intertwining
    (X := fun p : ℕ × ℕ ↦ Y p.1) (Y := fun p ↦ Y p.2) L L hL (h.2 T) hε⟩
  refine tendsto_const_nhds.squeeze (h.1 _ (ENNReal.div_pos hε.ne' (eNorm_ne_top (x := L))))
    (fun _ ↦ zero_le) fun p ↦
      measure_mono fun ω (hω : ε ≤ _) ↦ ENNReal.div_le_of_le_mul' (hω.trans ?_)
  exact L.lipschitzWith.edist_le_mul _ _

end CauchyEmery

/-! ### Processes of finite variation -/

/-- **Convergence in variation implies convergence in the Émery topology.** Let the differences
`Y n - Z` have almost everywhere strongly measurable values, almost surely right-continuous paths,
and almost surely bounded variation on every `[⊥, T]`. If `Y n ⊥ → Z ⊥` in probability and, for
every `T`, the variation of `Y n - Z` on `[⊥, T]` tends to `0` in probability, then `Y n → Z` in the
Émery topology. The differences need not be adapted: the integrals against a difference which has no
control process are `0`. -/
theorem tendstoEmery_of_tendstoInMeasure_variationProcess
    (hYZ_rc : ∀ n, ∀ᵐ ω ∂P, _root_.IsRightContinuous ((Y n - Z) · ω))
    (hYZ_bv : ∀ n T, ∀ᵐ ω ∂P, BoundedVariationOn ((Y n - Z) · ω) (Iic T))
    (hYZ_meas : ∀ n t, AEStronglyMeasurable ((Y n - Z) t) P)
    (h_bot : TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥))
    (h : ∀ T, TendstoInMeasure P (fun n ↦ variationProcess (Y n - Z) ⊥ T) atTop 0) :
    TendstoEmery 𝓕 P Y Z := by
  refine tendstoEmery_iff.2 ⟨h_bot, fun T ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  refine tendsto_const_nhds.squeeze (h T δ hδ) (fun _ ↦ zero_le) fun n ↦ ?_
  have h_tail := iSup_measure_le_iSup_eNorm_stochIntegral_le (𝓕 := 𝓕) (lsmul ℝ ℝ) (hYZ_meas n)
    (hYZ_rc n) 1 T hδε
  simp only [Real.norm_eq_abs] at h_tail
  refine h_tail.trans ?_
  refine integralTail_le_iff.2 fun W hW ↦ measure_mono_ae ?_
  filter_upwards [hYZ_bv n T] with ω hX (hω : δ < _)
  have h_le := W.iSup_eNorm_integral_le_variationProcess (lsmul ℝ ℝ) hX fun t _ ↦ hW t ω
  have h_norm : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 opNorm_lsmul_le
  rw [ENNReal.ofReal_one, mul_one] at h_le
  calc δ ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ *
        ENNReal.ofReal (variationProcess (Y n - Z) ⊥ T ω) := hω.le.trans h_le
    _ ≤ ENNReal.ofReal (variationProcess (Y n - Z) ⊥ T ω) := mul_le_of_le_one_left' h_norm
    _ ≤ edist (variationProcess (Y n - Z) ⊥ T ω) ((0 : Ω → ℝ) ω) := by
        rw [Pi.zero_apply, edist_zero_right]
        exact Real.ofReal_le_eNorm _

end Simple

end MeasureTheory.Filtration
