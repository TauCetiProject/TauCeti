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
import TauCeti.Probability.Process.LocalProperty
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
definitions make sense for all processes, but an integral which is not defined has the value `0`. So
the theorems assume that the processes are controlled integrators
(`ContinuousLinearMap.IsControlledIntegrator`).

For controlled integrators, the predictable processes `K` can be replaced by the simple processes
bounded by `1`, for which the integral is a finite sum (`TauCeti.tendstoEmery_iff_integralTail`).
The properties of the topology then follow from algebraic identities for finite sums: linearity in
the integrator, compatibility with stopping, and compatibility with continuous linear maps.

## Main definitions

* `TauCeti.TendstoEmery 𝓕 P Y Z`: the sequence `Y` converges to `Z` in the Émery topology.
* `TauCeti.CauchyEmery 𝓕 P Y`: the sequence `Y` is Cauchy in the Émery topology.

## Main statements

* `TauCeti.tendstoEmery_iff_integralTail`, `TauCeti.cauchyEmery_iff_integralTail`: the two notions
  can be tested on simple processes.
* `TauCeti.TendstoEmery.tendstoUcp`: convergence in the Émery topology implies convergence uniformly
  on compacts in probability. Hence limits are unique (`TauCeti.TendstoEmery.indist`).
* `TauCeti.TendstoEmery.cauchyEmery`: a convergent sequence is Cauchy.
* `TauCeti.TendstoEmery.add`, `neg`, `sub`, `const_smul`, `continuousLinearMap_comp`,
  `stoppedProcess`: operations which preserve the convergence.
* `TauCeti.TendstoEmery.of_stoppedProcess`: the convergence is local.
* `TauCeti.CauchyEmery.tendsto_measure_iSup_sub`: the increments `Y n - Y n ⊥` of a Cauchy sequence
  are Cauchy uniformly on compacts in probability.
* `TauCeti.tendstoEmery_of_tendstoInMeasure_variationProcess`: processes of finite variation
  converge if their initial values and the variations of the differences converge in probability.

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

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace TauCeti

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
`Y n - Y m` satisfy the conditions of `TauCeti.TendstoEmery` with limit `0` as `(n, m) → ∞`. Only
the differences are integrated. -/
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

/-! ### Reduction to simple processes -/

section Simple

variable [CompleteSpace G] [CompleteSpace G'] [IsFiniteMeasure P]

/-- **The Émery topology is determined by the simple processes.** For controlled integrators,
`Y n → Z` in the Émery topology if and only if `Y n ⊥ → Z ⊥` in probability and, for every `T` and
`ε > 0`, `P (ε < sup_{t ≤ T} ‖(K ● (Y n - Z)) t‖) → 0` uniformly over the simple processes `K` with
`|K| ≤ 1`. -/
theorem tendstoEmery_iff_integralTail (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) :
    TendstoEmery 𝓕 P Y Z ↔ TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥) ∧
      ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
        Tendsto (fun n ↦ SimpleProcess.integralTail (lsmul ℝ ℝ) (Y n - Z) 𝓕 P 1 T ε)
          atTop (𝓝 0) :=
  and_congr_right fun _ ↦ forall_congr' fun T ↦
    IsControlledIntegrator.tendsto_iSup_measure_le_iSup_eNorm_stochIntegral_iff
      (fun n ↦ (hY n).sub hZ) 1 T

/-- For controlled integrators, the Cauchy sequences in the Émery topology can be tested on the
simple processes `K` with `|K| ≤ 1`. -/
theorem cauchyEmery_iff_integralTail (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P) :
    CauchyEmery 𝓕 P Y ↔
      (∀ ε : ℝ≥0∞, 0 < ε →
        Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)}) atTop (𝓝 0)) ∧
      ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
        Tendsto (fun p : ℕ × ℕ ↦
          SimpleProcess.integralTail (lsmul ℝ ℝ) (Y p.1 - Y p.2) 𝓕 P 1 T ε) atTop (𝓝 0) :=
  and_congr_right fun _ ↦ forall_congr' fun T ↦
    IsControlledIntegrator.tendsto_iSup_measure_le_iSup_eNorm_stochIntegral_iff
      (fun p : ℕ × ℕ ↦ (hY p.1).sub (hY p.2)) 1 T

/-- A constant sequence of controlled integrators converges in the Émery topology. -/
theorem tendstoEmery_const (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) :
    TendstoEmery 𝓕 P (fun _ ↦ Z) Z :=
  (tendstoEmery_iff_integralTail (fun _ ↦ hZ) hZ).2
    ⟨tendstoInMeasure_const _, fun T ε _ ↦ by simp⟩

namespace TendstoEmery

/-- Convergence in the Émery topology is unaffected by replacing the processes by indistinguishable
ones. -/
theorem congr_ae (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) (hYY' : ∀ n, Y n ≡ᵐ[P] Y' n)
    (hZZ' : Z ≡ᵐ[P] Z') : TendstoEmery 𝓕 P Y' Z' := by
  rw [tendstoEmery_iff_integralTail hY hZ] at h
  rw [tendstoEmery_iff_integralTail (fun n ↦ (hY n).congr (hYY' n)) (hZ.congr hZZ')]
  refine ⟨h.1.congr (fun n ↦ (hYY' n).mono fun _ hω ↦ hω ⊥) (hZZ'.mono fun _ hω ↦ hω ⊥),
    fun T ε hε ↦ (h.2 T ε hε).congr fun n ↦ SimpleProcess.integralTail_congr ?_⟩
  filter_upwards [hYY' n, hZZ'] with ω h₁ h₂ t
  simp only [Pi.sub_apply, h₁ t, h₂ t]

/-- **Comparison with ucp.** Convergence in the Émery topology implies convergence uniformly on
compacts in probability. -/
theorem tendstoUcp (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) : TendstoUcp P Y Z := by
  rw [tendstoEmery_iff_integralTail hY hZ] at h
  refine tendstoUcp_of_ne_top fun T ε hε hε_top ↦ ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lim := (h.1 (ε / 2) hε₂).add (h.2 T (ε / 2) hε₂)
  rw [add_zero] at h_lim
  refine tendsto_const_nhds.squeeze h_lim (fun _ ↦ zero_le) fun n ↦ ?_
  -- the path on `Iic T` is the sum of its initial value and of its increments from `⊥`
  suffices h_sub : {ω | ε ≤ ⨆ t ≤ T, ‖Y n t ω - Z t ω‖ₑ} ⊆ {ω | ε / 2 ≤ edist (Y n ⊥ ω) (Z ⊥ ω)} ∪
      {ω | ε / 2 < ⨆ t ≤ T, ‖(Y n - Z) t ω - (Y n - Z) ⊥ ω‖ₑ} from
    (measure_mono h_sub).trans <| (measure_union_le _ _).trans <| add_le_add le_rfl
      (SimpleProcess.measure_lt_iSup_eNorm_sub_bot_le_integralTail _)
  intro ω (hω : ε ≤ _)
  by_contra h_not
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, eDist_eq_eNorm_sub] at h_not
  refine hω.not_gt (lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_)
    ((ENNReal.add_lt_add_of_lt_of_le
      (ne_top_of_le_ne_top (by finiteness) h_not.2) h_not.1 h_not.2).trans_eq
      (ENNReal.add_halves ε)))
  calc ‖Y n t ω - Z t ω‖ₑ
      = ‖(Y n ⊥ ω - Z ⊥ ω) + ((Y n - Z) t ω - (Y n - Z) ⊥ ω)‖ₑ := by
        simp only [Pi.sub_apply, add_sub_cancel]
    _ ≤ ‖Y n ⊥ ω - Z ⊥ ω‖ₑ + ‖(Y n - Z) t ω - (Y n - Z) ⊥ ω‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by gcongr; exact le_iSup₂_of_le t ht le_rfl

/-- Limits in the Émery topology are unique up to indistinguishability. -/
protected theorem indist (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y Z')
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P)
    (hZ' : (lsmul ℝ ℝ).IsControlledIntegrator Z' 𝓕 P) : Z ≡ᵐ[P] Z' :=
  (h.tendstoUcp hY hZ).indist (h'.tendstoUcp hY hZ')

/-- A convergent sequence in the Émery topology is Cauchy. -/
theorem cauchyEmery (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) : CauchyEmery 𝓕 P Y := by
  rw [tendstoEmery_iff_integralTail hY hZ] at h
  rw [cauchyEmery_iff_integralTail hY]
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · simpa only [prod_atTop_atTop_eq] using h.1.tendsto_measure_edist_ge_prod hε
  have h_tail := h.2 T (ε / 2) (ENNReal.half_pos hε.ne')
  have h_lim := (h_tail.comp tendsto_fst).add (h_tail.comp (tendsto_snd (f := atTop)))
  rw [add_zero, prod_atTop_atTop_eq] at h_lim
  refine tendsto_const_nhds.squeeze h_lim (fun _ ↦ zero_le) fun p ↦ ?_
  simpa only [Function.comp_apply, sub_sub_sub_cancel_right, ENNReal.add_halves] using
    SimpleProcess.integralTail_sub_le (Y p.1 - Z) (Y p.2 - Z) (ε / 2) (ε / 2)

/-! ### Operations -/

/-- Sums of sequences converging in the Émery topology converge to the sum of the limits. -/
protected theorem add (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P)
    (hY' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y' n) 𝓕 P)
    (hZ' : (lsmul ℝ ℝ).IsControlledIntegrator Z' 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y n + Y' n) (Z + Z') := by
  rw [tendstoEmery_iff_integralTail hY hZ] at h
  rw [tendstoEmery_iff_integralTail hY' hZ'] at h'
  rw [tendstoEmery_iff_integralTail (fun n ↦ (hY n).add (hY' n)) (hZ.add hZ')]
  refine ⟨TendstoInMeasure.add h.1 h'.1, fun T ε hε ↦ ?_⟩
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lim := (h.2 T _ hε₂).add (h'.2 T _ hε₂)
  rw [add_zero] at h_lim
  refine tendsto_const_nhds.squeeze h_lim (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [add_sub_add_comm, ENNReal.add_halves] using
    SimpleProcess.integralTail_add_le (Y n - Z) (Y' n - Z') (ε / 2) (ε / 2)

/-- Continuous linear maps preserve the convergence in the Émery topology. -/
theorem continuousLinearMap_comp (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) (L : G →L[ℝ] G') :
    TendstoEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) (fun t ω ↦ L (Z t ω)) := by
  have hL (a : ℝ) (x : G) : lsmul ℝ ℝ a (L x) = L (lsmul ℝ ℝ a x) := by simp
  rw [tendstoEmery_iff_integralTail hY hZ] at h
  rw [tendstoEmery_iff_integralTail (fun n ↦ (hY n).comp_of_intertwining L L hL)
    (hZ.comp_of_intertwining L L hL)]
  refine ⟨TendstoInMeasure.uniformContinuous_comp L.uniformContinuous h.1, fun T ε hε ↦ ?_⟩
  refine tendsto_const_nhds.squeeze (h.2 T (ε / ‖L‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top))
    (fun _ ↦ zero_le) fun n ↦ ?_
  have h_eq : (fun t ω ↦ L (Y n t ω)) - (fun t ω ↦ L (Z t ω)) = fun t ω ↦ L ((Y n - Z) t ω) := by
    ext t ω; simp
  simpa only [h_eq] using SimpleProcess.integralTail_le_of_intertwining L L hL

/-- Multiples by a fixed real number of processes converging in the Émery topology converge to the
multiple of the limit. -/
protected theorem const_smul (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) (a : ℝ) :
    TendstoEmery 𝓕 P (fun n ↦ a • Y n) (a • Z) :=
  h.continuousLinearMap_comp hY hZ (a • ContinuousLinearMap.id ℝ G)

/-- Opposites of processes converging in the Émery topology converge to the opposite of the
limit. -/
protected theorem neg (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ -Y n) (-Z) := by
  simpa only [neg_smul, one_smul] using h.const_smul hY hZ (-1)

/-- Differences of sequences converging in the Émery topology converge to the difference of the
limits. -/
protected theorem sub (h : TendstoEmery 𝓕 P Y Z) (h' : TendstoEmery 𝓕 P Y' Z')
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P)
    (hY' : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y' n) 𝓕 P)
    (hZ' : (lsmul ℝ ℝ).IsControlledIntegrator Z' 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y n - Y' n) (Z - Z') := by
  simpa only [sub_eq_add_neg] using
    h.add (h'.neg hY' hZ') hY hZ (fun n ↦ (hY' n).neg) hZ'.neg

/-! ### Stopping and locality -/

/-- Stopping at a stopping time preserves the convergence in the Émery topology of strongly adapted
processes with right-continuous paths. -/
protected theorem stoppedProcess (h : TendstoEmery 𝓕 P Y Z)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P)
    (hY_adapted : ∀ n, StronglyAdapted 𝓕 (Y n)) (hZ_adapted : StronglyAdapted 𝓕 Z)
    (hY_rc : ∀ n ω, IsRightContinuous (Y n · ω)) (hZ_rc : ∀ ω, IsRightContinuous (Z · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) τ) (stoppedProcess Z τ) := by
  rw [tendstoEmery_iff_integralTail hY hZ] at h
  rw [tendstoEmery_iff_integralTail
    (fun n ↦ (hY n).stoppedProcess (hY_adapted n) (hY_rc n) hτ)
    (hZ.stoppedProcess hZ_adapted hZ_rc hτ)]
  refine ⟨by simpa only [stoppedProcess_bot] using h.1, fun T ε hε ↦ ?_⟩
  refine tendsto_const_nhds.squeeze (h.2 T ε hε) (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [stoppedProcess_sub] using
    SimpleProcess.integralTail_stoppedProcess_le (B := lsmul ℝ ℝ) (X := Y n - Z) τ

/-- **The convergence in the Émery topology is local.** Let `σ` be a pre-localizing sequence. If the
processes `Y n` stopped at `σ k` converge to `Z` stopped at `σ k` for every `k`, then the processes
`Y n` converge to `Z`. -/
theorem of_stoppedProcess {σ : ℕ → Ω → WithTop ι} (hσ : IsPreLocalizingSequence 𝓕 σ P)
    (h : ∀ k, TendstoEmery 𝓕 P (fun n ↦ stoppedProcess (Y n) (σ k)) (stoppedProcess Z (σ k)))
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hZ : (lsmul ℝ ℝ).IsControlledIntegrator Z 𝓕 P)
    (hY_adapted : ∀ n, StronglyAdapted 𝓕 (Y n)) (hZ_adapted : StronglyAdapted 𝓕 Z)
    (hY_rc : ∀ n ω, IsRightContinuous (Y n · ω)) (hZ_rc : ∀ ω, IsRightContinuous (Z · ω)) :
    TendstoEmery 𝓕 P Y Z := by
  rw [tendstoEmery_iff_integralTail hY hZ]
  refine ⟨by simpa only [stoppedProcess_bot] using (h 0).1, fun T ε hε ↦ ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ₂ : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hσ.tendsto_measure_le T) _ hδ₂).exists
  have h_tail := ((tendstoEmery_iff_integralTail
    (fun n ↦ (hY n).stoppedProcess (hY_adapted n) (hY_rc n) (hσ.isStoppingTime k))
    (hZ.stoppedProcess hZ_adapted hZ_rc (hσ.isStoppingTime k))).1 (h k)).2 T ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h_tail _ hδ₂] with n hn
  calc SimpleProcess.integralTail (lsmul ℝ ℝ) (Y n - Z) 𝓕 P 1 T ε
      ≤ SimpleProcess.integralTail (lsmul ℝ ℝ) (stoppedProcess (Y n - Z) (σ k)) 𝓕 P 1 T ε +
          P {ω | σ k ω ≤ T} := SimpleProcess.integralTail_le_add_measure_le _
    _ ≤ δ / 2 + δ / 2 := by
        rw [stoppedProcess_sub]
        exact add_le_add hn hk
    _ = δ := ENNReal.add_halves δ

end TendstoEmery

namespace CauchyEmery

/-- Being Cauchy in the Émery topology is unaffected by replacing the processes by indistinguishable
ones. -/
theorem congr_ae (h : CauchyEmery 𝓕 P Y) (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P)
    (hYY' : ∀ n, Y n ≡ᵐ[P] Y' n) : CauchyEmery 𝓕 P Y' := by
  rw [cauchyEmery_iff_integralTail hY] at h
  rw [cauchyEmery_iff_integralTail fun n ↦ (hY n).congr (hYY' n)]
  refine ⟨fun ε hε ↦ (h.1 ε hε).congr fun p ↦ measure_congr ?_,
    fun T ε hε ↦ (h.2 T ε hε).congr fun p ↦ SimpleProcess.integralTail_congr ?_⟩
  · filter_upwards [hYY' p.1, hYY' p.2] with ω h₁ h₂
    simp only [h₁ ⊥, h₂ ⊥]
  · filter_upwards [hYY' p.1, hYY' p.2] with ω h₁ h₂ t
    simp only [Pi.sub_apply, h₁ t, h₂ t]

/-- The increments from the time `⊥` of a Cauchy sequence in the Émery topology form a Cauchy
sequence uniformly on compacts in probability. -/
theorem tendsto_measure_iSup_sub (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ t ≤ T, ‖(Y p.1 t ω - Y p.1 ⊥ ω) - (Y p.2 t ω - Y p.2 ⊥ ω)‖ₑ})
      atTop (𝓝 0) := by
  rw [cauchyEmery_iff_integralTail hY] at h
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  refine tendsto_const_nhds.squeeze (h.2 T δ hδ) (fun _ ↦ zero_le) fun p ↦ ?_
  refine le_trans (measure_mono fun ω (hω : ε ≤ _) ↦ ?_)
    (SimpleProcess.measure_lt_iSup_eNorm_sub_bot_le_integralTail (Y p.1 - Y p.2))
  simpa only [mem_ofPred_eq, Pi.sub_apply, sub_sub_sub_comm (Y p.1 _ ω)] using hδε.trans_le hω

/-- Continuous linear maps preserve the Cauchy sequences in the Émery topology. -/
theorem continuousLinearMap_comp (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, (lsmul ℝ ℝ).IsControlledIntegrator (Y n) 𝓕 P) (L : G →L[ℝ] G') :
    CauchyEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) := by
  have hL (a : ℝ) (x : G) : lsmul ℝ ℝ a (L x) = L (lsmul ℝ ℝ a x) := by simp
  rw [cauchyEmery_iff_integralTail hY] at h
  rw [cauchyEmery_iff_integralTail fun n ↦ (hY n).comp_of_intertwining L L hL]
  have hε' {ε : ℝ≥0∞} (hε : 0 < ε) : 0 < ε / ‖L‖ₑ := ENNReal.div_pos hε.ne' eNorm_ne_top
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine tendsto_const_nhds.squeeze (h.1 _ (hε' hε)) (fun _ ↦ zero_le) fun p ↦
      measure_mono fun ω (hω : ε ≤ _) ↦ ENNReal.div_le_of_le_mul' (hω.trans ?_)
    exact L.lipschitzWith.edist_le_mul _ _
  · refine tendsto_const_nhds.squeeze (h.2 T _ (hε' hε)) (fun _ ↦ zero_le) fun p ↦ ?_
    have h_eq : (fun t ω ↦ L (Y p.1 t ω)) - (fun t ω ↦ L (Y p.2 t ω)) =
        fun t ω ↦ L ((Y p.1 - Y p.2) t ω) := by
      ext t ω; simp
    simpa only [h_eq] using SimpleProcess.integralTail_le_of_intertwining L L hL

end CauchyEmery

/-! ### Processes of finite variation -/

/-- **Convergence in variation implies convergence in the Émery topology.** Let `Y n` and `Z` be
strongly adapted processes of finite variation. If `Y n ⊥ → Z ⊥` in probability and, for every `T`,
the variation of `Y n - Z` on `[⊥, T]` tends to `0` in probability, then `Y n → Z` in the Émery
topology. -/
theorem tendstoEmery_of_tendstoInMeasure_variationProcess
    (hY : ∀ n, HasFiniteVariation (Y n)) (hZ : HasFiniteVariation Z)
    (hY_adapted : ∀ n, StronglyAdapted 𝓕 (Y n)) (hZ_adapted : StronglyAdapted 𝓕 Z)
    (h_bot : TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Z ⊥))
    (h : ∀ T, TendstoInMeasure P (fun n ↦ variationProcess (Y n - Z) ⊥ T) atTop 0) :
    TendstoEmery 𝓕 P Y Z := by
  refine (tendstoEmery_iff_integralTail (fun n ↦ (hY n).isControlledIntegrator (hY_adapted n) _ P)
    (hZ.isControlledIntegrator hZ_adapted _ P)).2 ⟨h_bot, fun T ε hε ↦ ?_⟩
  refine tendsto_const_nhds.squeeze (h T ε hε) (fun _ ↦ zero_le) fun n ↦ ?_
  refine SimpleProcess.integralTail_le_iff.2 fun W hW ↦ measure_mono fun ω (hω : ε < _) ↦ ?_
  have hD : HasFiniteVariation (Y n - Z) := (hY n).sub hZ
  have h_le := W.iSup_eNorm_integral_le_variationProcess (lsmul ℝ ℝ)
    (hD.locallyBoundedVariationOn ω) (hD.isRightContinuous ω) (hW · ω) T
  have h_norm : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 opNorm_lsmul_le
  rw [ENNReal.ofReal_one, mul_one] at h_le
  calc ε ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ *
        ENNReal.ofReal (variationProcess (Y n - Z) ⊥ T ω) := hω.le.trans h_le
    _ ≤ ENNReal.ofReal (variationProcess (Y n - Z) ⊥ T ω) := mul_le_of_le_one_left' h_norm
    _ ≤ edist (variationProcess (Y n - Z) ⊥ T ω) ((0 : Ω → ℝ) ω) := by
        rw [Pi.zero_apply, edist_zero_right]
        exact Real.ofReal_le_eNorm _

end Simple

end TauCeti
