/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.SimpleProcess.Basic
public import TauCeti.Probability.Process.StopIndicator
public import Mathlib.Probability.Process.Indistinguishable
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous

/-!
# Control processes

A *control process* of a process `X : ι → Ω → F`, for a continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G`, is an adapted process `A` with nonnegative, nondecreasing and
right-continuous paths which bounds the elementary integrals against `X` in `L²`, strictly before
every stopping time `τ`: for every simple process `V`,
`E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`.
Here `A_{τ-} = sup_{t < τ} A_t`, and `dA` is the Stieltjes measure of the paths of `A`. Both sides
are lower Lebesgue integrals with values in `[0, ∞]`, so nothing has to be integrable.

The left value and the open interval are essential. If `τ` is the first time at which `A` reaches a
level `k`, then `A_{τ-} ≤ k` and `(⊥, τ)` has `dA`-mass at most `k`, even when `A` jumps above `k`
at `τ`. Thus control processes localize integrators whose jumps are not integrable. They are the
tool with which the stochastic integral is extended from simple to predictable processes.

## Main definitions

* `TauCeti.controlNormSq P A τ V`: the squared control seminorm `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`.
* `TauCeti.IsControlProcess B X A 𝓕 P`: `A` is a control process of `X` for `B`.

## Main statements

* `TauCeti.controlNormSq_mono_process`, `controlNormSq_mono_right`, `controlNormSq_le_of_le`,
  `controlNormSq_smul`, `controlNormSq_const_mul`, `controlNormSq_add_controlNormSq_le`: the control
  seminorm is monotone in the process, the time and the control, homogeneous of degree `2` in the
  process and in the control, and superadditive in the control.
* `TauCeti.controlNormSq_le_of_forall_le`: its bound at a random time strictly before which the
  control and the process are bounded.
* `TauCeti.IsControlProcess.mono`, `add_right`, `add_const`, `const_mul`: controls can be enlarged.
* `TauCeti.IsControlProcess.smul`, `neg`, `add`, `sub`: control processes of linear combinations.
* `TauCeti.IsControlProcess.of_ae_exists_norm_integral_le`: a comparison of elementary integrals
  along the paths transfers control processes from one integrator to another. It gives the
  dependence on the increments only (`IsControlProcess.congr`), the stability under stopping at any
  random time (`IsControlProcess.stoppedProcess`, `IsControlProcess.stopIndicator`) and under
  linear maps (`IsControlProcess.comp_of_intertwining`,
  `IsControlProcess.continuousLinearMap_comp`).
* `TauCeti.IsControlProcess.one_add_of_lintegral_iSup_le`: a maximal inequality without the factor
  `A_{τ-}` makes `1 + A` a control process.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, 23.9 and
  23.13.

## Provenance

The definitions `IsControlProcess` and `controlNormSq` and most of the statements about them are
adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: files `ControlProcess.lean`, `ControlMeasure.lean` and `Stopping.lean` of
`BrownianMotion/Integral/`, and `SemimartingaleControl.lean`, `SquareIntegrable.lean` and
`MartingaleControl.lean` of `BrownianMotion/SemimartingaleIntegral/`. Here the stability under
stopping, indistinguishability and linear maps is derived from the common criterion
`IsControlProcess.of_ae_exists_norm_integral_le`, and the control process of a sum from the
superadditivity of the control seminorm.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω E E' F F' G G' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

section ControlNormSq

/-! ### The control seminorm -/

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup E']
  {A A' : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {V : ι → Ω → E}

/-- The **squared control seminorm** `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]` of a process `V`, for a real
process `A` and a random time `τ`. Here `A_{τ-}` is the supremum over the times `t < τ` of the
positive part of `A_t`, with value `0` if there is no such time, and `dA` is the Stieltjes measure
of the path of `A`, which is `0` if the path is not monotone and right-continuous. Both integrals
are lower Lebesgue integrals: no measurability is required. -/
noncomputable def controlNormSq (P : Measure Ω) (A : ι → Ω → ℝ) (τ : Ω → WithTop ι)
    (V : ι → Ω → E) : ℝ≥0∞ :=
  ∫⁻ ω, (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (A t ω)) *
    ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (A · ω)) ∂P

/-- Unfolding `controlNormSq`. -/
theorem controlNormSq_def (P : Measure Ω) (A : ι → Ω → ℝ) (τ : Ω → WithTop ι) (V : ι → Ω → E) :
    controlNormSq P A τ V =
      ∫⁻ ω, (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (A t ω)) *
        ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) ∂P :=
  (rfl)

omit [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] [TopologicalSpace ι]
  [OrderTopology ι] in
private theorem ordConnected_setOf_bot_lt_coe_lt (u : WithTop ι) :
    OrdConnected {s : ι | ⊥ < s ∧ (s : WithTop ι) < u} :=
  ⟨fun _ ha _ hb _ hs ↦ ⟨ha.1.trans_le hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt hb.2⟩⟩

/-- The control seminorm is monotone in the norm of the process. Only the times strictly between
`⊥` and `τ` matter, and only almost every path. -/
theorem controlNormSq_mono_process {W : ι → Ω → E'}
    (h : ∀ᵐ ω ∂P, ∀ t : ι, ⊥ < t → (t : WithTop ι) < τ ω → ‖V t ω‖ₑ ≤ ‖W t ω‖ₑ) :
    controlNormSq P A τ V ≤ controlNormSq P A τ W := by
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hω
  refine mul_le_mul' le_rfl ?_
  refine setLIntegral_mono' (ordConnected_setOf_bot_lt_coe_lt _).measurableSet fun s hs ↦ ?_
  gcongr
  exact hω s hs.1 hs.2

/-- The control seminorm depends only on the norm of the process, at the times strictly between
`⊥` and `τ` and on almost every path. -/
theorem controlNormSq_congr_eNorm {W : ι → Ω → E'}
    (h : ∀ᵐ ω ∂P, ∀ t : ι, ⊥ < t → (t : WithTop ι) < τ ω → ‖V t ω‖ₑ = ‖W t ω‖ₑ) :
    controlNormSq P A τ V = controlNormSq P A τ W :=
  le_antisymm (controlNormSq_mono_process (h.mono fun _ hω t h₁ h₂ ↦ (hω t h₁ h₂).le))
    (controlNormSq_mono_process (h.mono fun _ hω t h₁ h₂ ↦ (hω t h₁ h₂).ge))

/-- The control seminorm is monotone in the random time. -/
theorem controlNormSq_mono_right (h : τ ≤ᵐ[P] σ) (V : ι → Ω → E) :
    controlNormSq P A τ V ≤ controlNormSq P A σ V := by
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hω
  exact mul_le_mul' (iSup_mono fun _ ↦ iSup_mono' fun ht ↦ ⟨ht.trans_le hω, le_rfl⟩)
    (lintegral_mono_set fun _ hs ↦ ⟨hs.1, hs.2.trans_le hω⟩)

/-- The control seminorm is monotone in the control: it suffices that the paths of `A'` be larger
than those of `A` and have larger Stieltjes measures. -/
theorem controlNormSq_le_of_le (h_le : ∀ᵐ ω ∂P, ∀ t, A t ω ≤ A' t ω)
    (h_meas : ∀ᵐ ω ∂P, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω))
    (V : ι → Ω → E) : controlNormSq P A τ V ≤ controlNormSq P A' τ V := by
  refine lintegral_mono_ae ?_
  filter_upwards [h_le, h_meas] with ω hω hω'
  gcongr
  exact hω _

/-- The control seminorm of the zero process is `0`. -/
@[simp]
theorem controlNormSq_zero : controlNormSq P A τ (0 : ι → Ω → E) = 0 := by
  simp [controlNormSq]

/-- The control seminorm is homogeneous of degree `2` in the process. -/
theorem controlNormSq_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (V : ι → Ω → E) : controlNormSq P A τ (c • V) = ‖c‖ₑ ^ 2 * controlNormSq P A τ V := by
  have hc : ‖c‖ₑ ^ 2 ≠ ∞ := by simp
  simp only [controlNormSq, Pi.smul_apply, eNorm_smul, mul_pow]
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

/-- Multiplying the control by `c ≥ 0` multiplies the squared control seminorm by `c ^ 2`. -/
theorem controlNormSq_const_mul {c : ℝ} (hc : 0 ≤ c) (V : ι → Ω → E) :
    controlNormSq P (fun t ω ↦ c * A t ω) τ V =
      ENNReal.ofReal c ^ 2 * controlNormSq P A τ V := by
  rw [controlNormSq, controlNormSq, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun ω ↦ ?_
  simp_rw [ENNReal.ofReal_mul hc, ← ENNReal.mul_iSup]
  rw [stieltjesMeasureOfMono_const_mul hc, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul]
  ring

/-- The squared control seminorm is superadditive in the control. -/
theorem controlNormSq_add_controlNormSq_le [CompactIccSpace ι]
    (hA : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω) (hA_mono : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hA_rc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω)) (hA' : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A' t ω)
    (hA'_mono : ∀ᵐ ω ∂P, Monotone (A' · ω)) (hA'_rc : ∀ᵐ ω ∂P, IsRightContinuous (A' · ω))
    (V : ι → Ω → E) :
    controlNormSq P A τ V + controlNormSq P A' τ V ≤ controlNormSq P (A + A') τ V := by
  refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [hA, hA_mono, hA_rc, hA', hA'_mono, hA'_rc] with ω h h_mono h_rc h' h'_mono h'_rc
  have h_add : stieltjesMeasureOfMono ((A + A') · ω) =
      stieltjesMeasureOfMono (A · ω) + stieltjesMeasureOfMono (A' · ω) :=
    h_mono.stieltjesMeasureOfMono_add h_rc h'_mono h'_rc
  rw [h_add, Measure.restrict_add, lintegral_add_measure, mul_add]
  gcongr
  · exact le_add_of_nonneg_right (h' _)
  · exact le_add_of_nonneg_left (h _)

/-- If, on almost every path, `A ≤ a` and `‖V‖ ≤ c` strictly before `τ`, then the squared control
seminorm of `V` at `τ` is at most `c ^ 2 * a ^ 2 * P univ`. -/
theorem controlNormSq_le_of_forall_le [CompactIccSpace ι] (hA_nonneg : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω)
    (hA_mono : ∀ᵐ ω ∂P, Monotone (A · ω)) (hA_rc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    {τ : Ω → WithTop ι} {a c : ℝ≥0∞}
    (hA : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → ENNReal.ofReal (A t ω) ≤ a)
    (hV : ∀ᵐ ω ∂P, ∀ t : ι, ⊥ < t → (t : WithTop ι) < τ ω → ‖V t ω‖ₑ ≤ c) :
    controlNormSq P A τ V ≤ c ^ 2 * a ^ 2 * P univ := by
  rw [controlNormSq_def, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hA_nonneg, hA_mono, hA_rc, hA, hV] with ω h_nonneg h_mono h_rc hAω hVω
  have h_int : ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (A · ω)) ≤ c ^ 2 * a := by
    calc _ ≤ ∫⁻ _ in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, c ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) :=
        setLIntegral_mono measurable_const fun s hs ↦ by gcongr; exact hVω s hs.1 hs.2
      _ ≤ c ^ 2 * a := by
        rw [setLIntegral_const, h_mono.stieltjesMeasureOfMono_setOf_bot_lt_coe_lt h_rc]
        gcongr
        exact iSup₂_le fun t ht ↦
          (ENNReal.ofReal_le_ofReal (sub_le_self _ h_nonneg)).trans (hAω t ht)
  calc _ ≤ a * (c ^ 2 * a) := mul_le_mul' (iSup₂_le hAω) h_int
    _ = c ^ 2 * a ^ 2 := by ring

end ControlNormSq

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G} {X X₁ X₂ : ι → Ω → F} {A A' A₁ A₂ C : ι → Ω → ℝ}

/-- `A` is a **control process** of `X` for the continuous bilinear map `B`: an adapted process with
nonnegative, nondecreasing and right-continuous paths such that, for every simple process `V` and
every stopping time `τ`, `E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. The
right-hand side is `controlNormSq P A τ V`; both sides are lower Lebesgue integrals. -/
structure IsControlProcess (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (A : ι → Ω → ℝ)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  /-- A control process is adapted. -/
  adapted : Adapted 𝓕 A
  /-- A control process is nonnegative. -/
  nonneg : ∀ t ω, 0 ≤ A t ω
  /-- The paths of a control process are nondecreasing. -/
  monotone : ∀ ω, Monotone (A · ω)
  /-- The paths of a control process are right-continuous. -/
  isRightContinuous : ∀ ω, IsRightContinuous (A · ω)
  /-- The maximal inequality for the elementary integrals, strictly before a stopping time. -/
  lintegral_iSup_le (V : SimpleProcess E 𝓕) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2 ∂P ≤
      controlNormSq P A τ V

/-- `0` is a control process of every process constant in time. -/
theorem isControlProcess_const_zero (B : E →L[ℝ] F →L[ℝ] G) (c : Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : IsControlProcess B (fun _ ↦ c) 0 𝓕 P where
  adapted _ := measurable_const
  nonneg _ _ := le_rfl
  monotone _ := monotone_const
  isRightContinuous _ := IsRightContinuous.const
  lintegral_iSup_le V τ _ := by simp

namespace IsControlProcess

/-- A process which is larger than a control process, and whose paths have larger Stieltjes
measures, is a control process. -/
theorem mono (hA : IsControlProcess B X A 𝓕 P) (hA'_adapted : Adapted 𝓕 A')
    (hA'_mono : ∀ ω, Monotone (A' · ω)) (hA'_rc : ∀ ω, IsRightContinuous (A' · ω))
    (h_le : ∀ t ω, A t ω ≤ A' t ω)
    (h_meas : ∀ ω, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω)) :
    IsControlProcess B X A' 𝓕 P where
  adapted := hA'_adapted
  nonneg t ω := (hA.nonneg t ω).trans (h_le t ω)
  monotone := hA'_mono
  isRightContinuous := hA'_rc
  lintegral_iSup_le V _ hτ := (hA.lintegral_iSup_le V hτ).trans <|
    controlNormSq_le_of_le (ae_of_all _ fun ω t ↦ h_le t ω) (ae_of_all _ h_meas) V

/-- **Transfer of control processes.** If the elementary integrals of every simple process against
`Y` are bounded, along almost every path, by values of its elementary integrals against `X` at
earlier times, then a control process of `X` is a control process of `Y`. The two integrators may
have different values and be paired by different bilinear maps. -/
theorem of_ae_exists_norm_integral_le {B' : E →L[ℝ] F' →L[ℝ] G'} {Y : ι → Ω → F'}
    (hA : IsControlProcess B X A 𝓕 P)
    (h : ∀ V : SimpleProcess E 𝓕, ∀ᵐ ω ∂P, ∀ t, ∃ s ≤ t,
      ‖(V ●[B'] Y) t ω‖ ≤ ‖(V ●[B] X) s ω‖) :
    IsControlProcess B' Y A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le V τ hτ := by
    refine (lintegral_mono_ae ?_).trans (hA.lintegral_iSup_le V hτ)
    filter_upwards [h V] with ω hω
    refine iSup₂_le fun t ht ↦ ?_
    obtain ⟨s, hst, hs⟩ := hω t
    refine le_iSup₂_of_le s ((WithTop.coe_le_coe.2 hst).trans_lt ht) ?_
    gcongr
    exact eNorm_le_iff_norm_le.2 hs

/-! ### Increments, stopping and linear maps -/

/-- Control processes depend only on the increments of the integrator: a control process of `X` is
a control process of every `Y` such that `Y - Y_⊥` and `X - X_⊥` are indistinguishable. -/
theorem congr {Y : ι → Ω → F} (hA : IsControlProcess B X A 𝓕 P)
    (h : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ Y t ω - Y ⊥ ω) :
    IsControlProcess B Y A 𝓕 P :=
  hA.of_ae_exists_norm_integral_le fun V ↦ h.mono fun _ hω t ↦
    ⟨t, le_rfl, (congrArg _ (V.integral_apply_eq_of_sub_bot fun s _ ↦ hω s)).ge⟩

/-- A control process of `X` is a control process of the stopped process `X^τ`, for every random
time `τ`. -/
theorem stoppedProcess (hA : IsControlProcess B X A 𝓕 P) (τ : Ω → WithTop ι) :
    IsControlProcess B (stoppedProcess X τ) A 𝓕 P :=
  hA.of_ae_exists_norm_integral_le fun V ↦ ae_of_all _ fun ω t ↦
    ⟨(min (t : WithTop ι) (τ ω)).untopA, WithTop.untopA_le (min_le_left _ _), by
      rw [← SimpleProcess.stoppedProcess_integral, MeasureTheory.stoppedProcess]⟩

/-- A control process of `X` is a control process of `1_{τ > ⊥} X^τ`, for every random time `τ`. -/
theorem stopIndicator (hA : IsControlProcess B X A 𝓕 P) (τ : Ω → WithTop ι) :
    IsControlProcess B (stopIndicator τ X) A 𝓕 P :=
  hA.of_ae_exists_norm_integral_le fun V ↦ ae_of_all _ fun ω t ↦
    ⟨(min (t : WithTop ι) (τ ω)).untopA, WithTop.untopA_le (min_le_left _ _), by
      rw [← SimpleProcess.stopIndicator_integral, stopIndicator_apply]
      split_ifs <;> simp⟩

/-- **Images by linear maps.** Let `L : F →L[ℝ] F'` and `M : G →L[ℝ] G'` intertwine `B` and `B'`,
with `‖M‖ ≤ 1`. A control process of `X` for `B` is a control process of `L ∘ X` for `B'`. With
`M` the identity, this compares integrals against `L ∘ X` for `B'` with integrals against `X`
for `(e, x) ↦ B' e (L x)`. -/
theorem comp_of_intertwining {B' : E →L[ℝ] F' →L[ℝ] G'} (hA : IsControlProcess B X A 𝓕 P)
    (L : F →L[ℝ] F') (M : G →L[ℝ] G') (hM : ‖M‖ ≤ 1) (h : ∀ e x, B' e (L x) = M (B e x)) :
    IsControlProcess B' (fun t ω ↦ L (X t ω)) A 𝓕 P :=
  hA.of_ae_exists_norm_integral_le fun V ↦ ae_of_all _ fun ω t ↦ ⟨t, le_rfl, by
    have : (V ●[B'] fun t ω ↦ L (X t ω)) t ω = M ((V ●[B] X) t ω) := by
      simp only [SimpleProcess.integral_apply, ← map_sub, h, map_sum]
    rw [this]
    simpa using M.le_of_opNorm_le hM ((V ●[B] X) t ω)⟩

/-- A control process of `X` for the real integrands is a control process of `L ∘ X` for the real
integrands, for every continuous linear map `L` of norm at most `1`. -/
theorem continuousLinearMap_comp
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (L : F →L[ℝ] F') (hL : ‖L‖ ≤ 1) :
    IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F' →L[ℝ] F')
      (fun t ω ↦ L (X t ω)) A 𝓕 P :=
  hA.comp_of_intertwining L L hL fun e x ↦ by simp

/-! ### Algebra -/

/-- If `A` is a control process for `X`, so is `c A` for every constant `c ≥ 1`. -/
theorem const_mul (hA : IsControlProcess B X A 𝓕 P) {c : ℝ} (hc : 1 ≤ c) :
    IsControlProcess B X (fun t ω ↦ c * A t ω) 𝓕 P := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine hA.mono (fun t ↦ (hA.adapted t).const_mul c) (fun ω ↦ (hA.monotone ω).const_mul hc0)
    (fun ω ↦ (hA.isRightContinuous ω).const_smul c)
    (fun t ω ↦ le_mul_of_one_le_left (hA.nonneg t ω) hc) fun ω ↦ ?_
  rw [stieltjesMeasureOfMono_const_mul hc0]
  exact Measure.le_iff'.2 fun s ↦ le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hc)

/-- If `A` is a control process for `X`, then `|c| A` is a control process for `c • X`. -/
theorem smul (hA : IsControlProcess B X A 𝓕 P) (c : ℝ) :
    IsControlProcess B (c • X) (fun t ω ↦ |c| * A t ω) 𝓕 P where
  adapted t := (hA.adapted t).const_mul _
  nonneg t ω := mul_nonneg (abs_nonneg c) (hA.nonneg t ω)
  monotone ω := (hA.monotone ω).const_mul (abs_nonneg c)
  isRightContinuous ω := (hA.isRightContinuous ω).const_smul |c|
  lintegral_iSup_le V τ hτ := by
    have hc : ‖c‖ₑ ^ 2 = ENNReal.ofReal |c| ^ 2 := by rw [Real.eNorm_eq_ofReal_abs]
    simp_rw [controlNormSq_const_mul (abs_nonneg c), SimpleProcess.integral_smul_right,
      Pi.smul_apply, eNorm_smul, mul_pow, ← ENNReal.mul_iSup, hc]
    rw [lintegral_const_mul' _ _ (by simp)]
    gcongr
    exact hA.lintegral_iSup_le V hτ

/-- If `A` is a control process for `X`, it is a control process for `-X`. -/
theorem neg (hA : IsControlProcess B X A 𝓕 P) : IsControlProcess B (-X) A 𝓕 P := by
  simpa using hA.smul (-1)

/-- The processes `X` and `-X` have the same control processes. -/
@[simp]
theorem _root_.TauCeti.isControlProcess_neg_iff :
    IsControlProcess B (-X) A 𝓕 P ↔ IsControlProcess B X A 𝓕 P :=
  ⟨fun h ↦ by simpa using h.neg, neg⟩

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The supremum, strictly before a stopping time, of the squared norm of an elementary integral
against a right-continuous process is almost everywhere measurable. -/
private theorem aemeasurable_iSup_eNorm_integral_sq_lt (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (V : SimpleProcess E 𝓕) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2) P := by
  -- the process `f` is right-continuous, and vanishes from `τ` on
  let f (t : ι) (ω : Ω) : ℝ≥0∞ :=
    {ω | (t : WithTop ι) < τ ω}.indicator (fun ω ↦ ‖(V ●[B] X) t ω‖ₑ ^ 2) ω
  have hf_iSup (ω : Ω) :
      ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2 = ⨆ t, f t ω := by
    refine iSup_congr fun t ↦ ?_
    by_cases ht : (t : WithTop ι) < τ ω <;> simp [f, ht]
  have hf_meas (t : ι) : AEMeasurable (f t) P := by
    refine ((V.aestronglyMeasurable_integral hX t).eNorm.pow_const 2).indicator ?_
    simpa [compl_ofPred] using 𝓕.le t _ (hτ.measurableSet_le t).compl
  have hf_rc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (f · ω) (Ioi t) t := by
    filter_upwards [hX_rc] with ω hω t
    rcases lt_or_ge (t : WithTop ι) (τ ω) with ht | ht
    · have h_cont : IsRightContinuous fun s ↦ ‖(V ●[B] X) s ω‖ₑ ^ 2 :=
        (V.isRightContinuous_integral hω).continuous_comp
          ((ENNReal.continuous_pow 2).comp continuous_eNorm)
      refine (h_cont t).congr_of_eventuallyEq ?_ (by simp [f, ht])
      have h_mem : {s : ι | (s : WithTop ι) < τ ω} ∈ 𝓝 t := by
        cases hτω : τ ω with
        | top => simp
        | coe u => simpa [Iio_def] using Iio_mem_nhds (WithTop.coe_lt_coe.1 (hτω ▸ ht))
      filter_upwards [mem_nhdsWithin_of_mem_nhds h_mem] with s hs
      exact Set.indicator_of_mem (s := {ω | (s : WithTop ι) < τ ω}) hs _
    · have h_zero {s : ι} (hs : t ≤ s) : f s ω = 0 :=
        Set.indicator_of_notMem (s := {ω | (s : WithTop ι) < τ ω})
          (not_lt.2 (ht.trans (WithTop.coe_le_coe.2 hs))) _
      exact continuousWithinAt_const.congr (fun s hs ↦ h_zero (le_of_lt hs)) (h_zero le_rfl)
  -- exhaust the index by countably many intervals `(-∞, u n]`
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
  have h_exhaust (ω : Ω) : ⨆ t, f t ω = ⨆ n, ⨆ t ≤ u n, f t ω := by
    refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun n ↦ iSup₂_le fun t _ ↦ le_iSup (f · ω) t)
    obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
    exact le_iSup_of_le n (le_iSup₂_of_le t hn le_rfl)
  simp_rw [hf_iSup, h_exhaust]
  exact AEMeasurable.iSup fun n ↦ aemeasurable_iSup_le (fun t _ ↦ hf_meas t)
    (hf_rc.mono fun ω hω t _ ↦ hω t)

/-- **A criterion for control processes.** Let `A` be adapted, with nonnegative, nondecreasing and
right-continuous paths. If the elementary integrals against `X` satisfy the maximal inequality
`E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[∫_{(⊥, τ)} ‖V‖² dA]`, without the factor `A_{τ-}`, then `1 + A`
is a control process for `X`. -/
theorem one_add_of_lintegral_iSup_le (hA_adapted : Adapted 𝓕 A) (hA_nonneg : ∀ t ω, 0 ≤ A t ω)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (h : ∀ (V : SimpleProcess E 𝓕) {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2 ∂P ≤
        ∫⁻ ω, ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) ∂P) :
    IsControlProcess B X (fun t ω ↦ 1 + A t ω) 𝓕 P where
  adapted t := (hA_adapted t).const_add 1
  nonneg t ω := add_nonneg zero_le_one (hA_nonneg t ω)
  monotone ω := (hA_mono ω).const_add 1
  isRightContinuous ω := IsRightContinuous.const.add (hA_rc ω)
  lintegral_iSup_le V τ hτ := by
    refine (h V hτ).trans (lintegral_mono fun ω ↦ ?_)
    have h_meas : stieltjesMeasureOfMono (fun t ↦ 1 + A t ω) = stieltjesMeasureOfMono (A · ω) := by
      simpa [add_comm] using stieltjesMeasureOfMono_sub_const (A · ω) (-1)
    rw [h_meas]
    rcases eq_or_ne (τ ω) ⊥ with hω | hω
    · simp [hω]
    · refine le_mul_of_one_le_left zero_le (le_iSup₂_of_le ⊥ (bot_lt_iff_ne_bot.2 hω) ?_)
      exact ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right (hA_nonneg ⊥ ω))

section Add

variable [CompactIccSpace ι]

/-- If `A` is a control process for `X`, so is `A + C` for every adapted process `C` with
nonnegative, nondecreasing and right-continuous paths. -/
theorem add_right (hA : IsControlProcess B X A 𝓕 P) (hC_adapted : Adapted 𝓕 C)
    (hC_nonneg : ∀ t ω, 0 ≤ C t ω) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) :
    IsControlProcess B X (A + C) 𝓕 P := by
  refine hA.mono (hA.adapted.add hC_adapted) (fun ω ↦ (hA.monotone ω).add (hC_mono ω))
    (fun ω ↦ (hA.isRightContinuous ω).add (hC_rc ω))
    (fun t ω ↦ le_add_of_nonneg_right (hC_nonneg t ω)) fun ω ↦ ?_
  exact (Measure.le_add_right le_rfl).trans_eq ((hA.monotone ω).stieltjesMeasureOfMono_add
    (hA.isRightContinuous ω) (hC_mono ω) (hC_rc ω)).symm

/-- If `A` is a control process for `X`, so is `A + c` for every constant `c ≥ 0`. -/
theorem add_const (hA : IsControlProcess B X A 𝓕 P) {c : ℝ} (hc : 0 ≤ c) :
    IsControlProcess B X (fun t ω ↦ A t ω + c) 𝓕 P :=
  hA.add_right (C := fun _ _ ↦ c) (fun _ ↦ measurable_const) (fun _ _ ↦ hc)
    (fun _ ↦ monotone_const) (fun _ ↦ IsRightContinuous.const)

/-- If `A₁` is a control process for `X₁` and `A₂` is a control process for `X₂`, then
`2 (A₁ + A₂)` is a control process for `X₁ + X₂`. The regularity of `X₁` makes the suprema of its
elementary integrals measurable, without which their lower integrals need not be subadditive. -/
theorem add (hX₁_rc : ∀ᵐ ω ∂P, IsRightContinuous (X₁ · ω))
    (hX₁ : ∀ t, AEStronglyMeasurable (X₁ t) P) (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P)
    (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P) :
    IsControlProcess B (X₁ + X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P where
  adapted t := ((hA₁.adapted t).add (hA₂.adapted t)).const_mul 2
  nonneg t ω := mul_nonneg zero_le_two (add_nonneg (hA₁.nonneg t ω) (hA₂.nonneg t ω))
  monotone ω := ((hA₁.monotone ω).add (hA₂.monotone ω)).const_mul zero_le_two
  isRightContinuous ω :=
    ((hA₁.isRightContinuous ω).add (hA₂.isRightContinuous ω)).const_smul (2 : ℝ)
  lintegral_iSup_le V τ hτ := by
    let S (X : ι → Ω → F) (ω : Ω) : ℝ≥0∞ :=
      ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2
    have h_sup (ω : Ω) : S (X₁ + X₂) ω ≤ 2 * S X₁ ω + 2 * S X₂ ω := by
      refine iSup₂_le fun t ht ↦ ?_
      rw [SimpleProcess.integral_add_right, Pi.add_apply, Pi.add_apply]
      calc ‖(V ●[B] X₁) t ω + (V ●[B] X₂) t ω‖ₑ ^ 2
          ≤ (‖(V ●[B] X₁) t ω‖ₑ + ‖(V ●[B] X₂) t ω‖ₑ) ^ 2 := by gcongr; exact eNorm_add_le _ _
        _ ≤ 2 * (‖(V ●[B] X₁) t ω‖ₑ ^ 2 + ‖(V ●[B] X₂) t ω‖ₑ ^ 2) := by
          have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖(V ●[B] X₁) t ω‖ₑ
            ‖(V ●[B] X₂) t ω‖ₑ one_le_two
          rwa [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two,
            ENNReal.rpow_two, ENNReal.rpow_two] at h
        _ ≤ 2 * S X₁ ω + 2 * S X₂ ω := by
          rw [mul_add]
          gcongr
          · exact le_iSup₂_of_le t ht le_rfl
          · exact le_iSup₂_of_le t ht le_rfl
    have h_control := controlNormSq_add_controlNormSq_le (P := P) (τ := τ)
      (ae_of_all _ fun ω t ↦ hA₁.nonneg t ω) (ae_of_all _ hA₁.monotone)
      (ae_of_all _ hA₁.isRightContinuous) (ae_of_all _ fun ω t ↦ hA₂.nonneg t ω)
      (ae_of_all _ hA₂.monotone) (ae_of_all _ hA₂.isRightContinuous) V
    calc ∫⁻ ω, S (X₁ + X₂) ω ∂P
        ≤ ∫⁻ ω, 2 * S X₁ ω + 2 * S X₂ ω ∂P := lintegral_mono h_sup
      _ = 2 * ∫⁻ ω, S X₁ ω ∂P + 2 * ∫⁻ ω, S X₂ ω ∂P := by
        rw [lintegral_add_left' ((aemeasurable_iSup_eNorm_integral_sq_lt hX₁ hX₁_rc V hτ).const_mul
          2), lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * controlNormSq P A₁ τ V + 2 * controlNormSq P A₂ τ V := by
        gcongr
        exacts [hA₁.lintegral_iSup_le V hτ, hA₂.lintegral_iSup_le V hτ]
      _ ≤ 2 ^ 2 * controlNormSq P (A₁ + A₂) τ V := by
        rw [← mul_add]
        gcongr
        norm_num
      _ = controlNormSq P (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) τ V := by
        simpa using (controlNormSq_const_mul (P := P) (A := A₁ + A₂) (τ := τ) zero_le_two V).symm

/-- If `A₁` is a control process for `X₁` and `A₂` is a control process for `X₂`, then
`2 (A₁ + A₂)` is a control process for `X₁ - X₂`. -/
theorem sub (hX₁_rc : ∀ᵐ ω ∂P, IsRightContinuous (X₁ · ω))
    (hX₁ : ∀ t, AEStronglyMeasurable (X₁ t) P) (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P)
    (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P) :
    IsControlProcess B (X₁ - X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hA₁.add hX₁_rc hX₁ hA₂.neg

end Add

end IsControlProcess

end TauCeti
