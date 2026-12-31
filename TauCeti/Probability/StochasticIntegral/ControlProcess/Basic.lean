/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.LeftValue
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.Probability.Kernel.Stieltjes
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.Stieltjes
import TauCeti.Probability.Process.Stopping

/-!
# Control processes

A *control process* of a process `X : ι → Ω → F`, for a continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G`, is an adapted process `A` with nonnegative, nondecreasing and
right-continuous paths which bounds the elementary integrals against `X` in `L²`, strictly before
every stopping time `τ`: for every simple process `V`,
`E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`.
Here `A_{τ-} = sup_{t < τ} A_t` is the left value `TauCeti.leftValue A τ`, and `dA` is the Stieltjes
measure of the paths of `A`. Both sides are lower Lebesgue integrals with values in `[0, ∞]`, so
nothing has to be integrable.

The left value and the open interval are essential. If `τ` is the first time at which `A` reaches a
level `k`, then `A_{τ-} ≤ k` and `(⊥, τ)` has `dA`-mass at most `k`, even when `A` jumps above `k`
at `τ`. Thus control processes localize integrators whose jumps are not integrable. They are the
tool with which the stochastic integral is extended from simple to predictable processes.

## Main definitions

* `MeasureTheory.Measure.controlNormSq P A τ V`: the squared control seminorm
  `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`.
* `ContinuousLinearMap.IsControlProcess B X A 𝓕 P`: `A` is a control process of `X` for `B`.

## Main statements

* `MeasureTheory.Measure.controlNormSq_mono_process`, `controlNormSq_mono_right`,
  `controlNormSq_smul`, `controlNormSq_const_mul`: the squared control seminorm is monotone in the
  norm of the process and in the time, and homogeneous of degree `2` in the process and in the
  control.
* `Filter.Tendsto.controlNormSq_of_le`: convergence to `0` at a random time gives
  convergence to `0` at every smaller random time.
* `MeasureTheory.Measure.controlNormSq_le_of_le`: it increases with the control `A` when both the
  paths of `A` and their Stieltjes measures increase.
* `MeasureTheory.Measure.controlNormSq_add_controlNormSq_le`: it is superadditive in the control,
  for controls with nonnegative, nondecreasing and right-continuous paths.
* `MeasureTheory.Measure.controlNormSq_le_of_forall_le`: its bound at a random time strictly before
  which the control and the process are bounded.
* `MeasureTheory.Measure.controlNormSq_add_le`, `controlNormSq_sub_le`: the squared control seminorm
  of a sum is at most twice the sum of the squared control seminorms, and the corresponding
  triangle inequality for differences. Only the norms of the processes have to be jointly
  measurable.
* `MeasureTheory.Measure.tendsto_controlNormSq_add`: if the squared control seminorms of two
  families of processes tend to `0`, then so do those of the sums.
* `ContinuousLinearMap.IsControlProcess.eLpNorm_iSup_integral_sq_le`: the defining inequality of a
  control process, for the `L²` seminorm of the maximal function of an elementary integral.
* `ContinuousLinearMap.IsControlProcess.controlNormSq_add_le`, `controlNormSq_sub_le`:
  triangle inequalities for the squared control seminorms of predictable processes at stopping
  times.
* `MeasureTheory.Measure.lintegral_iSup_le_controlNormSq_const_mul`: for `c ≥ 0`, a bound along
  almost every path by `c² A_t ∫_{(⊥, t]} ‖V‖² dA` at the times `t < τ` gives a maximal inequality
  with the squared control seminorm of `V` for `c A`.
* `MeasureTheory.lintegral_iSup_lt_sq_le_of_forall_eLpNorm_min_le`: a maximal inequality in `L²`
  strictly before the minimum of `τ` and of each time of a localizing sequence holds strictly
  before `τ`.
* `ContinuousLinearMap.IsControlProcess.mono`, `add_right`, `add_const`, `const_mul`: a control
  process can be replaced by an adapted process with nondecreasing and right-continuous paths, if
  its values and the Stieltjes measures of its paths are larger.
* `ContinuousLinearMap.IsControlProcess.of_le`: a control process for a filtration is one for every
  smaller filtration to which it is adapted.
* `ContinuousLinearMap.IsControlProcess.smul`, `neg`, `add`, `sub`: control processes of linear
  combinations. For sums and differences, one of the integrators must have almost surely
  right-continuous paths and almost everywhere strongly measurable values.
* `ContinuousLinearMap.IsControlProcess.of_ae_exists_norm_integral_le_mul`: a comparison of
  elementary integrals along the paths, up to a factor `c`, transfers control processes from one
  integrator to another, with the factor `c`. The case `c = 1`,
  `IsControlProcess.of_ae_exists_norm_integral_le`, gives the dependence on the increments only
  (`IsControlProcess.congr`) and the stability under stopping at any random time
  (`IsControlProcess.stoppedProcess`, `IsControlProcess.stopIndicator`).
* `ContinuousLinearMap.IsControlProcess.comp_of_intertwining`, `continuousLinearMap_comp`: control
  processes of the images of an integrator by continuous linear maps.
* `MeasureTheory.Adapted.isControlProcess_one_add_of_lintegral_iSup_le`: for an adapted process `A`
  with nonnegative, nondecreasing and right-continuous paths, a maximal inequality without the
  factor `A_{τ-}` makes `1 + A` a control process.
* `MeasureTheory.Adapted.isControlProcess_of_norm_sub_le`: for such a process `A`, if its increments
  dominate those of `X`, that is `‖X_t - X_s‖ ≤ A_t - A_s` for `s ≤ t`, then `‖B‖ A` is a control
  process of `X`. This applies without computing a variation, for instance to a process with
  Lipschitz paths or to a process in discrete time.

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
`IsControlProcess.of_ae_exists_norm_integral_le_mul`, and the control process of a sum from the
superadditivity of the squared control seminorm. The statements of `controlNormSq_add_le` and
`controlNormSq_sub_le` are adapted from `Construction.lean` in `BrownianMotion/Integral/`, by the
same author, with a proof that does not use the measurability of the left value.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

variable {ι Ω E E' F F' G G' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

namespace MeasureTheory.Measure

/-! ### The squared control seminorm -/

variable [ENorm E] [ENorm E']
  {A A' : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {V : ι → Ω → E}

/-- The **squared control seminorm** `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]` of a process `V`, for a real
process `A` and a random time `τ`. Here `A_{τ-}` is the left value `leftValue A τ`, and `dA` is the
Stieltjes measure of the path of `A`, which is `0` if the path is not monotone and right-continuous.
Both integrals are lower Lebesgue integrals: no measurability is required. -/
noncomputable def controlNormSq (P : Measure Ω) (A : ι → Ω → ℝ) (τ : Ω → WithTop ι)
    (V : ι → Ω → E) : ℝ≥0∞ :=
  ∫⁻ ω, leftValue A τ ω *
    ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (A · ω)) ∂P

/-- Unfolding `controlNormSq`. -/
theorem controlNormSq_def (P : Measure Ω) (A : ι → Ω → ℝ) (τ : Ω → WithTop ι) (V : ι → Ω → E) :
    P.controlNormSq A τ V =
      ∫⁻ ω, leftValue A τ ω *
        ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) ∂P :=
  (rfl)

/-- The squared control seminorm is monotone in the norm of the process. Only the times strictly
between `⊥` and `τ` matter, and only almost every path. -/
theorem controlNormSq_mono_process {W : ι → Ω → E'}
    (h : ∀ᵐ ω ∂P, ∀ t : ι, ⊥ < t → (t : WithTop ι) < τ ω → ‖V t ω‖ₑ ≤ ‖W t ω‖ₑ) :
    P.controlNormSq A τ V ≤ P.controlNormSq A τ W := by
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hω
  refine mul_le_mul' le_rfl ?_
  refine setLIntegral_mono'
    (measurableSet_Ioi.inter (measurableSet_Iio.preimage WithTop.measurable_coe)) fun s hs ↦ ?_
  gcongr
  exact hω s hs.1 hs.2

/-- The squared control seminorm depends only on the norm of the process, at the times strictly
between `⊥` and `τ` and on almost every path. -/
theorem controlNormSq_congr_eNorm {W : ι → Ω → E'}
    (h : ∀ᵐ ω ∂P, ∀ t : ι, ⊥ < t → (t : WithTop ι) < τ ω → ‖V t ω‖ₑ = ‖W t ω‖ₑ) :
    P.controlNormSq A τ V = P.controlNormSq A τ W :=
  le_antisymm (controlNormSq_mono_process (h.mono fun _ hω t h₁ h₂ ↦ (hω t h₁ h₂).le))
    (controlNormSq_mono_process (h.mono fun _ hω t h₁ h₂ ↦ (hω t h₁ h₂).ge))

/-- The squared control seminorm is monotone in the random time. -/
theorem controlNormSq_mono_right (h : τ ≤ᵐ[P] σ) (V : ι → Ω → E) :
    P.controlNormSq A τ V ≤ P.controlNormSq A σ V := by
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hω
  exact mul_le_mul' (leftValue_mono_right hω)
    (lintegral_mono_set fun _ hs ↦ ⟨hs.1, hs.2.trans_le hω⟩)

/-- If the squared control seminorms of processes `U n` tend to `0` at a random time `σ`, then they
tend to `0` at every random time which is almost surely at most `σ`. -/
theorem _root_.Filter.Tendsto.controlNormSq_of_le {κ : Type*} {l : Filter κ} {U : κ → ι → Ω → E}
    (hU : Tendsto (fun n ↦ P.controlNormSq A σ (U n)) l (𝓝 0)) (h : τ ≤ᵐ[P] σ) :
    Tendsto (fun n ↦ P.controlNormSq A τ (U n)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ ↦ zero_le)
    fun n ↦ controlNormSq_mono_right h (U n)

/-- Comparison of the squared control seminorms of two controls `A` and `A'`: on almost every path,
`A` must be at most `A'` and its Stieltjes measure at most that of `A'`. -/
theorem controlNormSq_le_of_le (h_le : ∀ᵐ ω ∂P, ∀ t, A t ω ≤ A' t ω)
    (h_meas : ∀ᵐ ω ∂P, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω))
    (V : ι → Ω → E) : P.controlNormSq A τ V ≤ P.controlNormSq A' τ V := by
  refine lintegral_mono_ae ?_
  filter_upwards [h_le, h_meas] with ω hω hω'
  refine mul_le_mul' (leftValue_mono fun t _ ↦ hω t) ?_
  gcongr

/-- The squared control seminorm of the zero process is `0`. -/
@[simp]
theorem controlNormSq_zero {H : Type*} [TopologicalSpace H] [ESeminormedAddMonoid H] :
    P.controlNormSq A τ (0 : ι → Ω → H) = 0 := by
  simp [controlNormSq]

/-- The squared control seminorm is homogeneous of degree `2` in the process. -/
theorem controlNormSq_smul {𝕜 H : Type*} [NormedField 𝕜] [SeminormedAddCommGroup H]
    [NormedSpace 𝕜 H] (c : 𝕜) (V : ι → Ω → H) :
    P.controlNormSq A τ (c • V) = ‖c‖ₑ ^ 2 * P.controlNormSq A τ V := by
  have hc : ‖c‖ₑ ^ 2 ≠ ∞ := by simp
  simp only [controlNormSq, Pi.smul_apply, eNorm_smul, mul_pow]
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

/-- Multiplying the control by `c ≥ 0` multiplies the squared control seminorm by `c ^ 2`. -/
theorem controlNormSq_const_mul {c : ℝ} (hc : 0 ≤ c) (V : ι → Ω → E) :
    P.controlNormSq (fun t ω ↦ c * A t ω) τ V =
      ENNReal.ofReal c ^ 2 * P.controlNormSq A τ V := by
  rw [controlNormSq, controlNormSq, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun ω ↦ ?_
  rw [leftValue_const_mul hc, stieltjesMeasureOfMono_const_mul hc, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]
  ring

/-- Let `c ≥ 0`. If on almost every path `Y_t ≤ c² A_t ∫_{(⊥, t]} ‖V‖² dA` for all `t < τ`, then
`E[sup_{t < τ} Y_t]` is at most the squared control seminorm of `V` for `c A`. -/
theorem lintegral_iSup_le_controlNormSq_const_mul {Y : ι → Ω → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Y t ω ≤ ENNReal.ofReal c ^ 2 * ENNReal.ofReal (A t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω)) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), Y t ω ∂P ≤
      P.controlNormSq (fun t ω ↦ c * A t ω) τ V := by
  rw [controlNormSq_const_mul hc, controlNormSq_def, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hω
  refine iSup₂_le fun t ht ↦ (hω t ht).trans ?_
  rw [mul_assoc]
  gcongr
  · exact le_leftValue ht
  · exact fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩

/-- The squared control seminorm is superadditive in the control, for controls with almost surely
nonnegative, nondecreasing and right-continuous paths. -/
theorem controlNormSq_add_controlNormSq_le [CompactIccSpace ι]
    (hA : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω) (hA_mono : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hA_rc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω)) (hA' : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A' t ω)
    (hA'_mono : ∀ᵐ ω ∂P, Monotone (A' · ω)) (hA'_rc : ∀ᵐ ω ∂P, IsRightContinuous (A' · ω))
    (V : ι → Ω → E) :
    P.controlNormSq A τ V + P.controlNormSq A' τ V ≤ P.controlNormSq (A + A') τ V := by
  refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [hA, hA_mono, hA_rc, hA', hA'_mono, hA'_rc] with ω h h_mono h_rc h' h'_mono h'_rc
  have h_add : stieltjesMeasureOfMono ((A + A') · ω) =
      stieltjesMeasureOfMono (A · ω) + stieltjesMeasureOfMono (A' · ω) :=
    h_mono.stieltjesMeasureOfMono_add h_rc h'_mono h'_rc
  rw [h_add, Measure.restrict_add, lintegral_add_measure, mul_add]
  gcongr
  · exact leftValue_mono fun t _ ↦ le_add_of_nonneg_right (h' t)
  · exact leftValue_mono fun t _ ↦ le_add_of_nonneg_left (h t)

/-- If, on almost every path, `A_⊥ ≥ 0`, and `A ≤ a` and `‖V‖ ≤ c` strictly before `τ`, then the
squared control seminorm of `V` at `τ` is at most `c ^ 2 * a ^ 2 * P univ`. -/
theorem controlNormSq_le_of_forall_le (hA_nonneg : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω)
    {τ : Ω → WithTop ι} {a c : ℝ≥0∞}
    (hA : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → ENNReal.ofReal (A t ω) ≤ a)
    (hV : ∀ᵐ ω ∂P, ∀ t : ι, ⊥ < t → (t : WithTop ι) < τ ω → ‖V t ω‖ₑ ≤ c) :
    P.controlNormSq A τ V ≤ c ^ 2 * a ^ 2 * P univ := by
  rw [controlNormSq_def, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hA_nonneg, hA, hV] with ω h_nonneg hAω hVω
  have h_int : ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (A · ω)) ≤ c ^ 2 * a := by
    calc _ ≤ ∫⁻ _ in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, c ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) :=
        setLIntegral_mono measurable_const fun s hs ↦ by gcongr; exact hVω s hs.1 hs.2
      _ ≤ c ^ 2 * a := by
        rw [setLIntegral_const]
        gcongr
        exact (stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le_leftValue h_nonneg τ).trans
          (leftValue_le_iff.2 hAω)
  calc _ ≤ a * (c ^ 2 * a) := mul_le_mul' (leftValue_le_iff.2 hAω) h_int
    _ = c ^ 2 * a ^ 2 := by ring

section Triangle

variable {H : Type*} [SeminormedAddCommGroup H] {U V W : ι → Ω → H}

/-- The squared control seminorm of a sum is at most twice the sum of the squared control
seminorms. Only the norms of the processes have to be jointly measurable, and the left value of `A`
need not be measurable. -/
theorem controlNormSq_add_le (P : Measure Ω)
    (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)) (hτ : Measurable τ)
    (hU : Measurable fun p : ι × Ω ↦ ‖U p.1 p.2‖ₑ) (hW : Measurable fun p : ι × Ω ↦ ‖W p.1 p.2‖ₑ) :
    P.controlNormSq A τ (U + W) ≤ 2 * P.controlNormSq A τ U + 2 * P.controlNormSq A τ W := by
  have hD : MeasurableSet {p : ι × Ω | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2} :=
    (measurable_fst measurableSet_Ioi).inter
      (measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd))
  have h_meas {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) :
      AEMeasurable (fun ω ↦ ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω))) P :=
    (hf.setLIntegral_stieltjesMeasureOfMono hA hD).aemeasurable
  rw [← mul_add, controlNormSq_def P A τ U, controlNormSq_def P A τ W,
    ← lintegral_mul_add _ (h_meas (hU.pow_const 2)) (h_meas (hW.pow_const 2)),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [mul_left_comm (2 : ℝ≥0∞)]
  gcongr
  simpa using lintegral_enorm_sub_sq_le_two_mul (f := (U · ω)) (g := fun s ↦ -W s ω) (h := 0)
    (by simpa [comp_def] using ((hU.pow_const 2).comp measurable_prodMk_right).aemeasurable)

/-- The triangle inequality for the squared control seminorm, with a factor `2`: the distance of
`U` to `W` is bounded by their distances to `V`. Only the norms of `U - V` and `W - V` have to be
jointly measurable. -/
theorem controlNormSq_sub_le (P : Measure Ω)
    (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)) (hτ : Measurable τ)
    (hUV : Measurable fun p : ι × Ω ↦ ‖U p.1 p.2 - V p.1 p.2‖ₑ)
    (hWV : Measurable fun p : ι × Ω ↦ ‖W p.1 p.2 - V p.1 p.2‖ₑ) :
    P.controlNormSq A τ (U - W) ≤
      2 * P.controlNormSq A τ (U - V) + 2 * P.controlNormSq A τ (W - V) := by
  rw [← sub_add_sub_cancel U V W]
  refine (P.controlNormSq_add_le (U := U - V) (W := V - W) hA hτ hUV
    (by simpa only [Pi.sub_apply, eNorm_sub_rev] using hWV)).trans_eq ?_
  rw [controlNormSq_congr_eNorm (V := V - W) (W := W - V)
    (ae_of_all _ fun ω t _ _ ↦ eNorm_sub_rev _ _)]

/-- If the squared control seminorms of the processes `U n` and `V n` tend to `0`, then so do those
of `U n + V n`. Only the norms of the processes have to be jointly measurable. -/
theorem tendsto_controlNormSq_add (P : Measure Ω)
    (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)) (hτ : Measurable τ)
    {κ : Type*} {l : Filter κ} {U V : κ → ι → Ω → H}
    (hU : ∀ n, Measurable fun p : ι × Ω ↦ ‖U n p.1 p.2‖ₑ)
    (hV : ∀ n, Measurable fun p : ι × Ω ↦ ‖V n p.1 p.2‖ₑ)
    (hU_lim : Tendsto (fun n ↦ P.controlNormSq A τ (U n)) l (𝓝 0))
    (hV_lim : Tendsto (fun n ↦ P.controlNormSq A τ (V n)) l (𝓝 0)) :
    Tendsto (fun n ↦ P.controlNormSq A τ (U n + V n)) l (𝓝 0) := by
  have h_upper := (ENNReal.Tendsto.const_mul (a := 2) hU_lim (.inr ENNReal.ofNat_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := 2) hV_lim (.inr ENNReal.ofNat_ne_top))
  rw [mul_zero, add_zero] at h_upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper (fun _ ↦ zero_le)
    fun n ↦ P.controlNormSq_add_le hA hτ (hU n) (hV n)

end Triangle

end MeasureTheory.Measure

/-! ### Maximal inequalities along a localizing sequence -/

/-- **Fatou's lemma for maximal functions.** Let `ρ k` be random times such that almost surely every
time `t` is strictly before `ρ k` for `k` large enough. If the squared `L²` seminorms of the
suprema of `f` strictly before `τ ∧ ρ k` are at most `C`, then `E[sup_{t < τ} f_t²] ≤ C`. No
measurability is assumed, since the `L²` seminorm of a function which is not almost everywhere
measurable is `∞`. -/
theorem MeasureTheory.lintegral_iSup_lt_sq_le_of_forall_eLpNorm_min_le {ι Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ι → Ω → ℝ≥0∞} {τ : Ω → WithTop ι}
    {ρ : ℕ → Ω → WithTop ι} {C : ℝ≥0∞}
    (hρ : ∀ᵐ ω ∂P, ∀ t : ι, ∀ᶠ k in atTop, (t : WithTop ι) < ρ k ω)
    (h : ∀ k, eLpNorm (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)), f t ω) 2 P ^ 2 ≤
      C) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω ^ 2 ∂P ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  let g (k : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)), f t ω
  have hg (k : ℕ) : AEMeasurable (g k) P :=
    (aestronglyMeasurable_of_eLpNorm_lt_top ((ENNReal.pow_lt_top_iff.1
      ((h k).trans_lt hC.lt_top)).resolve_right two_ne_zero)).aemeasurable
  calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun k ↦ g k ω ^ 2) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hρ] with ω hω
        refine iSup₂_le fun t ht ↦ le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hω t] with k hk
        gcongr
        exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)) ↦ f t ω) t
          (lt_min ht hk)
    _ ≤ liminf (fun k ↦ ∫⁻ ω, g k ω ^ 2 ∂P) atTop :=
        lintegral_liminf_le' fun k ↦ (hg k).pow_const 2
    _ ≤ C := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans ((eLpNorm_two_sq_eq_lintegral_sq (hg k)).symm.trans_le (h k))

namespace ContinuousLinearMap

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G} {X X₁ X₂ : ι → Ω → F} {A A' A₁ A₂ C : ι → Ω → ℝ}

/-- `A` is a **control process** of `X` for the continuous bilinear map `B`: an adapted process with
nonnegative, nondecreasing and right-continuous paths such that, for every simple process `V` and
every stopping time `τ`, `E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. The
right-hand side is `P.controlNormSq A τ V`; both sides are lower Lebesgue integrals. -/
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
      P.controlNormSq A τ V

/-- `0` is a control process of every process constant in time. -/
theorem isControlProcess_const_zero (B : E →L[ℝ] F →L[ℝ] G) (c : Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : B.IsControlProcess (fun _ ↦ c) 0 𝓕 P where
  adapted _ := measurable_const
  nonneg _ _ := le_rfl
  monotone _ := monotone_const
  isRightContinuous _ := IsRightContinuous.const
  lintegral_iSup_le V τ _ := by simp

namespace IsControlProcess

/-- Let `A` be a control process of `X`, and `A'` an adapted process with nondecreasing and
right-continuous paths. If `A ≤ A'` and the paths of `A'` have larger Stieltjes measures than those
of `A`, then `A'` is a control process of `X`. -/
theorem mono (hA : B.IsControlProcess X A 𝓕 P) (hA'_adapted : Adapted 𝓕 A')
    (hA'_mono : ∀ ω, Monotone (A' · ω)) (hA'_rc : ∀ ω, IsRightContinuous (A' · ω))
    (h_le : ∀ t ω, A t ω ≤ A' t ω)
    (h_meas : ∀ ω, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω)) :
    B.IsControlProcess X A' 𝓕 P where
  adapted := hA'_adapted
  nonneg t ω := (hA.nonneg t ω).trans (h_le t ω)
  monotone := hA'_mono
  isRightContinuous := hA'_rc
  lintegral_iSup_le V _ hτ := (hA.lintegral_iSup_le V hτ).trans <|
    Measure.controlNormSq_le_of_le (ae_of_all _ fun ω t ↦ h_le t ω) (ae_of_all _ h_meas) V

/-- A control process of `X` for a filtration `𝓕` is a control process of `X` for every smaller
filtration to which it is adapted. -/
theorem of_le {𝓖 : Filtration ι mΩ} (hA : B.IsControlProcess X A 𝓕 P) (h : 𝓖 ≤ 𝓕)
    (hA_adapted : Adapted 𝓖 A) : B.IsControlProcess X A 𝓖 P where
  adapted := hA_adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le V τ hτ := by
    simpa only [SimpleProcess.coe_ofLE, SimpleProcess.integral_ofLE] using
      hA.lintegral_iSup_le (V.ofLE h) (hτ.mono_filtration h)

/-- **Transfer of control processes.** Let `c ≥ 0`. If the elementary integrals of every simple
process against `Y` are bounded, along almost every path, by `c` times values of its elementary
integrals against `X` at earlier or equal times, and `A` is a control process of `X`, then `c A` is
a control process of `Y`. The two integrators may have different values and be paired by different
bilinear maps. -/
theorem of_ae_exists_norm_integral_le_mul {B' : E →L[ℝ] F' →L[ℝ] G'} {Y : ι → Ω → F'}
    (hA : B.IsControlProcess X A 𝓕 P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ V : SimpleProcess E 𝓕, ∀ᵐ ω ∂P, ∀ t, ∃ s ≤ t,
      ‖(V ●[B'] Y) t ω‖ ≤ c * ‖(V ●[B] X) s ω‖) :
    B'.IsControlProcess Y (fun t ω ↦ c * A t ω) 𝓕 P where
  adapted t := (hA.adapted t).const_mul c
  nonneg t ω := mul_nonneg hc (hA.nonneg t ω)
  monotone ω := (hA.monotone ω).const_mul hc
  isRightContinuous ω := (hA.isRightContinuous ω).const_smul c
  lintegral_iSup_le V τ hτ := by
    rw [Measure.controlNormSq_const_mul hc]
    refine le_trans ?_ (mul_le_mul_right (hA.lintegral_iSup_le V hτ) _)
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [h V] with ω hω
    refine iSup₂_le fun t ht ↦ ?_
    obtain ⟨s, hst, hs⟩ := hω t
    calc ‖(V ●[B'] Y) t ω‖ₑ ^ 2
        ≤ (ENNReal.ofReal c * ‖(V ●[B] X) s ω‖ₑ) ^ 2 := by
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal hs
      _ ≤ _ := by
          rw [mul_pow]
          gcongr
          exact le_iSup₂_of_le s ((WithTop.coe_le_coe.2 hst).trans_lt ht) le_rfl

/-- The case `c = 1` of `of_ae_exists_norm_integral_le_mul`: if the elementary integrals of every
simple process against `Y` are bounded, along almost every path, by values of its elementary
integrals against `X` at earlier or equal times, then a control process of `X` is a control process
of `Y`. -/
theorem of_ae_exists_norm_integral_le {B' : E →L[ℝ] F' →L[ℝ] G'} {Y : ι → Ω → F'}
    (hA : B.IsControlProcess X A 𝓕 P)
    (h : ∀ V : SimpleProcess E 𝓕, ∀ᵐ ω ∂P, ∀ t, ∃ s ≤ t,
      ‖(V ●[B'] Y) t ω‖ ≤ ‖(V ●[B] X) s ω‖) :
    B'.IsControlProcess Y A 𝓕 P := by
  simpa only [one_mul] using
    hA.of_ae_exists_norm_integral_le_mul zero_le_one (by simpa only [one_mul] using h)

/-! ### The maximal inequality and the triangle inequalities -/

/-- The defining inequality of a control process, for the `L²` seminorm of the maximal function of
an elementary integral. -/
theorem eLpNorm_iSup_integral_sq_le (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (U : SimpleProcess E 𝓕) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    eLpNorm (fun ω ↦ ⨆ t ∈ {t : ι | (t : WithTop ι) < τ ω}, ‖(U ●[B] X) t ω‖ₑ) 2 P ^ 2 ≤
      P.controlNormSq A τ U := by
  have h_meas : AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(U ●[B] X) t ω‖ₑ)
      P := by
    simpa only [← ENNReal.iSup_pow_of_ne_zero two_ne_zero,
      ENNReal.pow_rpow_inv_natCast two_ne_zero] using
      (U.aemeasurable_iSup_lt_eNorm_integral_sq hX hX_rc hτ).pow_const ((2 : ℕ)⁻¹ : ℝ)
  refine (eLpNorm_two_sq_eq_lintegral_sq h_meas).trans_le ?_
  simpa only [ENNReal.iSup_pow_of_ne_zero two_ne_zero] using hA.lintegral_iSup_le U hτ

section Triangle

variable [CompactIccSpace ι] {H : Type*} [SeminormedAddCommGroup H] {τ : Ω → WithTop ι}

/-- The Stieltjes measures of the paths of a control process depend measurably on `ω`. -/
theorem measurable_stieltjesMeasureOfMono (hA : B.IsControlProcess X A 𝓕 P) :
    Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω) :=
  TauCeti.measurable_stieltjesMeasureOfMono (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl)
    hA.monotone hA.isRightContinuous

/-- The squared control seminorm at a stopping time of a sum of predictable processes is at most
twice the sum of their squared control seminorms. -/
theorem controlNormSq_add_le (hA : B.IsControlProcess X A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    {U V : ι → Ω → H} (hU : IsStronglyPredictable 𝓕 U) (hV : IsStronglyPredictable 𝓕 V) :
    P.controlNormSq A τ (U + V) ≤ 2 * P.controlNormSq A τ U + 2 * P.controlNormSq A τ V :=
  P.controlNormSq_add_le hA.measurable_stieltjesMeasureOfMono hτ.measurable'
    (hU.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm
    (hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm

/-- The triangle inequality, with a factor `2`, for the squared control seminorms at a stopping
time of differences of predictable processes. -/
theorem controlNormSq_sub_le (hA : B.IsControlProcess X A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    {U V W : ι → Ω → H} (hU : IsStronglyPredictable 𝓕 U) (hV : IsStronglyPredictable 𝓕 V)
    (hW : IsStronglyPredictable 𝓕 W) :
    P.controlNormSq A τ (U - W) ≤
      2 * P.controlNormSq A τ (U - V) + 2 * P.controlNormSq A τ (W - V) :=
  P.controlNormSq_sub_le hA.measurable_stieltjesMeasureOfMono hτ.measurable'
    ((hU.sub hV).stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm
    ((hW.sub hV).stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm

end Triangle

/-! ### Increments, stopping and linear maps -/

/-- Control processes depend only on the increments of the integrator: a control process of `X` is
a control process of every `Y` such that `Y - Y_⊥` and `X - X_⊥` are indistinguishable. -/
theorem congr {Y : ι → Ω → F} (hA : B.IsControlProcess X A 𝓕 P)
    (h : (fun t ω ↦ X t ω - X ⊥ ω) ≡ᵐ[P] fun t ω ↦ Y t ω - Y ⊥ ω) :
    B.IsControlProcess Y A 𝓕 P :=
  hA.of_ae_exists_norm_integral_le fun V ↦ h.mono fun _ hω t ↦
    ⟨t, le_rfl, (congrArg _ (V.integral_apply_eq_of_sub_bot fun s _ ↦ hω s)).ge⟩

/-- A control process of `X` is a control process of the stopped process `X^τ`, for every random
time `τ`. -/
theorem stoppedProcess (hA : B.IsControlProcess X A 𝓕 P) (τ : Ω → WithTop ι) :
    B.IsControlProcess (stoppedProcess X τ) A 𝓕 P :=
  hA.of_ae_exists_norm_integral_le fun V ↦ ae_of_all _ fun ω t ↦
    ⟨(min (t : WithTop ι) (τ ω)).untopA, WithTop.untopA_le (min_le_left _ _), by
      rw [← SimpleProcess.stoppedProcess_integral, MeasureTheory.stoppedProcess]⟩

/-- A control process of `X` is a control process of `1_{τ > ⊥} X^τ`, for every random time `τ`. -/
theorem stopIndicator (hA : B.IsControlProcess X A 𝓕 P) (τ : Ω → WithTop ι) :
    B.IsControlProcess (stopIndicator τ X) A 𝓕 P :=
  hA.of_ae_exists_norm_integral_le fun V ↦ ae_of_all _ fun ω t ↦
    ⟨(min (t : WithTop ι) (τ ω)).untopA, WithTop.untopA_le (min_le_left _ _), by
      rw [← SimpleProcess.stopIndicator_integral, stopIndicator_apply]
      split_ifs <;> simp⟩

/-- **Images by linear maps.** Let `L : F →L[ℝ] F'` and `M : G →L[ℝ] G'` intertwine `B` and `B'`,
with `‖M‖ ≤ c`. If `A` is a control process of `X` for `B`, then `c A` is a control process of
`L ∘ X` for `B'`. In particular this holds for `c = ‖M‖`. With `M` the identity and `c = 1`, this
compares integrals against `L ∘ X` for `B'` with integrals against `X` for
`(e, x) ↦ B' e (L x)`. -/
theorem comp_of_intertwining {B' : E →L[ℝ] F' →L[ℝ] G'} (hA : B.IsControlProcess X A 𝓕 P)
    (L : F →L[ℝ] F') (M : G →L[ℝ] G') {c : ℝ} (hM : ‖M‖ ≤ c)
    (h : ∀ e x, B' e (L x) = M (B e x)) :
    B'.IsControlProcess (fun t ω ↦ L (X t ω)) (fun t ω ↦ c * A t ω) 𝓕 P :=
  hA.of_ae_exists_norm_integral_le_mul ((norm_nonneg M).trans hM) fun V ↦
    ae_of_all _ fun ω t ↦ ⟨t, le_rfl, by
    have : (V ●[B'] fun t ω ↦ L (X t ω)) t ω = M ((V ●[B] X) t ω) := by
      simp only [SimpleProcess.integral_apply, ← map_sub, h, map_sum]
    rw [this]
    exact M.le_of_opNorm_le hM _⟩

/-- A control process of `X` for the real integrands is a control process of `L ∘ X` for the real
integrands, for every continuous linear map `L` of norm at most `1`. -/
theorem continuousLinearMap_comp
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (L : F →L[ℝ] F') (hL : ‖L‖ ≤ 1) :
    IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F' →L[ℝ] F')
      (fun t ω ↦ L (X t ω)) A 𝓕 P := by
  simpa only [one_mul] using hA.comp_of_intertwining L L hL fun e x ↦ by simp

/-! ### Algebra -/

/-- If `A` is a control process for `X`, so is `c A` for every constant `c ≥ 1`. -/
theorem const_mul (hA : B.IsControlProcess X A 𝓕 P) {c : ℝ} (hc : 1 ≤ c) :
    B.IsControlProcess X (fun t ω ↦ c * A t ω) 𝓕 P := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine hA.mono (fun t ↦ (hA.adapted t).const_mul c) (fun ω ↦ (hA.monotone ω).const_mul hc0)
    (fun ω ↦ (hA.isRightContinuous ω).const_smul c)
    (fun t ω ↦ le_mul_of_one_le_left (hA.nonneg t ω) hc) fun ω ↦ ?_
  rw [stieltjesMeasureOfMono_const_mul hc0]
  exact Measure.le_iff'.2 fun s ↦ le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hc)

/-- If `A` is a control process for `X`, so is `A + c` for every constant `c ≥ 0`. -/
theorem add_const (hA : B.IsControlProcess X A 𝓕 P) {c : ℝ} (hc : 0 ≤ c) :
    B.IsControlProcess X (fun t ω ↦ A t ω + c) 𝓕 P :=
  hA.mono (fun t ↦ (hA.adapted t).add_const c) (fun ω ↦ (hA.monotone ω).add_const c)
    (fun ω ↦ (hA.isRightContinuous ω).add IsRightContinuous.const)
    (fun _ _ ↦ le_add_of_nonneg_right hc)
    fun ω ↦ by simpa using (stieltjesMeasureOfMono_sub_const (A · ω) (-c)).ge

/-- If `A` is a control process for `X`, then `|c| A` is a control process for `c • X`. -/
theorem smul (hA : B.IsControlProcess X A 𝓕 P) (c : ℝ) :
    B.IsControlProcess (c • X) (fun t ω ↦ |c| * A t ω) 𝓕 P :=
  hA.of_ae_exists_norm_integral_le_mul (abs_nonneg c) fun V ↦ ae_of_all _ fun ω t ↦
    ⟨t, le_rfl, by simp [SimpleProcess.integral_smul_right, norm_smul]⟩

/-- If `A` is a control process for `X`, it is a control process for `-X`. -/
theorem neg (hA : B.IsControlProcess X A 𝓕 P) : B.IsControlProcess (-X) A 𝓕 P := by
  simpa using hA.smul (-1)

/-- The processes `X` and `-X` have the same control processes. -/
@[simp]
theorem _root_.ContinuousLinearMap.isControlProcess_neg_iff :
    B.IsControlProcess (-X) A 𝓕 P ↔ B.IsControlProcess X A 𝓕 P :=
  ⟨fun h ↦ by simpa using h.neg, neg⟩

/-- **A criterion for control processes.** Let `A` be adapted, with nonnegative, nondecreasing and
right-continuous paths. If the elementary integrals against `X` satisfy the maximal inequality
`E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[∫_{(⊥, τ)} ‖V‖² dA]`, without the factor `A_{τ-}`, then `1 + A`
is a control process for `X`. -/
theorem _root_.MeasureTheory.Adapted.isControlProcess_one_add_of_lintegral_iSup_le
    (hA_adapted : Adapted 𝓕 A) (hA_nonneg : ∀ t ω, 0 ≤ A t ω)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (h : ∀ (V : SimpleProcess E 𝓕) {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2 ∂P ≤
        ∫⁻ ω, ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) ∂P) :
    B.IsControlProcess X (fun t ω ↦ 1 + A t ω) 𝓕 P where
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
    · refine le_mul_of_one_le_left zero_le ?_
      simpa only [one_mul, ENNReal.ofReal_one] using ofReal_le_leftValue_const_mul_one_add
        zero_le_one (hA_nonneg ⊥ ω) (bot_lt_iff_ne_bot.2 hω)

/-- **Control processes from increments.** Let `A` be adapted, with nonnegative, nondecreasing and
right-continuous paths. If on almost every path the increments of `A` dominate those of `X`, that is
`‖X_t - X_s‖ ≤ A_t - A_s` for `s ≤ t`, then `‖B‖ A` is a control process of `X`. -/
theorem _root_.MeasureTheory.Adapted.isControlProcess_of_norm_sub_le [CompactIccSpace ι]
    (hA_adapted : Adapted 𝓕 A) (hA_nonneg : ∀ t ω, 0 ≤ A t ω)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (h : ∀ᵐ ω ∂P, ∀ ⦃s t⦄, s ≤ t → ‖X t ω - X s ω‖ ≤ A t ω - A s ω) (B : E →L[ℝ] F →L[ℝ] G) :
    B.IsControlProcess X (fun t ω ↦ ‖B‖ * A t ω) 𝓕 P where
  adapted t := (hA_adapted t).const_mul ‖B‖
  nonneg t ω := mul_nonneg (norm_nonneg B) (hA_nonneg t ω)
  monotone ω := (hA_mono ω).const_mul (norm_nonneg B)
  isRightContinuous ω := (hA_rc ω).const_smul ‖B‖
  lintegral_iSup_le V τ _ := by
    refine Measure.lintegral_iSup_le_controlNormSq_const_mul (norm_nonneg B) ?_
    filter_upwards [h] with ω hω t _
    have h_Ioc := (hA_mono ω).stieltjesMeasureOfMono_Ioc (hA_rc ω)
    have h_sq := V.eNorm_integral_apply_sub_sq_le_lintegral (X := X) (ω := ω)
      (m := stieltjesMeasureOfMono (A · ω)) B (bot_le (a := t)) fun u v _ huv _ ↦ by
        rw [h_Ioc, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hω huv)
    rw [SimpleProcess.integral_bot, Pi.zero_apply, sub_zero, h_Ioc] at h_sq
    rw [ofReal_norm B]
    refine h_sq.trans ?_
    gcongr
    exact sub_le_self _ (hA_nonneg ⊥ ω)

section Add

variable [CompactIccSpace ι]

/-- If `A` is a control process for `X`, so is `A + C` for every adapted process `C` with
nonnegative, nondecreasing and right-continuous paths. -/
theorem add_right (hA : B.IsControlProcess X A 𝓕 P) (hC_adapted : Adapted 𝓕 C)
    (hC_nonneg : ∀ t ω, 0 ≤ C t ω) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) :
    B.IsControlProcess X (A + C) 𝓕 P := by
  refine hA.mono (hA.adapted.add hC_adapted) (fun ω ↦ (hA.monotone ω).add (hC_mono ω))
    (fun ω ↦ (hA.isRightContinuous ω).add (hC_rc ω))
    (fun t ω ↦ le_add_of_nonneg_right (hC_nonneg t ω)) fun ω ↦ ?_
  exact (Measure.le_add_right le_rfl).trans_eq ((hA.monotone ω).stieltjesMeasureOfMono_add
    (hA.isRightContinuous ω) (hC_mono ω) (hC_rc ω)).symm

/-- If `A₁` is a control process for `X₁` and `A₂` is a control process for `X₂`, then
`2 (A₁ + A₂)` is a control process for `X₁ + X₂`, provided that `X₁` has almost surely
right-continuous paths and almost everywhere strongly measurable values. This regularity of `X₁`
makes the suprema of its elementary integrals measurable, without which their lower integrals need
not be subadditive. -/
theorem add (hX₁_rc : ∀ᵐ ω ∂P, IsRightContinuous (X₁ · ω))
    (hX₁ : ∀ t, AEStronglyMeasurable (X₁ t) P) (hA₁ : B.IsControlProcess X₁ A₁ 𝓕 P)
    (hA₂ : B.IsControlProcess X₂ A₂ 𝓕 P) :
    B.IsControlProcess (X₁ + X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P where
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
    have h_control := Measure.controlNormSq_add_controlNormSq_le (P := P) (τ := τ)
      (ae_of_all _ fun ω t ↦ hA₁.nonneg t ω) (ae_of_all _ hA₁.monotone)
      (ae_of_all _ hA₁.isRightContinuous) (ae_of_all _ fun ω t ↦ hA₂.nonneg t ω)
      (ae_of_all _ hA₂.monotone) (ae_of_all _ hA₂.isRightContinuous) V
    calc ∫⁻ ω, S (X₁ + X₂) ω ∂P
        ≤ ∫⁻ ω, 2 * S X₁ ω + 2 * S X₂ ω ∂P := lintegral_mono h_sup
      _ = 2 * ∫⁻ ω, S X₁ ω ∂P + 2 * ∫⁻ ω, S X₂ ω ∂P := by
        rw [lintegral_add_left' ((V.aemeasurable_iSup_lt_eNorm_integral_sq hX₁ hX₁_rc hτ).const_mul
          2), lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * P.controlNormSq A₁ τ V + 2 * P.controlNormSq A₂ τ V := by
        gcongr
        exacts [hA₁.lintegral_iSup_le V hτ, hA₂.lintegral_iSup_le V hτ]
      _ ≤ 2 ^ 2 * P.controlNormSq (A₁ + A₂) τ V := by
        rw [← mul_add]
        gcongr
        norm_num
      _ = P.controlNormSq (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) τ V := by
        simpa using (Measure.controlNormSq_const_mul (P := P) (A := A₁ + A₂) (τ := τ) zero_le_two
          V).symm

/-- If `A₁` is a control process for `X₁` and `A₂` is a control process for `X₂`, then
`2 (A₁ + A₂)` is a control process for `X₁ - X₂`, provided that `X₁` has almost surely
right-continuous paths and almost everywhere strongly measurable values. -/
theorem sub (hX₁_rc : ∀ᵐ ω ∂P, IsRightContinuous (X₁ · ω))
    (hX₁ : ∀ t, AEStronglyMeasurable (X₁ t) P) (hA₁ : B.IsControlProcess X₁ A₁ 𝓕 P)
    (hA₂ : B.IsControlProcess X₂ A₂ 𝓕 P) :
    B.IsControlProcess (X₁ - X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hA₁.add hX₁_rc hX₁ hA₂.neg

end Add

end IsControlProcess

end ContinuousLinearMap
