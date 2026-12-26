/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# The integral of the squared norm of a process against an increasing process

Let `A` be a real process with increasing right-continuous paths and `V` a process with values in
a seminormed group. The control-process construction of the stochastic integral measures the size of
`V` by the process `λ^A(V)_t = ∫_{(⊥, t]} ‖V_s‖² dA_s`, where `dA` is the Stieltjes measure of the
path of `A`. This file defines it as a real process and proves its basic properties on a time
index which may have gaps, such as `ℕ`.

The integral is a lower integral, which may be infinite. The real process `λ^A(V)` is `0` where it
is, so its regularity in time is stated for the paths `ω` for which `∫_{(⊥, t]} ‖V‖² dA` is finite
for every `t`. For such a path, `λ^A(V)` is increasing and right-continuous, and its own Stieltjes
measure is `‖V‖² dA`. This identity is used for the associativity of the stochastic integral:
`λ^A(V)` enters a control process of `∫ V dX`.

## Main definitions

* `TauCeti.sqNormIntegral A V`: the real process `t ↦ ∫_{(⊥, t]} ‖V‖² dA`.

## Main statements

* `TauCeti.monotone_sqNormIntegral`, `TauCeti.isRightContinuous_sqNormIntegral`: its paths are
  increasing and right-continuous where the integral is finite.
* `TauCeti.adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono`, `TauCeti.adapted_sqNormIntegral`:
  for `V` strongly progressive and `A` adapted, the lower integral and its real version are adapted,
  for the original filtration.
* `TauCeti.stieltjesMeasureOfMono_sqNormIntegral`: `dλ^A(V) = ‖V‖² dA`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `sqNormIntegral` and its properties from `BrownianMotion/Integral/Associativity.lean`, and
the adaptedness of the lower integral from `BrownianMotion/Integral/ControlMeasure.lean`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §24.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {A : ι → Ω → ℝ} {V : ι → Ω → E} {W : ι → Ω → F} {s t : ι} {ω : Ω}

/-- The real process `t ↦ ∫_{(⊥, t]} ‖V‖² dA`, Métivier's `λ^A(V)`. It is `0` where the integral is
infinite. -/
def sqNormIntegral (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) : ℝ :=
  (∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))).toReal

theorem sqNormIntegral_def (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) :
    sqNormIntegral A V t ω =
      (∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))).toReal := (rfl)

/-- Where the integral of `‖V‖²` is finite, `sqNormIntegral` is its value. -/
@[simp]
theorem ofReal_sqNormIntegral
    (hV : ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) :
    ENNReal.ofReal (sqNormIntegral A V t ω) =
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) := by
  rw [sqNormIntegral_def, ENNReal.ofReal_toReal hV]

@[simp]
theorem sqNormIntegral_nonneg (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) :
    0 ≤ sqNormIntegral A V t ω := ENNReal.toReal_nonneg

@[simp]
theorem sqNormIntegral_bot (A : ι → Ω → ℝ) (V : ι → Ω → E) (ω : Ω) :
    sqNormIntegral A V ⊥ ω = 0 := by
  simp [sqNormIntegral_def]

@[simp]
theorem sqNormIntegral_zero_right (A : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    sqNormIntegral A (0 : ι → Ω → E) t ω = 0 := by
  simp [sqNormIntegral_def]

/-- The process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` only depends on the norm of `V`. -/
theorem sqNormIntegral_congr_enorm (h : ∀ t ω, ‖V t ω‖ₑ = ‖W t ω‖ₑ) :
    sqNormIntegral A V = sqNormIntegral A W := by
  ext t ω
  simp only [sqNormIntegral_def, h]

/-- If `‖V‖ ≤ ‖W‖` and the integral of `‖W‖²` is finite, the integral of `‖V‖²` is at most that of
`‖W‖²`. -/
theorem sqNormIntegral_le_of_enorm_le (h : ∀ s, ‖V s ω‖ₑ ≤ ‖W s ω‖ₑ)
    (hW : ∫⁻ s in Ioc ⊥ t, ‖W s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) :
    sqNormIntegral A V t ω ≤ sqNormIntegral A W t ω :=
  ENNReal.toReal_mono hW (lintegral_mono fun s ↦ by gcongr; exact h s)

/-- The increment of `t ↦ ∫_{(⊥, t]} ‖V‖² dA` between `s` and `t` is the integral over `(s, t]`. -/
theorem ofReal_sqNormIntegral_sub
    (hV : ∫⁻ r in Ioc ⊥ t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) (hst : s ≤ t) :
    ENNReal.ofReal (sqNormIntegral A V t ω - sqNormIntegral A V s ω) =
      ∫⁻ r in Ioc s t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) := by
  have hs := ne_top_of_le_ne_top hV (monotone_setLIntegral_Ioc _ ⊥ hst)
  have ht : ∫⁻ r in Ioc s t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞ :=
    ne_top_of_le_ne_top hV (lintegral_mono_set (Ioc_subset_Ioc_left bot_le))
  rw [sqNormIntegral_def, sqNormIntegral_def, ← Ioc_union_Ioc_eq_Ioc bot_le hst,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ENNReal.toReal_add hs ht,
    add_sub_cancel_left, ENNReal.ofReal_toReal ht]

section Paths

variable (hV : ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)

include hV

/-- A path of `t ↦ ∫_{(⊥, t]} ‖V‖² dA` which is finite is increasing. -/
theorem monotone_sqNormIntegral : Monotone (sqNormIntegral A V · ω) :=
  fun _ t hst ↦ ENNReal.toReal_mono (hV t) (monotone_setLIntegral_Ioc _ ⊥ hst)

/-- A path of `t ↦ ∫_{(⊥, t]} ‖V‖² dA` which is finite is right-continuous. -/
theorem isRightContinuous_sqNormIntegral : IsRightContinuous (sqNormIntegral A V · ω) := by
  intro t
  rcases (Ioi t).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · simp [ContinuousWithinAt, h]
  · exact (ENNReal.tendsto_toReal (hV t)).comp
      (tendsto_setLIntegral_Ioc_nhdsGT _ _ ⊥ ⟨b, hb, hV b⟩)

/-- The Stieltjes measure of a finite path of `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is `‖V‖² dA`. -/
theorem stieltjesMeasureOfMono_sqNormIntegral [CompactIccSpace ι] :
    stieltjesMeasureOfMono (sqNormIntegral A V · ω) =
      (stieltjesMeasureOfMono (A · ω)).withDensity fun s ↦ ‖V s ω‖ₑ ^ 2 := by
  refine ((monotone_sqNormIntegral hV).eq_stieltjesMeasureOfMono_of_measure_Ioc
    (isRightContinuous_sqNormIntegral hV) (fun a b hab ↦ ?_) ?_).symm
  · rw [withDensity_apply _ measurableSet_Ioc, ofReal_sqNormIntegral_sub (hV b) hab.le]
  · exact withDensity_absolutelyContinuous _ _ (stieltjesMeasureOfMono_botSet _)

end Paths

section Adapted

variable [CompactIccSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- For `V` strongly progressive and `A` adapted with increasing right-continuous paths, the
process `t ↦ ∫_{(⊥, t]} ‖V‖² dA`, with values in `[0, ∞]`, is adapted. -/
theorem adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 fun t ω ↦ ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) := by
  refine IsProgressive.adapted_setLIntegral_stieltjesMeasureOfMono (fun t ↦ ?_) hA hA_mono hA_rc ⊥
  let : MeasurableSpace Ω := 𝓕 t
  exact (hV t).eNorm.pow_const 2

/-- For `V` strongly progressive and `A` adapted with increasing right-continuous paths, the real
process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is adapted. -/
theorem adapted_sqNormIntegral (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 (sqNormIntegral A V) :=
  fun t ↦
    (adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono hA hA_mono hA_rc hV t).ennreal_toReal

end Adapted

end TauCeti
