/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Convergence in measure from weak-type bounds

## Main results

* `TauCeti.tendstoInMeasure_of_weakType_of_tendsto_eLpNorm`: an operator that is additive
  almost everywhere on integrable functions and satisfies a weak-type `(1, 1)` bound sends a
  family converging in `L¹` to an integrable function to a family converging in measure.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal Topology

variable {X Y E F ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {μ : Measure X} {ν : Measure Y}
  {T : (X → E) → Y → F}

/-- An operator that is additive almost everywhere on integrable functions and satisfies a
weak-type `(1, 1)` bound with finite constant sends a family converging in `L¹` to an integrable
function `f` to a family converging to `T f` in measure. The members of the family are not assumed
integrable: convergence makes `g i - f` integrable eventually along `l`. -/
theorem tendstoInMeasure_of_weakType_of_tendsto_eLpNorm
    {C₁ : ℝ≥0∞} (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[ν] T f + T g)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * ν {y | t < ‖T f y‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    {l : Filter ι} {g : ι → X → E} {f : X → E} (hf : Integrable f μ)
    (hL1 : Tendsto (fun i ↦ eLpNorm (g i - f) 1 μ) l (𝓝 0)) :
    TendstoInMeasure ν (fun i ↦ T (g i)) l (T f) := by
  have hint : ∀ᶠ i in l, Integrable (g i - f) μ :=
    (hL1.eventually_lt_const ENNReal.zero_lt_top).mono fun i hi ↦
      memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_pos zero_lt_one).2 hi)
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε hεtop
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hbound : ∀ᶠ i in l, ν {y | ε ≤ ‖T (g i) y - T f y‖ₑ} ≤
      ((ε / 2)⁻¹ * C₁) * eLpNorm (g i - f) 1 μ := by
    filter_upwards [hint] with i hi
    have hdiff : T (g i) - T f =ᵐ[ν] T (g i - f) := by
      have h := (hadd (g i - f) f hi hf).sub (ae_eq_refl (T f))
      rwa [sub_add_cancel, add_sub_cancel_right] at h
    have h1 : ν {y | ε ≤ ‖T (g i) y - T f y‖ₑ} ≤ ν {y | ε / 2 < ‖T (g i - f) y‖ₑ} := by
      refine measure_mono_ae ?_
      filter_upwards [hdiff] with y hy hle
      rw [← hy, Pi.sub_apply]
      exact (ENNReal.half_lt_self hε.ne' hεtop).trans_le hle
    refine h1.trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, mul_assoc,
      ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hε2.ne')
        (Or.inl (ENNReal.div_ne_top hεtop (by norm_num))), mul_comm]
    exact hweak (g i - f) hi (ε / 2)
  have hmul : Tendsto (fun i ↦ ((ε / 2)⁻¹ * C₁) * eLpNorm (g i - f) 1 μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL1
      (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hε2.ne') hC₁))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (.of_forall fun _ ↦ zero_le) hbound

end TauCeti
