/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real `L²` pairings and `L²` membership

The `L²` inner product of real functions `f` and `d` is `∫ f g` for any `g` equal to `d` almost
everywhere (`MeasureTheory.L2.inner_eq_integral_mul`). A real function bounded in `L¹ ∩ L^∞` is
in `L²`, with `‖f‖₂ ≤ √(M A)` when `∫ |f| ≤ A` and `|f| ≤ M` almost everywhere
(`TauCeti.memLp_two_of_bounds`). A bounded function on a set of finite measure, extended by zero,
is in `L²` (`TauCeti.memLp_two_indicator`).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The `L²` pairing with an element equal almost everywhere to `g` is `∫ f g`. -/
theorem MeasureTheory.L2.inner_eq_integral_mul {f d : Lp ℝ 2 μ} {g : α → ℝ}
    (hd : (d : α → ℝ) =ᵐ[μ] g) : ⟪f, d⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (hd.mono fun x hx ↦ ?_)
  simp [hx, mul_comm]

namespace TauCeti

/-- A real function bounded in `L¹ ∩ L^∞` is in `L²`, with `‖f‖₂ ≤ √(M A)`. -/
theorem memLp_two_of_bounds {f : α → ℝ} {A M : ℝ} (hM0 : 0 ≤ M) (hf : Integrable f μ)
    (hA : ∫ y, ‖f y‖ ∂μ ≤ A) (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) :
    ∃ hm : MemLp f 2 μ, ‖hm.toLp f‖ ≤ √(M * A) := by
  have hle : ∀ᵐ y ∂μ, ‖f y * f y‖ ≤ M * ‖f y‖ := hM.mono fun y hy ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hsq : Integrable (fun y ↦ f y * f y) μ :=
    (hf.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hf.aestronglyMeasurable) hle
  have hm : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (by simpa [sq] using hsq)
  refine ⟨hm, (le_abs_self _).trans (Real.abs_le_sqrt ?_)⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul hm.coeFn_toLp]
  calc ∫ x, hm.toLp f x * f x ∂μ = ∫ x, f x * f x ∂μ :=
        integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
    _ ≤ ∫ x, M * ‖f x‖ ∂μ := integral_mono_ae hsq (hf.norm.const_mul M)
        (hle.mono fun y hy ↦ (Real.le_norm_self _).trans hy)
    _ ≤ M * A := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hA hM0

/-- A bounded function on a set of finite measure, extended by zero, is in `L²`. -/
theorem memLp_two_indicator {g : α → ℝ} {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ y ∈ s, ‖g y‖ ≤ C) :
    MemLp (s.indicator g) 2 μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).2
    (MemLp.of_bound hg.restrict C (ae_restrict_of_forall_mem hs hC))

end TauCeti
