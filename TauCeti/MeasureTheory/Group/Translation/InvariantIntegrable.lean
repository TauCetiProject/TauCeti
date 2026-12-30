/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrable functions invariant under a translation

Let `E` be a real topological vector space whose continuous linear functionals separate points, with
a translation-invariant measure. An integrable function on `E` that is almost everywhere invariant
under one nonzero translation vanishes almost everywhere. So a function that is invariant under a
nonzero translation, and nonzero on a set of positive measure, is not integrable. An example is a
power of the absolute Vandermonde determinant on `Fin (n + 1) → ℝ` with Lebesgue measure.

The proof compares the integrals of `‖f‖ * arctan ∘ ℓ` and of its translate by `v`, for a continuous
linear functional `ℓ` with `ℓ v = 1`: they agree, while the translation increases `arctan ∘ ℓ`
everywhere.

## Main results

* `MeasureTheory.Integrable.ae_eq_zero_of_add_right_ae_eq`: this statement.
-/

public section

namespace MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [SeparatingDual ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd E] {μ : Measure E}
  [μ.IsAddRightInvariant] [NormedAddCommGroup F]

/-- Let `E` be a real topological vector space whose continuous linear functionals separate points,
with a measure invariant under translations. An integrable function on `E` that is almost everywhere
invariant under a nonzero translation vanishes almost everywhere. -/
theorem Integrable.ae_eq_zero_of_add_right_ae_eq {f : E → F} (hf : Integrable f μ) {v : E}
    (hv : v ≠ 0) (h : ∀ᵐ x ∂μ, f (x + v) = f x) : f =ᵐ[μ] 0 := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  have hint {g : E → ℝ} (hg : Measurable g) :
      Integrable (fun x ↦ ‖f x‖ * Real.arctan (g x)) μ :=
    hf.norm.mul_bdd (Real.continuous_arctan.measurable.comp hg).aestronglyMeasurable
      (.of_forall fun x ↦ (abs_lt.2 (Real.arctan_mem_Ioo (g x))).le)
  have hℓm : Measurable ℓ := ℓ.continuous.measurable
  have hpos (x : E) : 0 < Real.arctan (ℓ x + 1) - Real.arctan (ℓ x) :=
    sub_pos.2 (Real.arctan_strictMono (lt_add_one _))
  have h₀ : ∫ x, ‖f x‖ * (Real.arctan (ℓ x + 1) - Real.arctan (ℓ x)) ∂μ = 0 := by
    simp only [mul_sub]
    rw [integral_sub (hint (hℓm.add_const 1)) (hint hℓm), sub_eq_zero,
      ← integral_add_right_eq_self (fun x ↦ ‖f x‖ * Real.arctan (ℓ x)) v]
    exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx, map_add, hℓ])
  have hint₀ : Integrable (fun x ↦ ‖f x‖ * (Real.arctan (ℓ x + 1) - Real.arctan (ℓ x))) μ := by
    simp only [mul_sub]
    exact (hint (hℓm.add_const 1)).sub (hint hℓm)
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (norm_nonneg _) (hpos x).le) hint₀).1 h₀] with x hx
  exact norm_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right (hpos x).ne')

end MeasureTheory
