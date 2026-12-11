/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals of spliced curves

Two curves spliced at the same time can be integrated before and after the splice separately,
even after applying a two-variable function with no regularity of its own.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {X Y E : Type*} {y z : ℝ → X} {α β : ℝ → Y} {t τ : ℝ} (G : X → Y → E)

/-- Integrating a pair of spliced inputs up to the splice uses only the first inputs. -/
theorem integral_apply_piecewise_Iio_left [NormedAddCommGroup E] [NormedSpace ℝ E] (htτ : t ≤ τ) :
    ∫ s in t..τ, G ((Iio τ).piecewise y z s) ((Iio τ).piecewise α β s) =
      ∫ s in t..τ, G (y s) (α s) :=
  intervalIntegral.integral_congr_Ioo_of_le htτ fun r hr ↦ by
    simp [piecewise_eq_of_mem (Iio τ) _ _ hr.2]

/-- Integrating a pair of spliced inputs from the splice uses only the second inputs. -/
theorem integral_apply_piecewise_Iio_right [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ}
    (hτs : τ ≤ s) :
    ∫ r in τ..s, G ((Iio τ).piecewise y z r) ((Iio τ).piecewise α β r) =
      ∫ r in τ..s, G (z r) (β r) :=
  intervalIntegral.integral_congr_Ioo_of_le hτs fun r hr ↦ by
    simp [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hr.1.le)]

/-- Splicing integrable inputs at a common time preserves integrability on the interval. -/
theorem integrableOn_apply_piecewise_Iio [NormedAddCommGroup E] {T : ℝ}
    (h₁ : IntegrableOn (fun s ↦ G (y s) (α s)) (Icc t T))
    (h₂ : IntegrableOn (fun s ↦ G (z s) (β s)) (Icc τ T)) :
    IntegrableOn (fun s ↦ G ((Iio τ).piecewise y z s) ((Iio τ).piecewise α β s)) (Icc t T) := by
  rw [← inter_union_sdiff (Icc t T) (Iio τ)]
  apply IntegrableOn.union
  · apply (h₁.mono_set inter_subset_left).congr_fun _ (measurableSet_Icc.inter measurableSet_Iio)
    exact fun r hr ↦ by simp [piecewise_eq_of_mem (Iio τ) _ _ hr.2]
  · apply (h₂.mono_set fun s (hs : s ∈ Icc t T \ Iio τ) ↦ ⟨notMem_Iio.1 hs.2, hs.1.2⟩).congr_fun
      _ (measurableSet_Icc.diff measurableSet_Iio)
    exact fun r hr ↦ by simp [piecewise_eq_of_notMem _ _ _ hr.2]

end TauCeti
