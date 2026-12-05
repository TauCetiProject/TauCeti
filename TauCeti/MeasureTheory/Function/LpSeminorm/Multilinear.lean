/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.Normed.Module.Multilinear.Basic

/-!
# Hölder's inequality for continuous multilinear maps

For a continuous multilinear map `B` and functions `w l : α → F l`,
`ContinuousMultilinearMap.eLpNorm_apply_le_mul_prod_erase` bounds the `Lᵖ` seminorm of
`x ↦ B (w₀ x, …, w_{r-1} x)` by `‖B‖ ‖w_{l₀}‖_{L^p} ∏_{l ≠ l₀} ‖w_l‖_{L^∞}`: one argument is taken
in `Lᵖ` and the others in `L^∞`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousMultilinearMap

variable {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ l, SeminormedAddCommGroup (F l)]
  [∀ l, NormedSpace 𝕜 (F l)] {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Hölder's inequality for a continuous multilinear map**, with the argument `w l₀` in `Lᵖ`
and the others in `L^∞`:
`‖B (w₀, …, w_{r-1})‖_{L^p} ≤ ‖B‖ ‖w_{l₀}‖_{L^p} ∏_{l ≠ l₀} ‖w_l‖_{L^∞}`. -/
theorem eLpNorm_apply_le_mul_prod_erase (B : ContinuousMultilinearMap 𝕜 F G)
    {w : ∀ l, α → F l} (hw : AEStronglyMeasurable (fun x l ↦ w l x) μ) (p : ℝ≥0∞) (l₀ : ι) :
    eLpNorm (fun x ↦ B fun l ↦ w l x) p μ ≤
      ‖B‖ₑ * (eLpNorm (w l₀) p μ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) := by
  have hae : ∀ᵐ x ∂μ, ∀ l, ‖w l x‖ₑ ≤ eLpNorm (w l) ∞ μ :=
    ae_all_iff.2 fun l ↦ ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans eLpNormEssSup_le_eLpNorm_top
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (B.cont.comp_aestronglyMeasurable hw)
    (g := w l₀) (c := ‖B‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) ?_).trans_eq
    (by ring)
  filter_upwards [hae] with x hx
  calc ‖B fun l ↦ w l x‖ₑ ≤ ‖B‖ₑ * (‖w l₀ x‖ₑ * ∏ l ∈ Finset.univ.erase l₀, ‖w l x‖ₑ) := by
        rw [Finset.mul_prod_erase _ (fun l ↦ ‖w l x‖ₑ) (Finset.mem_univ l₀)]
        exact B.le_opENorm _
    _ ≤ ‖B‖ₑ * (‖w l₀ x‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) := by
        gcongr with l
        exact hx l
    _ = _ := by ring

end ContinuousMultilinearMap
