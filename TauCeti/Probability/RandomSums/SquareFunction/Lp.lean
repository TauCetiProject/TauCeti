/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Probability.RandomSums.SquareFunction
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.SequenceValued

/-!
# Square-function norms of Lᵖ tuples

The square function of a finite tuple in `Lᵖ` has finite norm. At a positive exponent its norm
vanishes exactly when the whole tuple vanishes. These facts allow optimal simultaneous
square-function constants to be recovered from ratios, including zero tuples and infinite
constants. The spatial measure is arbitrary, and the finiteness statement includes the
essential-supremum endpoint.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {A ι E : Type*} [MeasurableSpace A] [Fintype ι] [NormedAddCommGroup E]
  {μ : Measure A} {s : ℝ≥0∞}

/-- The square function norm dominates the norm of every a.e. strongly measurable coordinate. -/
theorem eLpNorm_le_squareFunctionNorm (f : ι → A → E) (i : ι)
    (hf : AEStronglyMeasurable (f i) μ) :
    eLpNorm (f i) s μ ≤ squareFunctionNorm μ s f := by
  rw [squareFunctionNorm_def]
  refine eLpNorm_mono_real hf fun t ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (f i t))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖f j t‖)
    (Finset.mem_univ i))

/-- The square function of finitely many `Lˢ` functions has finite `Lˢ` norm, including at
`s = ∞`. -/
theorem squareFunctionNorm_ne_top (x : ι → Lp E s μ) :
    squareFunctionNorm μ s (fun i ↦ x i) ≠ ∞ := by
  have h : MemLp (fun t ↦ WithLp.toLp 2 (fun i ↦ x i t)) s μ :=
    memLp_piLp_iff.2 fun i ↦ Lp.memLp (x i)
  simpa only [squareFunctionNorm_def, PiLp.norm_eq_of_L2] using h.norm.eLpNorm_ne_top

/-- At a positive exponent the square function norm of an `Lˢ` tuple vanishes exactly when
every entry vanishes. -/
@[simp]
theorem squareFunctionNorm_eq_zero_iff (hs : s ≠ 0) (x : ι → Lp E s μ) :
    squareFunctionNorm μ s (fun i ↦ x i) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · apply Lp.eq_zero_iff_ae_eq_zero.2
    apply (eLpNorm_eq_zero_iff hs).1
    exact nonpos_iff_eq_zero.1
      ((eLpNorm_le_squareFunctionNorm _ i (Lp.aestronglyMeasurable (x i))).trans_eq h)
  · subst x
    simp only [Pi.zero_apply]
    rw [squareFunctionNorm_congr_ae (fun _ ↦ Lp.coeFn_zero _ _ _), squareFunctionNorm_def]
    simp

end TauCeti

/-- The norm of finitely many functions placed in distinct coordinates of `ℓ²` is their
square-function norm. The ambient index type can be infinite. -/
theorem Finset.eNorm_sum_compLp_single_eq_squareFunctionNorm
    {A ι 𝕜 H : Type*} [MeasurableSpace A] {μ : Measure A} {s : ℝ≥0∞} [NormedAddCommGroup H]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 H] [DecidableEq ι]
    (t : Finset ι) (x : ι → Lp H s μ) :
    ‖∑ i ∈ t, (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2 i).compLp (x i)‖ₑ =
      TauCeti.squareFunctionNorm μ s (fun i : t ↦ x i) := by
  rw [Lp.eNorm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _), TauCeti.squareFunctionNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sum_compLp_single (F := fun _ : ι ↦ H) (𝕜 := 𝕜) 2 t x] with a ha
  rw [ha, Finset.sum_coe_sort t (fun i ↦ ‖x i a‖ ^ 2), ← lp.norm_sum_single_sq
    (E := fun _ : ι ↦ H) (fun i ↦ x i a), Real.sqrt_sq (norm_nonneg _)]
