/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.CStarAlgebra.PedersenIdeal.ZeroAtInfty
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# The Pedersen ideal of `C₀(ℝ)`

Concrete checks of `TauCeti.mem_pedersenIdeal_zeroAtInfty_iff` for `X = ℝ` and `A = ℂ`:

1. The tent function `t ↦ max 0 (1 - |t|)` has compact support, so it lies in the Pedersen ideal of
   `C₀(ℝ, ℂ)` (`tent_mem_pedersenIdeal`).
2. The Gaussian `t ↦ exp (-t ^ 2)` vanishes at infinity but nowhere on `ℝ`, so it does not lie in
   the Pedersen ideal (`gaussian_notMem_pedersenIdeal`).

In particular the Pedersen ideal is a proper dense ideal: `C₀(ℝ, ℂ)` is not its own smallest dense
two-sided ideal (`pedersenIdeal_ne_top`), and the Pedersen ideal is not closed
(`not_isClosed_pedersenIdeal`).
-/

public noncomputable section

open Filter Topology
open scoped ZeroAtInfty

namespace TauCeti.PedersenIdealZeroAtInftyExample

private theorem hasCompactSupport_tent :
    HasCompactSupport fun t : ℝ ↦ ((max 0 (1 - |t|) : ℝ) : ℂ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ ?_
  have h : 1 < |t| := not_le.mp fun h ↦ ht (abs_le.mp h)
  simp [h.le]

/-- The tent function `t ↦ max 0 (1 - |t|)` in `C₀(ℝ, ℂ)`. -/
def tent : C₀(ℝ, ℂ) where
  toFun t := (max 0 (1 - |t|) : ℝ)
  continuous_toFun := by fun_prop
  zero_at_infty' := hasCompactSupport_tent.is_zero_at_infty

@[simp]
theorem tent_apply (t : ℝ) : tent t = (max 0 (1 - |t|) : ℝ) := (rfl)

/-- The Gaussian `t ↦ exp (-t ^ 2)` in `C₀(ℝ, ℂ)`. -/
def gaussian : C₀(ℝ, ℂ) where
  toFun t := (Real.exp (-t ^ 2) : ℝ)
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos 0)

@[simp]
theorem gaussian_apply (t : ℝ) : gaussian t = (Real.exp (-t ^ 2) : ℝ) := (rfl)

/-- The tent function lies in the Pedersen ideal of `C₀(ℝ, ℂ)`. -/
theorem tent_mem_pedersenIdeal : tent ∈ pedersenIdeal C₀(ℝ, ℂ) :=
  mem_pedersenIdeal_zeroAtInfty_iff.mpr <| by
    simpa only [← tent_apply] using hasCompactSupport_tent

/-- The Gaussian does not lie in the Pedersen ideal of `C₀(ℝ, ℂ)`. -/
theorem gaussian_notMem_pedersenIdeal : gaussian ∉ pedersenIdeal C₀(ℝ, ℂ) := by
  rw [mem_pedersenIdeal_zeroAtInfty_iff]
  intro h
  have hs : Function.support gaussian = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ by simp [-Complex.ofReal_exp]
  exact noncompact_univ ℝ (by simpa [HasCompactSupport, tsupport, hs] using h)

/-- The Pedersen ideal of `C₀(ℝ, ℂ)` is a proper ideal. -/
theorem pedersenIdeal_ne_top : pedersenIdeal C₀(ℝ, ℂ) ≠ ⊤ := fun h ↦
  gaussian_notMem_pedersenIdeal (h ▸ TwoSidedIdeal.mem_top _)

/-- The Pedersen ideal of `C₀(ℝ, ℂ)` is not closed. -/
theorem not_isClosed_pedersenIdeal : ¬ IsClosed (pedersenIdeal C₀(ℝ, ℂ) : Set C₀(ℝ, ℂ)) := fun h ↦
  gaussian_notMem_pedersenIdeal <| by
    rw [← SetLike.mem_coe, ← h.closure_eq, dense_pedersenIdeal.closure_eq]
    exact Set.mem_univ _

end TauCeti.PedersenIdealZeroAtInftyExample
