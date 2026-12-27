/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import TauCeti.Algebra.BigOperators.Fin.ConsecutivePairs

/-!
# Consistency of finite-dimensional directed polymer densities

Fix the environment. The vertices include both endpoints, so even the first and last
observation times are interior vertices. For space-time vertices take `v z = (r, z)` at
the time being integrated out. Only the Chapman–Kolmogorov identity across that time
is required. A free endpoint can also be encoded by a terminal vertex whose incoming
weights are the finite point-to-line partition functions.

See Alberts, Khanin and Quastel, *The continuum directed random polymer*, §5.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.DirectedPolymer

variable {α β : Type*} {n : ℕ}

/-- Product of successive partition functions divided by the endpoint partition function.
The density is set to zero when the denominator vanishes. -/
noncomputable def density (Z : α → α → ℝ≥0) (x : Fin (n + 1) → α) : ℝ≥0 :=
  (∏ j : Fin n, Z (x j.castSucc) (x j.succ)) / Z (x 0) (x (Fin.last n))

/-- Splitting the edge indexed by `k` only changes its own factor in the density. -/
theorem density_insertNth (Z : α → α → ℝ≥0) (x : Fin (n + 1) → α) (k : Fin n) (a : α) :
    density Z (k.castSucc.succ.insertNth a x) =
      Z (x k.castSucc) a * Z a (x k.succ) *
        ((∏ j ∈ Finset.univ.erase k, Z (x j.castSucc) (x j.succ)) / Z (x 0) (x (Fin.last n))) := by
  let i := k.castSucc.succ
  let y := i.insertNth (α := fun _ ↦ α) a x
  have left : y k.castSucc.castSucc = x k.castSucc := by
    simpa [i] using Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i a x k.castSucc
  have right : y k.succ.succ = x k.succ := by
    simpa [i, Fin.succ_succAbove_succ] using
      Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i a x k.succ
  have first : y 0 = x 0 := by
    simpa [i] using Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i a x 0
  have last : y (Fin.last (n + 1)) = x (Fin.last n) := by
    have hi : i ≠ Fin.last (n + 1) := by
      unfold i
      rw [Fin.succ_castSucc]
      exact (Fin.castSucc_lt_last _).ne
    simpa only [Fin.succAbove_ne_last_last hi] using
      Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i a x (Fin.last n)
  change density Z y = _
  rw [density, Fin.prod_castSucc_succ_eq_mul_prod_erase (fun b c ↦ Z (y b) (y c)) k,
    left, right, first, last, mul_div_assoc]
  simp only [y, i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Integrating any one interior position recovers the density at the remaining times,
including when no observations remain. -/
theorem lintegral_density_insertNth [MeasurableSpace β] {μ : Measure β}
    {Z : α → α → ℝ≥0} (x : Fin (n + 1) → α) (k : Fin n) (v : β → α)
    (hcomp : (∫⁻ z, ↑(Z (x k.castSucc) (v z) * Z (v z) (x k.succ)) ∂μ) =
      ↑(Z (x k.castSucc) (x k.succ))) :
    (∫⁻ z, ↑(density Z (k.castSucc.succ.insertNth (v z) x)) ∂μ) = ↑(density Z x) := by
  simp_rw [density_insertNth, ENNReal.coe_mul]
  simp only [ENNReal.coe_mul] at hcomp
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top, hcomp, density,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_div_assoc, ENNReal.coe_mul]

end TauCeti.DirectedPolymer
