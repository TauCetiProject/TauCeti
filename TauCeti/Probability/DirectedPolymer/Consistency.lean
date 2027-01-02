/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import TauCeti.Algebra.BigOperators.Fin.ConsecutivePairs
public import TauCeti.LinearAlgebra.Matrix.PathWeight
import TauCeti.Data.Fin.Tuple.Basic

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
  (Matrix.of Z).pathWeight x / Z (x 0) (x (Fin.last n))

/-- Express the density in terms of the edge weights and the endpoint weight. -/
theorem density_def (Z : α → α → ℝ≥0) (x : Fin (n + 1) → α) :
    density Z x = (∏ j : Fin n, Z (x j.castSucc) (x j.succ)) / Z (x 0) (x (Fin.last n)) :=
  by simp only [density, Matrix.pathWeight_def, Matrix.of_apply]

/-- Endpoint weighting recovers the path weight exactly when a vanishing endpoint weight
forces at least one edge weight to vanish. This includes the empty product convention. -/
theorem mul_density_eq_pathWeight_iff (Z : α → α → ℝ≥0) (x : Fin (n + 1) → α) :
    Z (x 0) (x (Fin.last n)) * density Z x = (Matrix.of Z).pathWeight x ↔
      (Z (x 0) (x (Fin.last n)) = 0 → ∃ j : Fin n, Z (x j.castSucc) (x j.succ) = 0) := by
  by_cases h : Z (x 0) (x (Fin.last n)) = 0
  · rw [h, zero_mul, eq_comm, Matrix.pathWeight_def, Finset.prod_eq_zero_iff]
    simp
  · simp [density_def, Matrix.pathWeight_def, h, mul_div_cancel₀]

/-- Splitting the edge indexed by `k` only changes its own factor in the density. -/
theorem density_insertNth (Z : α → α → ℝ≥0) (x : Fin (n + 1) → α) (k : Fin n) (a : α) :
    density Z (k.castSucc.succ.insertNth a x) =
      Z (x k.castSucc) a * Z a (x k.succ) *
        ((∏ j ∈ Finset.univ.erase k, Z (x j.castSucc) (x j.succ)) / Z (x 0) (x (Fin.last n))) := by
  set y := k.castSucc.succ.insertNth (α := fun _ ↦ α) a x with hy
  rw [density_def, Fin.prod_castSucc_succ_eq_mul_prod_erase (fun b c ↦ Z (y b) (y c)) k,
    mul_div_assoc, hy, Fin.insertNth_apply_same, Fin.insertNth_succ_apply_castSucc,
    Fin.insertNth_apply_zero_of_ne_zero (Fin.succ_ne_zero _), Fin.succ_castSucc,
    Fin.insertNth_castSucc_apply_succ, Fin.insertNth_apply_last_of_ne_last (Fin.castSucc_ne_last _)]
  simp only [Fin.insertNth_apply_succAbove]

/-- If the Chapman–Kolmogorov identity holds on edge `k`, integrating out the inserted
position recovers the density at the remaining times, including when no observations remain. -/
theorem lintegral_density_insertNth [MeasurableSpace β] {μ : Measure β}
    {Z : α → α → ℝ≥0} (x : Fin (n + 1) → α) (k : Fin n) (v : β → α)
    (hcomp : (∫⁻ z, ↑(Z (x k.castSucc) (v z) * Z (v z) (x k.succ)) ∂μ) =
      ↑(Z (x k.castSucc) (x k.succ))) :
    (∫⁻ z, ↑(density Z (k.castSucc.succ.insertNth (v z) x)) ∂μ) = ↑(density Z x) := by
  simp_rw [density_insertNth, ENNReal.coe_mul]
  simp only [ENNReal.coe_mul] at hcomp
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top, hcomp, density_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_div_assoc, ENNReal.coe_mul]

end TauCeti.DirectedPolymer
