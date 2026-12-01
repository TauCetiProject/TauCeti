/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Checks for multilinear interpolation

* `n = 1`, `v = δ₀`: the interpolant is the hat function `max (0, 1 − |x|/|h|)`
  (`interp_unitAtOrigin_one`).
* `n = 1`, `v = δ₀`: the interpolant has Lipschitz constant `1/|h|`, the supremum of `|D₊ v|`
  (`norm_interp_unitAtOrigin_one_sub_le`), attained between the grid points `0` and `h`
  (`norm_interp_unitAtOrigin_one_sub_eq`).
* `n = 2`, `v(j) = j₁ j₂`: the interpolant is `x₁ x₂/h²` (`interp_bilinear`); it reproduces
  functions affine in each variable separately.
* `n = 2`, `v = δ₀`, `x = (h/2, h/2)`: the interpolant is `1/4` (`interp_unitAtOrigin_two_half`);
  piecewise-linear interpolation on the two triangles of the cell would give `1/2` or `0`.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-- The unit state `δ₀` at the origin, with one component. -/
noncomputable def unitAtOrigin (n : ℕ) : State n 1 := Finsupp.single 0 fun _ ↦ 1

/-- In one dimension the interpolant is `(1 − θ) v(j) + θ v(j + 1)`. -/
private theorem interp_one {E : Type*} [AddCommGroup E] [Module ℝ E] (h : ℝ)
    (v : (Fin 1 → ℤ) → E) (x : EuclideanSpace ℝ (Fin 1)) :
    interp h v x = (1 - interpFrac h x 0) • v (interpIndex h x) +
      interpFrac h x 0 • v (interpIndex h x + 1) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hc : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  have hone : latticeIndicator ({0} : Finset (Fin 1)) = 1 := by
    funext i
    simp [Subsingleton.elim i 0]
  simp [interp_def, huniv, interpWeight_def, hc, hone]

/-- The value of `unitAtOrigin` at a one-dimensional lattice point. -/
private theorem unitAtOrigin_one_apply (j : Fin 1 → ℤ) :
    unitAtOrigin 1 j = if j 0 = 0 then (fun _ ↦ 1 : Fin 1 → ℝ) else 0 := by
  have hj : j = 0 ↔ j 0 = 0 := ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦ by
    rw [Subsingleton.elim i 0, h, Pi.zero_apply]⟩
  simp [unitAtOrigin, Finsupp.single_apply, ← hj, eq_comm]

/-- **Hat function.** In one dimension, the interpolant of `δ₀` is `max (0, 1 − |x|/|h|)`. -/
theorem interp_unitAtOrigin_one (h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    interp h (unitAtOrigin 1) x = fun _ ↦ max 0 (1 - |x 0| / |h|) := by
  rw [interp_one, unitAtOrigin_one_apply, unitAtOrigin_one_apply]
  set t := x 0 / h with ht
  have hj : interpIndex h x 0 = ⌊t⌋ := by rw [interpIndex_apply, ht]
  have hθ : interpFrac h x 0 = t - ⌊t⌋ := by
    rw [← hj]
    exact eq_sub_of_add_eq' (interpIndex_add_interpFrac h x 0)
  have habs : |x 0| / |h| = |t| := by rw [ht, abs_div]
  have hfl := Int.floor_le t
  have hlt := Int.lt_floor_add_one t
  funext c
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, hj, hθ, habs]
  split_ifs with ha hb hb
  · omega
  · have ht0 : (⌊t⌋ : ℝ) = 0 := by exact_mod_cast ha
    rw [ht0] at hfl hlt ⊢
    simp only [smul_eq_mul, mul_one, Pi.zero_apply, mul_zero, add_zero, sub_zero]
    rw [abs_of_nonneg hfl, max_eq_right (by linarith)]
  · have ht1 : (⌊t⌋ : ℝ) = -1 := by exact_mod_cast (by omega : ⌊t⌋ = -1)
    rw [ht1] at hfl hlt ⊢
    simp only [smul_eq_mul, mul_one, Pi.zero_apply, mul_zero, zero_add]
    rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
    ring
  · simp only [smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]
    have hge : 1 ≤ |t| := by
      rcases lt_or_ge ⌊t⌋ 0 with hneg | hpos
      · have : (⌊t⌋ : ℝ) + 1 ≤ -1 := by exact_mod_cast (by omega : ⌊t⌋ + 1 ≤ -1)
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (1 : ℝ) ≤ ⌊t⌋ := by exact_mod_cast (by omega : 1 ≤ ⌊t⌋)
        rw [abs_of_pos (by linarith)]
        linarith
    rw [max_eq_left (by linarith)]

/-- **Lipschitz constant of the hat function.** Consecutive values of `δ₀` differ by at most `1`,
so its interpolant has Lipschitz constant at most `1/|h|`. -/
theorem norm_interp_unitAtOrigin_one_sub_le (h : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖interp h (unitAtOrigin 1) x - interp h (unitAtOrigin 1) y‖ ≤ 1 / |h| * |x 0 - y 0| := by
  have hv (i : Fin 1) (j : Fin 1 → ℤ) :
      ‖unitAtOrigin 1 (j + Pi.single i 1) - unitAtOrigin 1 j‖ ≤ 1 := by
    rw [unitAtOrigin_one_apply, unitAtOrigin_one_apply]
    split_ifs <;> simp
  simpa using norm_interp_sub_le h hv x y

/-- **The Lipschitz constant `1/|h|` is attained** between the grid points `0` and `h`. -/
theorem norm_interp_unitAtOrigin_one_sub_eq (h : ℝ) :
    ‖interp h (unitAtOrigin 1) (WithLp.toLp 2 fun _ ↦ h) - interp h (unitAtOrigin 1) 0‖ =
      1 / |h| * |h - 0| := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have h1 := interp_toLp_mul hh (unitAtOrigin 1) 1
  have h0 := interp_toLp_mul hh (unitAtOrigin 1) 0
  simp only [Pi.one_apply, Int.cast_one, mul_one] at h1
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, ← Pi.zero_def, WithLp.toLp_zero] at h0
  rw [h1, h0, unitAtOrigin_one_apply, unitAtOrigin_one_apply]
  simp [hh]

/-- **Bilinear function.** In two dimensions, the interpolant of `v(j) = j₁ j₂` is
`x₁ x₂/h²`. -/
theorem interp_bilinear (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    interp h (fun j : Fin 2 → ℤ ↦ (j 0 * j 1 : ℝ)) x = x 0 * x 1 / h ^ 2 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  rw [sq, ← div_mul_div_comm]
  simp [interp_def, huniv, interpWeight_def, hc0, hc1, ← Int.self_sub_floor]
  ring

/-- **Centre of a cell.** In two dimensions, the interpolant of `δ₀` at `(h/2, h/2)` is `1/4`. -/
theorem interp_unitAtOrigin_two_half {h : ℝ} (hh : h ≠ 0) :
    interp h (unitAtOrigin 2) (WithLp.toLp 2 fun _ ↦ h / 2) = fun _ ↦ 1 / 4 := by
  have hidx : interpIndex h (WithLp.toLp 2 fun _ ↦ h / 2 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    funext i
    have : h / 2 / h = 1 / 2 := by field_simp
    norm_num [this, Int.floor_eq_iff]
  have hfrac : interpFrac h (WithLp.toLp 2 fun _ ↦ h / 2 : EuclideanSpace ℝ (Fin 2)) =
      fun _ ↦ 1 / 2 := by
    funext i
    have : h / 2 / h = 1 / 2 := by field_simp
    simp only [interpFrac_apply, this]
    rw [Int.fract, Int.floor_eq_zero_iff.2 (by norm_num)]
    simp
  rw [interp_def, hidx, hfrac, Finset.sum_eq_single ∅ (fun s _ hs ↦ ?_) (by simp)]
  · funext c
    norm_num [interpWeight_def, unitAtOrigin]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hs
    have hne : latticeIndicator s ≠ 0 := fun h0 ↦ by
      simpa [hi] using congrFun h0 i
    simp [unitAtOrigin, Ne.symm hne]

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
