/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.Taylor.Lagrange

/-!
# The five-point Laplacian: truncation error and the discrete maximum principle

Grid functions on the unit square with mesh `h = 1 / N` are functions `v : ℕ → ℕ → ℝ`, where
`v i j` is the value at the point `(i / N, j / N)` and only the values with `i, j ≤ N` matter.
The five-point Laplacian is the difference quotient
`Δ_h v (i, j) = h⁻² (v (i + 1, j) + v (i - 1, j) + v (i, j + 1) + v (i, j - 1) - 4 v (i, j))`.
It is meant for the interior points `0 < i, j < N`: natural number subtraction makes
`v (i - 1) j = v i j` at `i = 0`.

## Main definitions

* `TauCeti.fivePointLaplacian N v i j`: the five-point Laplacian of the grid function `v` at
  `(i, j)` for the mesh `1 / N`.

## Main results

* `TauCeti.fivePointLaplacian_add`, `TauCeti.fivePointLaplacian_neg`,
  `TauCeti.fivePointLaplacian_sub`, `TauCeti.fivePointLaplacian_smul`: the five-point Laplacian
  is linear in the grid function.
* `TauCeti.abs_fivePointLaplacian_sub_le`: the truncation error. If the two line sections of `u`
  through an interior grid point are `C⁴` on `[0, 1]`, with fourth derivatives bounded by `Mx` and
  `My` between the neighbouring grid points, then `|Δ_h u - Δu| ≤ h² (Mx + My) / 12` there.
* `TauCeti.le_of_fivePointLaplacian_nonneg`: the discrete maximum principle. If `Δ_h v ≥ 0` at the
  interior points and `v ≤ M` at the boundary points, then `v ≤ M` at every grid point.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (7.4.11), p. 585, for the second difference quotient.
* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, 2nd ed.,
  Cambridge University Press, 2008, (8.16), p. 149, for the order of the five-point formula.
* A. Quarteroni, R. Sacco and F. Saleri, *Numerical Mathematics*, 2nd ed., Springer, 2007,
  pp. 541–542, for the one-dimensional form of the maximum principle.
* The proof of the maximum principle is adapted from B. Braams, `lean-NASC`
  (<https://github.com/bjbraams/lean-NASC>), `NASC/FiniteDifferences/Stability.lean`,
  `NASC.fivePoint_nonpos_of_boundary_nonpos`.
-/

public section

open Set

namespace TauCeti

/-- The five-point Laplacian `Δ_h v` of a grid function `v` at `(i, j)` for the mesh `h = 1 / N`.
Natural number subtraction makes `v (i - 1) j = v i j` at `i = 0`, so it is meant for interior
points only. -/
def fivePointLaplacian (N : ℕ) (v : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (N : ℝ) ^ 2 * (v (i + 1) j + v (i - 1) j + v i (j + 1) + v i (j - 1) - 4 * v i j)

/-- The defining formula of `fivePointLaplacian`, with natural number subtraction in `i - 1` and
`j - 1`. -/
theorem fivePointLaplacian_def (N : ℕ) (v : ℕ → ℕ → ℝ) (i j : ℕ) :
    fivePointLaplacian N v i j =
      (N : ℝ) ^ 2 * (v (i + 1) j + v (i - 1) j + v i (j + 1) + v i (j - 1) - 4 * v i j) :=
  (rfl)

/-- The five-point Laplacian is additive. -/
@[simp]
theorem fivePointLaplacian_add (N : ℕ) (v w : ℕ → ℕ → ℝ) (i j : ℕ) :
    fivePointLaplacian N (v + w) i j = fivePointLaplacian N v i j + fivePointLaplacian N w i j := by
  simp only [fivePointLaplacian_def, Pi.add_apply]
  ring

/-- The five-point Laplacian commutes with negation. -/
@[simp]
theorem fivePointLaplacian_neg (N : ℕ) (v : ℕ → ℕ → ℝ) (i j : ℕ) :
    fivePointLaplacian N (-v) i j = -fivePointLaplacian N v i j := by
  simp only [fivePointLaplacian_def, Pi.neg_apply]
  ring

/-- The five-point Laplacian of a difference of grid functions. -/
@[simp]
theorem fivePointLaplacian_sub (N : ℕ) (v w : ℕ → ℕ → ℝ) (i j : ℕ) :
    fivePointLaplacian N (v - w) i j = fivePointLaplacian N v i j - fivePointLaplacian N w i j := by
  simp only [fivePointLaplacian_def, Pi.sub_apply]
  ring

/-- The five-point Laplacian commutes with multiplication by a scalar. -/
@[simp]
theorem fivePointLaplacian_smul (N : ℕ) (c : ℝ) (v : ℕ → ℕ → ℝ) (i j : ℕ) :
    fivePointLaplacian N (c • v) i j = c * fivePointLaplacian N v i j := by
  simp only [fivePointLaplacian_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- The second difference quotient on the grid of mesh `1 / N` at an interior point `k / N` of
`[0, 1]`: it differs from the second derivative by at most `M / (12 N²)`, where `M` bounds the
fourth derivative between the two neighbouring grid points. -/
private theorem abs_gridSecondDifference_sub_le {g : ℝ → ℝ} {M : ℝ} {N k : ℕ} (hk : 0 < k)
    (hkN : k < N) (hg : ContDiffOn ℝ 4 g (Icc 0 1))
    (hM : ∀ x ∈ Ioo (((k : ℝ) - 1) / N) (((k : ℝ) + 1) / N),
      |iteratedDerivWithin 4 g (Icc 0 1) x| ≤ M) :
    |(N : ℝ) ^ 2 * (g ((k + 1 : ℕ) / N) + g ((k - 1 : ℕ) / N) - 2 * g (k / N)) -
        iteratedDerivWithin 2 g (Icc 0 1) (k / N)| ≤ M / (12 * (N : ℝ) ^ 2) := by
  have hN : (0 : ℝ) < N := mod_cast hk.trans hkN
  have hr : ((k + 1 : ℕ) : ℝ) / N = k / N + 1 / N := by
    rw [Nat.cast_add_one, add_div]
  have hl : ((k - 1 : ℕ) : ℝ) / N = k / N - 1 / N := by
    rw [Nat.cast_pred hk, sub_div]
  have h := abs_secondDifference_sub_iteratedDerivWithin_le (x := k / N) (h := 1 / N) (M := M)
    (by positivity) (convex_Icc 0 1)
    ⟨by rw [← hl]; positivity,
      by rw [← hl, div_le_one hN]; exact mod_cast (k.sub_le 1).trans hkN.le⟩
    ⟨by rw [← hr]; positivity, by rw [← hr, div_le_one hN]; exact mod_cast hkN⟩ hg
    (by rw [← sub_div, ← add_div]; exact hM)
  rw [← hl, ← hr] at h
  have e₁ : (N : ℝ) ^ 2 * (g ((k + 1 : ℕ) / N) + g ((k - 1 : ℕ) / N) - 2 * g (k / N)) =
      (g ((k + 1 : ℕ) / N) - 2 * g (k / N) + g ((k - 1 : ℕ) / N)) / (1 / (N : ℝ)) ^ 2 := by
    field_simp
    ring
  have e₂ : M / (12 * (N : ℝ) ^ 2) = (1 / (N : ℝ)) ^ 2 * M / 12 := by
    field_simp
  rw [e₁, e₂]
  exact h

/-- **The truncation error of the five-point formula.** Let `(i / N, j / N)` be an interior grid
point of the unit square. If the two line sections of `u` through it are `C⁴` on `[0, 1]`, with
fourth derivatives bounded in absolute value by `Mx` and `My` between the neighbouring grid points,
then `|Δ_h u - Δu| ≤ h² (Mx + My) / 12` there, for `h = 1 / N`. The derivatives are taken within
`[0, 1]`. -/
theorem abs_fivePointLaplacian_sub_le {u : ℝ → ℝ → ℝ} {Mx My : ℝ} (N : ℕ) {i j : ℕ}
    (hx : ContDiffOn ℝ 4 (fun x => u x (j / N)) (Icc 0 1))
    (hMx : ∀ x ∈ Ioo (((i : ℝ) - 1) / N) (((i : ℝ) + 1) / N),
      |iteratedDerivWithin 4 (fun x => u x (j / N)) (Icc 0 1) x| ≤ Mx)
    (hy : ContDiffOn ℝ 4 (u (i / N)) (Icc 0 1))
    (hMy : ∀ y ∈ Ioo (((j : ℝ) - 1) / N) (((j : ℝ) + 1) / N),
      |iteratedDerivWithin 4 (u (i / N)) (Icc 0 1) y| ≤ My)
    (hi : 0 < i) (hiN : i < N) (hj : 0 < j) (hjN : j < N) :
    |fivePointLaplacian N (fun a b => u (a / N) (b / N)) i j -
        (iteratedDerivWithin 2 (fun x => u x (j / N)) (Icc 0 1) (i / N) +
          iteratedDerivWithin 2 (u (i / N)) (Icc 0 1) (j / N))| ≤
      (Mx + My) / (12 * (N : ℝ) ^ 2) := by
  have h₁ := abs_gridSecondDifference_sub_le hi hiN hx hMx
  have h₂ := abs_gridSecondDifference_sub_le hj hjN hy hMy
  rw [add_div]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
  rw [fivePointLaplacian_def]
  ring

/-- **The discrete maximum principle.** If the five-point Laplacian of a grid function `v` is
nonnegative at the interior points `0 < i, j < N` and `v ≤ M` at the boundary points of the grid,
then `v ≤ M` at every grid point. -/
theorem le_of_fivePointLaplacian_nonneg (N : ℕ) (v : ℕ → ℕ → ℝ) (M : ℝ)
    (hsub : ∀ i j, 0 < i → i < N → 0 < j → j < N → 0 ≤ fivePointLaplacian N v i j)
    (hbdry : ∀ i j, i ≤ N → j ≤ N → (i = 0 ∨ i = N ∨ j = 0 ∨ j = N) → v i j ≤ M) :
    ∀ i j, i ≤ N → j ≤ N → v i j ≤ M := by
  -- Take a grid point `(a, b)` where `v` is largest.
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image (Finset.Iic N ×ˢ Finset.Iic N)
    (fun p : ℕ × ℕ ↦ v p.1 p.2) ⟨(0, 0), by simp⟩
  have hupper (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) : v i j ≤ v a b :=
    hmax (i, j) (by simp [hi, hj])
  obtain ⟨ha, hb⟩ : a ≤ N ∧ b ≤ N := by simpa using hab
  -- The maximum spreads to the left along the row `b` until it reaches the boundary.
  have hleft (k : ℕ) : k ≤ N → v k b = v a b → v a b ≤ M := by
    induction k with
    | zero => exact fun _ h0 ↦ h0 ▸ hbdry 0 b (Nat.zero_le N) hb (Or.inl rfl)
    | succ k ih =>
      intro hk hkv
      by_cases hint : k + 1 < N ∧ 0 < b ∧ b < N
      · have hs := hsub (k + 1) b k.succ_pos hint.1 hint.2.1 hint.2.2
        rw [fivePointLaplacian_def, Nat.add_sub_cancel] at hs
        have hN : (0 : ℝ) < N := mod_cast Nat.zero_lt_of_lt hint.1
        have hs' := nonneg_of_mul_nonneg_right hs (pow_pos hN 2)
        refine ih (by lia) (le_antisymm (hupper k b (by lia) hb) ?_)
        linarith [hupper (k + 1 + 1) b (by lia) hb, hupper (k + 1) (b - 1) hk (by lia),
          hupper (k + 1) (b + 1) hk (by lia)]
      · exact hkv ▸ hbdry (k + 1) b hk hb (by lia)
  exact fun i j hi hj ↦ (hupper i j hi hj).trans (hleft a ha rfl)

end TauCeti
