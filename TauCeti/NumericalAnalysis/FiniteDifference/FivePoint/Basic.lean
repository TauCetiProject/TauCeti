/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Calculus.Taylor.Lagrange

/-!
# The five-point Laplacian: truncation error, maximum principle and convergence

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

* `TauCeti.fivePointLaplacian_zero`, `TauCeti.fivePointLaplacian_add`,
  `TauCeti.fivePointLaplacian_neg`, `TauCeti.fivePointLaplacian_sub`,
  `TauCeti.fivePointLaplacian_smul`: the five-point Laplacian is linear in the grid function.
* `TauCeti.abs_fivePointLaplacian_sub_le`: the truncation error. If the two line sections of `u`
  through an interior grid point are `C⁴` on `[0, 1]`, with fourth derivatives bounded by `Mx` and
  `My` between the neighbouring grid points, then `|Δ_h u - Δu| ≤ h² (Mx + My) / 12` there.
* `TauCeti.le_of_fivePointLaplacian_nonneg`: the discrete maximum principle. If `Δ_h v ≥ 0` at the
  interior points and `v ≤ M` at the boundary points, then `v ≤ M` at every grid point.
* `TauCeti.abs_le_of_abs_fivePointLaplacian_le`: the a priori estimate. If `|Δ_h v| ≤ τ` at the
  interior points and `|v| ≤ β` at the boundary points, then `|v| ≤ β + τ / 8` at every grid
  point. The proof compares `v` with the barrier `(x (1 - x) + y (1 - y)) / 4`, whose five-point
  Laplacian is exactly `-1`.
* `TauCeti.eq_of_fivePointLaplacian_eq` and `TauCeti.exists_fivePoint_solution`: the discrete
  Dirichlet problem `-Δ_h U = f` at the interior points, `U = g` at the boundary points, has a
  solution, unique on the grid.
* `TauCeti.abs_sub_le_of_fivePoint`: convergence of the five-point scheme. The discrete solution
  differs from a solution `u` with bounded fourth derivatives by at most `h² (Mx + My) / 96` at
  every grid point, and in the Euclidean norm scaled by `h`.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (7.4.11), p. 585, for the second difference quotient.
* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, 2nd ed.,
  Cambridge University Press, 2008, (8.16), p. 149, for the order of the five-point formula.
* A. Quarteroni, R. Sacco and F. Saleri, *Numerical Mathematics*, 2nd ed., Springer, 2007,
  pp. 541–542, for the one-dimensional form of the maximum principle.
* Stoer and Bulirsch, Theorem (7.4.10), p. 585, for the comparison argument behind the
  convergence bound, in one dimension.
* The proof of the maximum principle is adapted from B. Braams, `lean-NASC`
  (<https://github.com/bjbraams/lean-NASC>), `NASC/FiniteDifferences/Stability.lean`,
  `NASC.fivePoint_nonpos_of_boundary_nonpos`. The comparison step of the convergence bound, from a
  bound on the defect to the constant `1 / 96`, follows `NASC.fivePoint_error_le_of_defect` in
  the same repository.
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

/-- The five-point Laplacian of the zero grid function vanishes. -/
@[simp]
theorem fivePointLaplacian_zero (N : ℕ) (i j : ℕ) : fivePointLaplacian N 0 i j = 0 := by
  simp [fivePointLaplacian_def]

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

/-! ### The discrete Dirichlet problem -/

/-- The barrier `φ (x, y) = (x (1 - x) + y (1 - y)) / 4` at the grid point `(i / N, j / N)`. -/
private noncomputable def barrier (N : ℕ) (i j : ℕ) : ℝ :=
  ((i : ℝ) * (N - i) + j * (N - j)) / (4 * (N : ℝ) ^ 2)

/-- The barrier satisfies `Δ_h φ = -1` exactly at the interior points. -/
private theorem fivePointLaplacian_barrier {N i j : ℕ} (hi : 0 < i) (hiN : i < N) (hj : 0 < j) :
    fivePointLaplacian N (barrier N) i j = -1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  simp only [fivePointLaplacian_def, barrier, Nat.cast_add_one, Nat.cast_pred hi,
    Nat.cast_pred hj]
  field_simp
  ring

/-- The barrier lies between `0` and `1 / 8` on the grid. -/
private theorem barrier_mem_Icc {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    barrier N i j ∈ Icc 0 (1 / 8) := by
  have hi' : (i : ℝ) ≤ N := mod_cast hi
  have hj' : (j : ℝ) ≤ N := mod_cast hj
  rcases (Nat.zero_le N).eq_or_lt with rfl | hN
  · simp [barrier]
  have hN' : (0 : ℝ) < N := mod_cast hN
  refine ⟨div_nonneg (by nlinarith) (by positivity), ?_⟩
  rw [barrier, div_le_iff₀ (mul_pos four_pos (pow_pos hN' 2))]
  nlinarith [sq_nonneg ((N : ℝ) - 2 * i), sq_nonneg ((N : ℝ) - 2 * j)]

/-- The one-sided a priori estimate: if `Δ_h v ≥ -τ` at the interior points and `v ≤ β` at the
boundary points, then `v ≤ β + τ / 8` at every grid point. -/
private theorem le_add_of_neg_le_fivePointLaplacian (N : ℕ) (v : ℕ → ℕ → ℝ) {β τ : ℝ}
    (hτ : 0 ≤ τ) (hΔ : ∀ i j, 0 < i → i < N → 0 < j → j < N → -τ ≤ fivePointLaplacian N v i j)
    (hbdry : ∀ i j, i ≤ N → j ≤ N → (i = 0 ∨ i = N ∨ j = 0 ∨ j = N) → v i j ≤ β)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) : v i j ≤ β + τ / 8 := by
  -- Compare `v` with the barrier: `v - τ φ` is subharmonic and at most `β` on the boundary.
  have h := le_of_fivePointLaplacian_nonneg N (v - τ • barrier N) β
    (fun i j hi hiN hj _ ↦ by
      rw [fivePointLaplacian_sub, fivePointLaplacian_smul, fivePointLaplacian_barrier hi hiN hj]
      linarith [hΔ i j hi hiN hj ‹_›])
    (fun i j hi hj hb ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hbdry i j hi hj hb, mul_nonneg hτ (barrier_mem_Icc hi hj).1])
    i j hi hj
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_left (barrier_mem_Icc hi hj).2 hτ]

/-- **The a priori estimate for the five-point Laplacian.** If `|Δ_h v| ≤ τ` at the interior
points and `|v| ≤ β` at the boundary points of the grid, then `|v| ≤ β + τ / 8` at every grid
point. -/
theorem abs_le_of_abs_fivePointLaplacian_le (N : ℕ) (v : ℕ → ℕ → ℝ) {β τ : ℝ} (hτ : 0 ≤ τ)
    (hΔ : ∀ i j, 0 < i → i < N → 0 < j → j < N → |fivePointLaplacian N v i j| ≤ τ)
    (hbdry : ∀ i j, i ≤ N → j ≤ N → (i = 0 ∨ i = N ∨ j = 0 ∨ j = N) → |v i j| ≤ β)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) : |v i j| ≤ β + τ / 8 := by
  refine abs_le.2 ⟨?_, le_add_of_neg_le_fivePointLaplacian N v hτ
    (fun i j hi hiN hj hjN ↦ (abs_le.1 (hΔ i j hi hiN hj hjN)).1)
    (fun i j hi hj hb ↦ (abs_le.1 (hbdry i j hi hj hb)).2) hi hj⟩
  have h := le_add_of_neg_le_fivePointLaplacian N (-v) hτ
    (fun i j hi hiN hj hjN ↦ by
      rw [fivePointLaplacian_neg, neg_le_neg_iff]
      exact (abs_le.1 (hΔ i j hi hiN hj hjN)).2)
    (fun i j hi hj hb ↦ neg_le.1 (abs_le.1 (hbdry i j hi hj hb)).1) hi hj
  simp only [Pi.neg_apply] at h
  linarith

/-- **Uniqueness for the discrete Dirichlet problem.** Two grid functions with the same
five-point Laplacian at the interior points and the same values at the boundary points agree at
every grid point. -/
theorem eq_of_fivePointLaplacian_eq (N : ℕ) {U V : ℕ → ℕ → ℝ}
    (hΔ : ∀ i j, 0 < i → i < N → 0 < j → j < N →
      fivePointLaplacian N U i j = fivePointLaplacian N V i j)
    (hbdry : ∀ i j, i ≤ N → j ≤ N → (i = 0 ∨ i = N ∨ j = 0 ∨ j = N) → U i j = V i j)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) : U i j = V i j := by
  have h := abs_le_of_abs_fivePointLaplacian_le N (U - V) le_rfl
    (fun i j hi hiN hj hjN ↦ by simp [hΔ i j hi hiN hj hjN])
    (fun i j hi hj hb ↦ by simp [hbdry i j hi hj hb]) (β := 0) hi hj
  simp only [zero_add, zero_div, abs_nonpos_iff, Pi.sub_apply, sub_eq_zero] at h
  exact h

/-- The grid function on `ℕ × ℕ` extending a function on the grid `{0, …, N}²` by `0`. -/
private def extendGrid (N : ℕ) : ((Fin (N + 1) × Fin (N + 1)) → ℝ) →ₗ[ℝ] ℕ → ℕ → ℝ where
  toFun w i j := if h : i ≤ N ∧ j ≤ N then
    w (⟨i, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩) else 0
  map_add' w w' := by
    ext i j
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c w := by
    ext i j
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private theorem extendGrid_apply {N i j : ℕ} (w : (Fin (N + 1) × Fin (N + 1)) → ℝ) (hi : i ≤ N)
    (hj : j ≤ N) :
    extendGrid N w i j = w (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩) := by
  simp [extendGrid, hi, hj]

/-- The linear map of the discrete Dirichlet problem on the grid `{0, …, N}²`: `-Δ_h` at the
interior points and the value at the boundary points. -/
private def dirichletMap (N : ℕ) :
    ((Fin (N + 1) × Fin (N + 1)) → ℝ) →ₗ[ℝ] (Fin (N + 1) × Fin (N + 1)) → ℝ where
  toFun w p := if 0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < N ∧ 0 < (p.2 : ℕ) ∧ (p.2 : ℕ) < N then
      -fivePointLaplacian N (extendGrid N w) p.1 p.2 else w p
  map_add' w w' := by
    ext p
    dsimp only [Pi.add_apply]
    split_ifs
    · rw [map_add, fivePointLaplacian_add, neg_add]
    · rfl
  map_smul' c w := by
    ext p
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [map_smul, fivePointLaplacian_smul, smul_eq_mul, mul_neg]
    · rfl

private theorem dirichletMap_apply {N : ℕ} (w : (Fin (N + 1) × Fin (N + 1)) → ℝ)
    (p : Fin (N + 1) × Fin (N + 1)) :
    dirichletMap N w p = if 0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < N ∧ 0 < (p.2 : ℕ) ∧ (p.2 : ℕ) < N then
      -fivePointLaplacian N (extendGrid N w) p.1 p.2 else w p :=
  rfl

private theorem dirichletMap_apply_of_interior {N i j : ℕ} (w : (Fin (N + 1) × Fin (N + 1)) → ℝ)
    (hi : 0 < i) (hiN : i < N) (hj : 0 < j) (hjN : j < N) :
    dirichletMap N w (⟨i, by lia⟩, ⟨j, by lia⟩) = -fivePointLaplacian N (extendGrid N w) i j := by
  rw [dirichletMap_apply, ite_eq_left ⟨hi, hiN, hj, hjN⟩]

private theorem dirichletMap_apply_of_boundary {N i j : ℕ} (w : (Fin (N + 1) × Fin (N + 1)) → ℝ)
    (hi : i ≤ N) (hj : j ≤ N) (hb : i = 0 ∨ i = N ∨ j = 0 ∨ j = N) :
    dirichletMap N w (⟨i, by lia⟩, ⟨j, by lia⟩) = extendGrid N w i j := by
  rw [dirichletMap_apply, ite_eq_right (by dsimp only; lia), extendGrid_apply w hi hj]

/-- **Existence for the discrete Dirichlet problem.** For all interior data `f` and boundary data
`g`, some grid function `U` satisfies `-Δ_h U = f` at the interior points and `U = g` at the
boundary points. By `TauCeti.eq_of_fivePointLaplacian_eq`, its values on the grid are unique. -/
theorem exists_fivePoint_solution (N : ℕ) (f g : ℕ → ℕ → ℝ) :
    ∃ U : ℕ → ℕ → ℝ, (∀ i j, 0 < i → i < N → 0 < j → j < N →
        -fivePointLaplacian N U i j = f i j) ∧
      ∀ i j, i ≤ N → j ≤ N → (i = 0 ∨ i = N ∨ j = 0 ∨ j = N) → U i j = g i j := by
  -- Uniqueness makes the Dirichlet map on the finite grid injective, hence surjective.
  have hinj : Function.Injective (dirichletMap N) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hint (i j : ℕ) (hi : 0 < i) (hiN : i < N) (hj : 0 < j) (hjN : j < N) :
        fivePointLaplacian N (extendGrid N w) i j = 0 := by
      have := congrFun hw (⟨i, by lia⟩, ⟨j, by lia⟩)
      rwa [dirichletMap_apply_of_interior w hi hiN hj hjN, Pi.zero_apply, neg_eq_zero] at this
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [← extendGrid_apply w (by lia) (by lia)]
    refine eq_of_fivePointLaplacian_eq N (V := 0)
      (fun i j hi hiN hj hjN ↦ by simp [hint i j hi hiN hj hjN])
      (fun i j hi hj hb ↦ ?_) (by lia) (by lia)
    exact (dirichletMap_apply_of_boundary w hi hj hb).symm.trans (congrFun hw _)
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj
    fun p ↦ if 0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < N ∧ 0 < (p.2 : ℕ) ∧ (p.2 : ℕ) < N then
      f p.1 p.2 else g p.1 p.2
  refine ⟨extendGrid N w, fun i j hi hiN hj hjN ↦ ?_, fun i j hi hj hb ↦ ?_⟩
  · have := congrFun hw (⟨i, by lia⟩, ⟨j, by lia⟩)
    rwa [dirichletMap_apply_of_interior w hi hiN hj hjN, ite_eq_left ⟨hi, hiN, hj, hjN⟩] at this
  · have := congrFun hw (⟨i, by lia⟩, ⟨j, by lia⟩)
    rwa [dirichletMap_apply_of_boundary w hi hj hb, ite_eq_right (by dsimp only; lia)] at this

/-- The Euclidean norm, scaled by `1 / N`, of a grid function bounded by `c` at the interior
points is at most `c`: it sums at most `N²` squares. -/
private theorem scaled_sqrt_sum_sq_le {N : ℕ} {e : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ i j, 0 < i → i < N → 0 < j → j < N → |e i j| ≤ c) :
    1 / (N : ℝ) * √(∑ i ∈ Finset.Ioo 0 N, ∑ j ∈ Finset.Ioo 0 N, e i j ^ 2) ≤ c := by
  have hsum : ∑ i ∈ Finset.Ioo 0 N, ∑ j ∈ Finset.Ioo 0 N, e i j ^ 2 ≤ ((N : ℝ) * c) ^ 2 := by
    calc ∑ i ∈ Finset.Ioo 0 N, ∑ j ∈ Finset.Ioo 0 N, e i j ^ 2
        ≤ ∑ _i ∈ Finset.Ioo 0 N, ∑ _j ∈ Finset.Ioo 0 N, c ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ioo] at hi hj
          exact sq_le_sq.2 ((he i j hi.1 hi.2 hj.1 hj.2).trans (le_abs_self c))
      _ ≤ ((N : ℝ) * c) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
          have : ((N - 1 : ℕ) : ℝ) ≤ N := mod_cast N.sub_le 1
          nlinarith [mul_le_mul_of_nonneg_right
            (mul_le_mul this this (by positivity) (by positivity)) (sq_nonneg c)]
  rcases (Nat.zero_le N).eq_or_lt with rfl | hN
  · simpa using hc
  calc 1 / (N : ℝ) * √(∑ i ∈ Finset.Ioo 0 N, ∑ j ∈ Finset.Ioo 0 N, e i j ^ 2)
      ≤ 1 / (N : ℝ) * (N * c) := by
        gcongr
        exact Real.sqrt_le_iff.2 ⟨by positivity, hsum⟩
    _ = c := by field_simp

/-- **Convergence of the five-point scheme.** Let the line sections of `u` along the interior grid
lines be `C⁴` on `[0, 1]`, with fourth derivatives bounded in absolute value on `(0, 1)` by `Mx`
and `My`. If the grid function `U` satisfies `Δ_h U = Δu` at the interior points and `U = u` at
the boundary points, then `|u - U| ≤ h² (Mx + My) / 96` at every grid point, and so does the
scaled Euclidean norm `h (∑ |u - U|²)^(1/2)` of the error at the interior points, for
`h = 1 / N`. The derivatives are taken within `[0, 1]`. -/
theorem abs_sub_le_of_fivePoint {u : ℝ → ℝ → ℝ} {Mx My : ℝ} (N : ℕ) (hM : 0 ≤ Mx + My)
    (hx : ∀ j, 0 < j → j < N → ContDiffOn ℝ 4 (fun x => u x (j / N)) (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDerivWithin 4 (fun x => u x (j / N)) (Icc 0 1) x| ≤ Mx)
    (hy : ∀ i, 0 < i → i < N → ContDiffOn ℝ 4 (u (i / N)) (Icc 0 1) ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, |iteratedDerivWithin 4 (u (i / N)) (Icc 0 1) y| ≤ My)
    (U : ℕ → ℕ → ℝ)
    (hU : ∀ i j, 0 < i → i < N → 0 < j → j < N →
      fivePointLaplacian N U i j =
        iteratedDerivWithin 2 (fun x => u x (j / N)) (Icc 0 1) (i / N) +
          iteratedDerivWithin 2 (u (i / N)) (Icc 0 1) (j / N))
    (hbdry : ∀ i j, i ≤ N → j ≤ N → (i = 0 ∨ i = N ∨ j = 0 ∨ j = N) →
      U i j = u (i / N) (j / N)) :
    (∀ i j, i ≤ N → j ≤ N → |u (i / N) (j / N) - U i j| ≤ (Mx + My) / (96 * (N : ℝ) ^ 2)) ∧
      1 / (N : ℝ) * √(∑ i ∈ Finset.Ioo 0 N, ∑ j ∈ Finset.Ioo 0 N,
        (u (i / N) (j / N) - U i j) ^ 2) ≤ (Mx + My) / (96 * (N : ℝ) ^ 2) := by
  set c := (Mx + My) / (96 * (N : ℝ) ^ 2)
  have hc : 0 ≤ c := by positivity
  -- The neighbourhood of an interior grid coordinate lies in `(0, 1)`.
  have hsub (a : ℕ) (ha : 0 < a) (haN : a < N) :
      Ioo (((a : ℝ) - 1) / N) ((a + 1) / N) ⊆ Ioo 0 1 := by
    have hN : (0 : ℝ) < N := mod_cast ha.trans haN
    have ha' : (1 : ℝ) ≤ a := mod_cast ha
    have haN' : (a : ℝ) + 1 ≤ N := mod_cast haN
    refine Ioo_subset_Ioo (div_nonneg (by linarith) hN.le) ?_
    rwa [div_le_one hN]
  -- The pointwise bound: the truncation error is the five-point Laplacian of the error.
  have hpt (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) : |u (i / N) (j / N) - U i j| ≤ c := by
    have h := abs_le_of_abs_fivePointLaplacian_le N ((fun a b : ℕ => u (a / N) (b / N)) - U)
      (β := 0) (τ := (Mx + My) / (12 * (N : ℝ) ^ 2)) (by positivity)
      (fun i j hi hiN hj hjN ↦ by
        rw [fivePointLaplacian_sub, hU i j hi hiN hj hjN]
        exact abs_fivePointLaplacian_sub_le N (hx j hj hjN).1
          (fun x hx' ↦ (hx j hj hjN).2 x (hsub i hi hiN hx')) (hy i hi hiN).1
          (fun y hy' ↦ (hy i hi hiN).2 y (hsub j hj hjN hy')) hi hiN hj hjN)
      (fun i j hi hj hb ↦ by simp [hbdry i j hi hj hb]) hi hj
    rw [Pi.sub_apply, zero_add] at h
    convert h using 1
    rw [div_div, show (12 : ℝ) * N ^ 2 * 8 = 96 * N ^ 2 by ring]
  exact ⟨hpt, scaled_sqrt_sum_sq_le hc fun i j _ hiN _ hjN ↦ hpt i j hiN.le hjN.le⟩

end TauCeti
