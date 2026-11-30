/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint

/-!
# Checks for the nearest-point retraction onto a closed subgroup of `U(n)`

YangMillsConnectionsAndCaloricGauge §1.2, computing the nearest-point retraction
`π_G = ClosedSubgroup.matrixNearestPoint` itself.

* `G = {±1}`: if every element of `G` is `1` or `-1`, then `π_G M = 1` whenever `re tr M > 0`, and
  `π_G M = -1` whenever `re tr M < 0` and `-1 ∈ G`. For `1 × 1` matrices this is `π_G z = 1` for
  `Re z > 0` and `π_G z = -1` for `Re z < 0`.
* `G = U(1)`: `π_G (r e^{iθ}) = e^{iθ}` for `r > 0`, so `π_G (1 + i) = (1 + i) / √2`, and
  `dπ_G(1)(a + ib) = ib`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate

namespace TauCeti.Examples.MatrixNearestPoint

section PlusMinusOne

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- `‖M + 1‖² - ‖M - 1‖² = 4 re tr M` for the Frobenius norm. -/
private theorem norm_add_one_sq_sub_norm_sub_one_sq (M : Matrix n n 𝕜) :
    ‖M + 1‖ ^ 2 - ‖M - 1‖ ^ 2 = 4 * RCLike.re M.trace := by
  have h : inner ℝ M (1 : Matrix n n 𝕜) = RCLike.re M.trace := by
    rw [Matrix.frobenius_real_inner_eq_re_inner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.mul_one, Matrix.trace_conjTranspose, RCLike.star_def, RCLike.conj_re]
  rw [norm_add_sq_real, norm_sub_sq_real, h]
  ring

/-- **`π_G` for `G ⊆ {±1}`.** If every element of `G` is `1` or `-1`, then `π_G M = 1` whenever
`re tr M > 0`. -/
example (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (hG : ∀ g ∈ G, (g : Matrix n n 𝕜) = 1 ∨ (g : Matrix n n 𝕜) = -1) {M : Matrix n n 𝕜}
    (hM : 0 < RCLike.re M.trace) : G.matrixNearestPoint M = 1 := by
  obtain ⟨g, hg, hgM⟩ := G.matrixNearestPoint_mem M
  rcases hG g hg with h | h
  · rw [← hgM, h]
  -- Otherwise `-1` would be at least as close to `M` as `1`.
  have hmin := G.isMinOn_matrixNearestPoint M ⟨1, G.one_mem, rfl⟩
  rw [← hgM, h] at hmin
  have hle : ‖M + 1‖ ≤ ‖M - 1‖ := by simpa [dist_eq_norm] using hmin
  nlinarith [norm_add_one_sq_sub_norm_sub_one_sq M, norm_nonneg (M + 1), norm_nonneg (M - 1)]

/-- **`π_G` for `G = {±1}`.** If every element of `G` is `1` or `-1` and `-1 ∈ G`, then
`π_G M = -1` whenever `re tr M < 0`. -/
example (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (hG : ∀ g ∈ G, (g : Matrix n n 𝕜) = 1 ∨ (g : Matrix n n 𝕜) = -1)
    {u : Matrix.unitaryGroup n 𝕜} (hu : u ∈ G) (hu1 : (u : Matrix n n 𝕜) = -1) {M : Matrix n n 𝕜}
    (hM : RCLike.re M.trace < 0) : G.matrixNearestPoint M = -1 := by
  obtain ⟨g, hg, hgM⟩ := G.matrixNearestPoint_mem M
  rcases hG g hg with h | h
  swap
  · rw [← hgM, h]
  -- Otherwise `1` would be at least as close to `M` as `-1`.
  have hmin := G.isMinOn_matrixNearestPoint M ⟨u, hu, rfl⟩
  rw [← hgM, h, hu1] at hmin
  have hle : ‖M - 1‖ ≤ ‖M + 1‖ := by simpa [dist_eq_norm] using hmin
  nlinarith [norm_add_one_sq_sub_norm_sub_one_sq M, norm_nonneg (M + 1), norm_nonneg (M - 1)]

end PlusMinusOne

section UnitaryOne

/-- The Frobenius norm of a `1 × 1` matrix is the norm of its entry. -/
private theorem norm_of_fin_one (a : ℂ) : ‖!![a]‖ = ‖a‖ := by
  have h := Matrix.frobenius_norm_sq_eq_sum_norm_sq !![a]
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.empty_val'] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- A `1 × 1` matrix is unitary when its entry has norm `1`. -/
private theorem mem_unitaryGroup_of_fin_one {a : ℂ} (ha : ‖a‖ = 1) :
    !![a] ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Complex.conj_mul', ha]

/-- **`π_G` for `G = U(1)`.** For `z ≠ 0`, `π_{U(1)} z = z / |z|`: in polar form
`π (r e^{iθ}) = e^{iθ}` for `r > 0`. -/
theorem matrixNearestPoint_of_fin_one (G : ClosedSubgroup (Matrix.unitaryGroup (Fin 1) ℂ))
    (hG : ∀ g, g ∈ G) {z : ℂ} (hz : z ≠ 0) :
    G.matrixNearestPoint !![z] = !![z / ‖z‖] := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hu : ‖z / ‖z‖‖ = 1 := by simp [hz'.ne']
  obtain ⟨g, -, hgM⟩ := G.matrixNearestPoint_mem !![z]
  -- The nearest point is a `1 × 1` unitary `!![w]` with `|w| = 1`.
  set w := (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0
  have hg : (g : Matrix (Fin 1) (Fin 1) ℂ) = !![w] := by
    ext i j
    fin_cases i; fin_cases j
    rfl
  have hw : ‖w‖ = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 g.property) 0) 0
    rw [hg] at h
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.empty_val', Fin.default_eq_zero, Matrix.one_apply_eq, RCLike.star_def] at h
    have h' : (‖w‖ : ℂ) ^ 2 = 1 := by rw [← Complex.conj_mul', h]
    have h'' : ‖w‖ ^ 2 = 1 := by exact_mod_cast h'
    nlinarith [norm_nonneg w]
  -- `|z - w| ≤ |z - z / |z|| = |z| - 1` forces `w = z / |z|`.
  have hmin := G.isMinOn_matrixNearestPoint !![z]
    ⟨⟨!![z / ‖z‖], mem_unitaryGroup_of_fin_one hu⟩, hG _, rfl⟩
  rw [← hgM, hg] at hmin
  have hle : ‖z - w‖ ≤ ‖z - z / ‖z‖‖ := by
    simpa [dist_eq_norm, Matrix.of_sub_of, norm_of_fin_one] using hmin
  have hzu : ‖z - z / ‖z‖‖ = |‖z‖ - 1| := by
    have : z - z / ‖z‖ = ((1 : ℝ) - ‖z‖⁻¹) • z := by
      rw [sub_smul, one_smul, Complex.real_smul, div_eq_inv_mul]
      push_cast
      ring
    rw [this, norm_smul, Real.norm_eq_abs,
      show ‖z‖ - 1 = (1 - ‖z‖⁻¹) * ‖z‖ by field_simp, abs_mul, abs_of_pos hz']
  -- Expanding the squares, `⟪z, w⟫ ≥ ‖z‖ = ‖z‖ ‖w‖`, the equality case of Cauchy–Schwarz.
  have hsq := norm_sub_sq_real z w
  have hcs := real_inner_le_norm z w
  rw [hw, mul_one] at hcs
  have hin : inner ℝ z w = ‖z‖ * ‖w‖ := by
    rw [hw, mul_one]
    refine le_antisymm hcs ?_
    have h2 : ‖z - w‖ ^ 2 ≤ (‖z‖ - 1) ^ 2 := by
      rw [← sq_abs (‖z‖ - 1), ← hzu]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith
  have hzw := (inner_eq_norm_mul_iff_real.1 hin)
  rw [hw, one_smul, Complex.real_smul] at hzw
  have hwz : w = z / ‖z‖ := by
    rw [eq_div_iff (by exact_mod_cast hz'.ne'), mul_comm]
    exact hzw.symm
  rw [← hgM, hg, hwz]

/-- **`π_{U(1)} (1 + i) = (1 + i) / √2`.** -/
example (G : ClosedSubgroup (Matrix.unitaryGroup (Fin 1) ℂ)) (hG : ∀ g, g ∈ G) :
    G.matrixNearestPoint !![1 + Complex.I] = !![(1 + Complex.I) / √2] := by
  have h : ‖1 + Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  rw [matrixNearestPoint_of_fin_one G hG (by simp [Complex.ext_iff]), h]

/-- **The derivative of `π_{U(1)}` at `1`** is `a + ib ↦ ib`, the projection onto `𝔤 = iℝ`. -/
example (G : ClosedSubgroup (Matrix.unitaryGroup (Fin 1) ℂ)) (hG : ∀ g, g ∈ G) (a b : ℝ) :
    fderiv ℝ G.matrixNearestPoint 1 !![a + b * Complex.I] = !![b * Complex.I] := by
  rw [ClosedSubgroup.fderiv_matrixNearestPoint_one_of_forall_mem hG]
  ext i j
  fin_cases i; fin_cases j
  simp [Complex.ext_iff]
  ring

end UnitaryOne

end TauCeti.Examples.MatrixNearestPoint
