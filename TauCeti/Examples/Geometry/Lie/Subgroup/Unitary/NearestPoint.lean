/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Examples
public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Checks for the nearest-point retraction onto a closed subgroup of `U(n)`

Explicit computations of the nearest-point retraction `π_G = ClosedSubgroup.matrixNearestPoint`
for `G ⊆ {±1}` and `G = U(1)`.

* `G = {±1}`: if every element of `G` is `1` or `-1`, then `π_G M = 1` whenever `re tr M > 0`, and
  `π_G M = -1` whenever `re tr M < 0` and `-1 ∈ G`. For `G = TauCeti.Lie.pmOneSubgroup` and
  `1 × 1` matrices this is `π_G z = 1` for `Re z > 0` and `π_G z = -1` for `Re z < 0`.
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
  rw [norm_add_sq_real, norm_sub_sq_real, Matrix.frobenius_real_inner_one_right]
  ring

/-- **`π_G` for `G ⊆ {±1}`.** If every element of `G` is `1` or `-1`, then `π_G M = 1` whenever
`re tr M > 0`. -/
theorem matrixNearestPoint_eq_one_of_re_trace_pos (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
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
theorem matrixNearestPoint_eq_neg_one_of_re_trace_neg
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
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

/-- **`π_{±1} z = 1` for `Re z > 0`.** -/
example {z : ℂ} (hz : 0 < z.re) : TauCeti.Lie.pmOneSubgroup.matrixNearestPoint !![z] = 1 :=
  matrixNearestPoint_eq_one_of_re_trace_pos _ (fun _ hg ↦ TauCeti.Lie.mem_pmOneSubgroup_iff.1 hg)
    (by simpa using hz)

/-- **`π_{±1} z = -1` for `Re z < 0`.** -/
example {z : ℂ} (hz : z.re < 0) : TauCeti.Lie.pmOneSubgroup.matrixNearestPoint !![z] = -1 :=
  matrixNearestPoint_eq_neg_one_of_re_trace_neg _
    (fun _ hg ↦ TauCeti.Lie.mem_pmOneSubgroup_iff.1 hg) (u := -1)
    (TauCeti.Lie.mem_pmOneSubgroup_iff.2 (Or.inr rfl)) rfl (by simpa using hz)

end PlusMinusOne

section UnitaryOne

/-- **`π_G` for `G = U(1)`.** For `z ≠ 0`, `π_{U(1)} z = z / |z|`: in polar form
`π (r e^{iθ}) = e^{iθ}` for `r > 0`. -/
theorem matrixNearestPoint_eq_div_norm_of_forall_mem
    (G : ClosedSubgroup (Matrix.unitaryGroup (Fin 1) ℂ)) (hG : ∀ g, g ∈ G) {z : ℂ} (hz : z ≠ 0) :
    G.matrixNearestPoint !![z] = !![z / ‖z‖] := by
  -- `z / |z|` is the normalization of `z`, the nearest point of the unit circle to `z`.
  have hn : z / ‖z‖ = NormedSpace.normalize z := by
    rw [NormedSpace.normalize, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rw [hn]
  have hu : ‖NormedSpace.normalize z‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.2 hz
  -- The nearest point is a `1 × 1` unitary `!![w]` with `|w| = 1`.
  obtain ⟨g, -, hgM⟩ := G.matrixNearestPoint_mem !![z]
  set w := (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0
  have hg : (g : Matrix (Fin 1) (Fin 1) ℂ) = !![w] := by
    ext i j
    fin_cases i; fin_cases j
    simp [w]
  have hw : ‖w‖ = 1 := Matrix.mem_unitaryGroup_iff_of_unique.1 g.property
  have hmin := G.isMinOn_matrixNearestPoint !![z]
    ⟨⟨!![NormedSpace.normalize z], Matrix.mem_unitaryGroup_iff_of_unique.2 hu⟩, hG _, rfl⟩
  rw [← hgM, hg] at hmin
  have hle : ‖z - w‖ ≤ ‖z - NormedSpace.normalize z‖ := by
    simpa [dist_eq_norm, Matrix.of_sub_of, Matrix.frobenius_norm_unique] using hmin
  rw [← hgM, hg, NormedSpace.eq_normalize_of_norm_sub_le hw hle]

/-- **`π_{U(1)} (1 + i) = (1 + i) / √2`.** -/
example (G : ClosedSubgroup (Matrix.unitaryGroup (Fin 1) ℂ)) (hG : ∀ g, g ∈ G) :
    G.matrixNearestPoint !![1 + Complex.I] = !![(1 + Complex.I) / √2] := by
  have h : ‖1 + Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  rw [matrixNearestPoint_eq_div_norm_of_forall_mem G hG (by simp [Complex.ext_iff]), h]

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
