/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Kernel
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# The fundamental solution of the Laplace equation on an inner product space

On a real inner product space `F` of dimension `m = 2` (the plane) or `m = 3` (space), this file
defines the fundamental solution of the negative Laplacian with the normalisation of boundary
integral equations,

`Φ(z) = -(2π)⁻¹ log ‖z‖` for `m = 2` and `Φ(z) = (4π ‖z‖)⁻¹` for `m = 3`,

with the junk value `0` at the origin, and proves that it is harmonic off the origin and that its
gradient is minus Tau Ceti's divergence kernel `TauCeti.divergenceKernel`, the field
`z / (ω ‖z‖^m)` with `ω` the area of the unit sphere.

The kernel `Φ` agrees with Tau Ceti's `TauCeti.planarNewtonianKernel` and
`TauCeti.newtonianKernel 3` after a linear isometry onto `ℂ` or `ℝ³`
(`TauCeti.laplaceFundamentalSolution_eq_planarNewtonianKernel`,
`TauCeti.laplaceFundamentalSolution_eq_newtonianKernel_three`).
Stating it on an arbitrary space of the right dimension lets it be used directly on the ambient
spaces of Lipschitz domains, `WithLp 2 (ℝ × E)`.

## Main declarations

* `TauCeti.laplaceFundamentalSolution`: the fundamental solution `Φ`.
* `TauCeti.harmonicOnNhd_laplaceFundamentalSolution`: `Φ` is harmonic off the origin.
* `TauCeti.exists_abs_laplaceFundamentalSolution_le`: near the pole `|Φ z| ≤ A ‖z‖^(-s)` for
  every `s > m - 2`.
* `TauCeti.exists_abs_laplaceFundamentalSolution_sub_le`: the increments of `Φ` off the pole are at
  most `A ‖z - w‖^β min(‖z‖, ‖w‖)^(-(m - 2 + β))` for `0 < β ≤ 1`.
* `TauCeti.hasFDerivAt_laplaceFundamentalSolution`: the derivative of `Φ` is
  `-⟪TauCeti.divergenceKernel volume z, ·⟫`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Theorem 6.2.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Module Real
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (F) in
/-- **The fundamental solution of the Laplace equation** in the plane and in space:
`Φ(z) = -(2π)⁻¹ log ‖z‖` if `F` has dimension two and `Φ(z) = (4π ‖z‖)⁻¹` otherwise, so that
`-Δ Φ = δ₀` in dimensions two and three. In other dimensions the second formula is not a
fundamental solution, and results about `Φ` assume dimension two or three. The value at the
origin is the junk value `0`. -/
def laplaceFundamentalSolution (z : F) : ℝ :=
  if finrank ℝ F = 2 then -(2 * π)⁻¹ * Real.log ‖z‖ else (4 * π * ‖z‖)⁻¹

theorem laplaceFundamentalSolution_def (z : F) :
    laplaceFundamentalSolution F z =
      if finrank ℝ F = 2 then -(2 * π)⁻¹ * Real.log ‖z‖ else (4 * π * ‖z‖)⁻¹ := by
  rw [laplaceFundamentalSolution]

/-- In the plane the fundamental solution is `-(2π)⁻¹ log ‖z‖`. -/
theorem laplaceFundamentalSolution_of_finrank_eq_two (hF : finrank ℝ F = 2) (z : F) :
    laplaceFundamentalSolution F z = -(2 * π)⁻¹ * Real.log ‖z‖ := by
  simp [laplaceFundamentalSolution, hF]

/-- Outside the plane (in particular in space) the fundamental solution is `(4π ‖z‖)⁻¹`. -/
theorem laplaceFundamentalSolution_of_finrank_ne_two (hF : finrank ℝ F ≠ 2) (z : F) :
    laplaceFundamentalSolution F z = (4 * π * ‖z‖)⁻¹ := by
  simp [laplaceFundamentalSolution, hF]

/-- The fundamental solution takes the junk value `0` at its pole. -/
@[simp]
theorem laplaceFundamentalSolution_zero : laplaceFundamentalSolution F 0 = 0 := by
  simp [laplaceFundamentalSolution]

/-- The fundamental solution is radial. -/
theorem laplaceFundamentalSolution_eq_of_norm_eq {z w : F} (h : ‖z‖ = ‖w‖) :
    laplaceFundamentalSolution F z = laplaceFundamentalSolution F w := by
  simp only [laplaceFundamentalSolution, h]

@[simp]
theorem laplaceFundamentalSolution_neg (z : F) :
    laplaceFundamentalSolution F (-z) = laplaceFundamentalSolution F z :=
  laplaceFundamentalSolution_eq_of_norm_eq (norm_neg z)

/-- The fundamental solution is symmetric under exchanging a point and its pole. -/
theorem laplaceFundamentalSolution_sub_comm (x y : F) :
    laplaceFundamentalSolution F (x - y) = laplaceFundamentalSolution F (y - x) := by
  rw [← neg_sub, laplaceFundamentalSolution_neg]

/-- The fundamental solution is measurable. -/
@[fun_prop]
theorem measurable_laplaceFundamentalSolution [MeasurableSpace F] [BorelSpace F] :
    Measurable (laplaceFundamentalSolution F) := by
  unfold laplaceFundamentalSolution
  split_ifs <;> fun_prop

/-- **Near the pole the fundamental solution is at most a multiple of `‖z‖ ^ (-s)`** for every
`s > m - 2`, in the plane and in space: `|Φ z| ≤ A ‖z‖^(-s)` for `‖z‖ ≤ 1`. -/
theorem exists_abs_laplaceFundamentalSolution_le (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    {s : ℝ} (hs : (finrank ℝ F : ℝ) - 2 < s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : F, ‖z‖ ≤ 1 → |laplaceFundamentalSolution F z| ≤ A * ‖z‖ ^ (-s) := by
  rcases hF with hF | hF
  · have hs0 : 0 < s := by rw [hF] at hs; push_cast at hs; linarith
    refine ⟨(2 * π)⁻¹ * s⁻¹, by positivity, fun z hz1 ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · rw [laplaceFundamentalSolution_zero, abs_zero]
      positivity
    have hr := norm_pos_iff.2 hz
    have h := Real.neg_rpow_div_le_log hr.le hs0
    rw [laplaceFundamentalSolution_of_finrank_eq_two hF, abs_mul, abs_neg, abs_inv,
      abs_of_pos (by positivity), abs_of_nonpos (Real.log_nonpos hr.le hz1), mul_assoc]
    gcongr
    rw [neg_div, neg_le] at h
    rwa [← div_eq_inv_mul]
  · have hs1 : 1 < s := by rw [hF] at hs; push_cast at hs; linarith
    refine ⟨(4 * π)⁻¹, by positivity, fun z hz1 ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · rw [laplaceFundamentalSolution_zero, abs_zero]
      positivity
    have hr := norm_pos_iff.2 hz
    rw [laplaceFundamentalSolution_of_finrank_ne_two (by omega), abs_of_pos (by positivity),
      mul_inv]
    gcongr
    calc ‖z‖⁻¹ = ‖z‖ ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ ‖z‖ ^ (-s) := Real.rpow_le_rpow_of_exponent_ge hr hz1 (by linarith)

/-- **The increments of the fundamental solution** off its pole, in the plane and in space: for
`0 < β ≤ 1` there is a constant `A` with
`|Φ z - Φ w| ≤ A ‖z - w‖^β min(‖z‖, ‖w‖)^(-(m - 2 + β))` for all `z, w ≠ 0`. -/
theorem exists_abs_laplaceFundamentalSolution_sub_le (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ z w : F, z ≠ 0 → w ≠ 0 →
      |laplaceFundamentalSolution F z - laplaceFundamentalSolution F w| ≤
        A * ‖z - w‖ ^ β * min ‖z‖ ‖w‖ ^ (-((finrank ℝ F : ℝ) - 2 + β)) := by
  rcases hF with hF | hF
  · refine ⟨(2 * π)⁻¹ * β⁻¹, by positivity, fun z w hz hw ↦ ?_⟩
    have h := abs_log_sub_log_le_rpow (norm_pos_iff.2 hz) (norm_pos_iff.2 hw) hβ hβ1
    rw [laplaceFundamentalSolution_of_finrank_eq_two hF,
      laplaceFundamentalSolution_of_finrank_eq_two hF, ← mul_sub, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < (2 * π)⁻¹), hF]
    calc (2 * π)⁻¹ * |Real.log ‖z‖ - Real.log ‖w‖|
        ≤ (2 * π)⁻¹ * (‖z - w‖ ^ β / β * min ‖z‖ ‖w‖ ^ (-β)) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
          gcongr
          exact abs_norm_sub_norm_le z w
      _ = _ := by push_cast; ring_nf
  · refine ⟨(4 * π)⁻¹, by positivity, fun z w hz hw ↦ ?_⟩
    have h := abs_inv_sub_inv_le_rpow (norm_pos_iff.2 hz) (norm_pos_iff.2 hw) hβ.le hβ1
    rw [laplaceFundamentalSolution_of_finrank_ne_two (by omega),
      laplaceFundamentalSolution_of_finrank_ne_two (by omega), mul_inv, mul_inv _ ‖w‖, ← mul_sub,
      abs_mul, abs_of_pos (by positivity : 0 < (4 * π)⁻¹), hF, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
    rw [show ((3 : ℕ) : ℝ) - 2 + β = 1 + β by norm_num]
    gcongr
    exact abs_norm_sub_norm_le z w

/-- **In the plane the fundamental solution is Tau Ceti's planar Newtonian kernel**, after any
linear isometry onto `ℂ`. -/
theorem laplaceFundamentalSolution_eq_planarNewtonianKernel (e : F ≃ₗᵢ[ℝ] ℂ) (z : F) :
    laplaceFundamentalSolution F z = planarNewtonianKernel (e z) := by
  rw [laplaceFundamentalSolution_of_finrank_eq_two
      (e.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex),
    planarNewtonianKernel_def, e.norm_map]

/-- **In space the fundamental solution is Tau Ceti's Newtonian kernel**, after any linear
isometry onto `ℝ³`. -/
theorem laplaceFundamentalSolution_eq_newtonianKernel_three
    (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (z : F) :
    laplaceFundamentalSolution F z = newtonianKernel 3 (e z) := by
  have hF : finrank ℝ F = 3 := e.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  rw [laplaceFundamentalSolution_of_finrank_ne_two (by omega), newtonianKernel_three,
    e.norm_map]

section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- **The fundamental solution is harmonic off the origin** in the plane and in space (Kress,
Theorem 6.2). -/
theorem harmonicAt_laplaceFundamentalSolution (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {z : F}
    (hz : z ≠ 0) : HarmonicAt (laplaceFundamentalSolution F) z := by
  rcases hF with hF | hF
  · have h := (harmonicAt_log_norm_sub_of_finrank_eq_two hF (a := 0) hz).const_smul
      (c := -(2 * π)⁻¹)
    simp only [sub_zero] at h
    convert h using 1
    ext w
    simp [laplaceFundamentalSolution_of_finrank_eq_two hF]
  · have h := (harmonicAt_norm_rpow_two_sub_finrank hz).const_smul (c := (4 * π)⁻¹)
    convert h using 1
    ext w
    norm_num [laplaceFundamentalSolution_of_finrank_ne_two, hF, Real.rpow_neg_one, mul_inv]
    ring

/-- **The fundamental solution is harmonic on the punctured space** in the plane and in space. -/
theorem harmonicOnNhd_laplaceFundamentalSolution (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) :
    HarmonicOnNhd (laplaceFundamentalSolution F) {0}ᶜ :=
  fun _ hz ↦ harmonicAt_laplaceFundamentalSolution hF hz

/-- The fundamental solution with pole at `y` is harmonic off `y`. -/
theorem harmonicOnNhd_laplaceFundamentalSolution_sub (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (y : F) : HarmonicOnNhd (fun x ↦ laplaceFundamentalSolution F (x - y)) {y}ᶜ :=
  fun _ hx ↦ harmonicAt_comp_sub_right_iff.2
    (harmonicAt_laplaceFundamentalSolution hF (sub_ne_zero.2 hx))

variable [MeasurableSpace F] [BorelSpace F]

/-- **The derivative of the fundamental solution** in the plane and in space: off the origin
`DΦ(z) = -⟪G z, ·⟫`, where `G = TauCeti.divergenceKernel volume` is the field
`z / (ω ‖z‖^m)`, `ω` the area `2π` or `4π` of the unit sphere. -/
theorem hasFDerivAt_laplaceFundamentalSolution (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {z : F}
    (hz : z ≠ 0) :
    HasFDerivAt (laplaceFundamentalSolution F) (-innerSL ℝ (divergenceKernel volume z)) z := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have : Nontrivial F := ⟨z, 0, hz⟩
  have hω := finrank_mul_volume_real_ball_eq_roundSphereVolume (E := F)
  have hG : innerSL ℝ (divergenceKernel volume z) =
      ((finrank ℝ F * volume.real (ball (0 : F) 1))⁻¹ * ‖z‖ ^ (-(finrank ℝ F : ℝ))) •
        innerSL ℝ z := by
    ext w
    simp [divergenceKernel_apply, mul_assoc]
  rw [hG, hω]
  rcases hF with hF | hF
  · have h := (hasFDerivAt_log_norm_of_ne hz).const_mul (-(2 * π)⁻¹)
    convert h using 1
    · ext w
      rw [laplaceFundamentalSolution_of_finrank_eq_two hF]
    · rw [smul_smul, ← neg_smul]
      congr 1
      norm_num [hF, Real.rpow_neg hz'.le, mul_inv]
  · have h := (hasFDerivAt_norm_rpow_of_ne (-1) hz).const_mul (4 * π)⁻¹
    convert h using 1
    · ext w
      rw [laplaceFundamentalSolution_of_finrank_ne_two (by omega), Real.rpow_neg_one, mul_inv]
    · rw [smul_smul, ← neg_smul]
      congr 1
      norm_num [hF, Real.rpow_neg hz'.le, mul_inv]

end FiniteDimensional

end TauCeti
