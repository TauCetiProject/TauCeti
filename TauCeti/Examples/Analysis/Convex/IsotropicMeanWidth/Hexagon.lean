/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import TauCeti.Analysis.Convex.IsotropicMeanWidth
import TauCeti.Analysis.Convex.Zonotope.MeanWidth
import TauCeti.Examples.Analysis.Convex.IsotropicMeanWidth.Cube
import TauCeti.Geometry.Euclidean.IntegralGeometry.CauchyPerimeter

/-!
# The cube bound for hexagons, and for weights of both signs

For an angle `θ` with `sin θ ≠ 0`, the three unit vectors `1` and `cos θ ± i sin θ` of the complex
plane decompose the identity with the weights `1 - (cos θ / sin θ)²`, `1 / (2 sin² θ)` and
`1 / (2 sin² θ)` (`TauCeti.Examples.Hexagon.sum_smul_inner_smul_normal`). The first weight is
negative when `|cos θ| > |sin θ|`. The constraints `|⟪v, z⟫| ≤ 1` for these three vectors `v` cut
out a hexagon symmetric about both axes, with perimeter `4 (2 - |cos θ|) / |sin θ|`
(`TauCeti.Examples.Hexagon.euclideanHausdorffMeasure_frontier_hexagon`). By Cauchy's formula its
mean width is the perimeter divided by `π`, while the cube bound `2 d m_d` of
`Set.meanWidth_le_of_isotropic` is `8 / π`.

* For `θ = π / 3` the weights are all `2 / 3` and the hexagon is regular. Its perimeter is
  `4 √3 < 8`, so the cube bound is strict
  (`TauCeti.Examples.Hexagon.meanWidth_hexagon_pi_div_three_lt`).
* For `θ = π / 6` the weights are `-2, 2, 2` and the perimeter is `16 - 4 √3 > 8`. So the cube bound
  fails (`TauCeti.Examples.Hexagon.lt_meanWidth_hexagon_pi_div_six`): the weights must be
  nonnegative.
-/

public section

open Bornology MeasureTheory Module TauCeti.Probability
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.Examples.Hexagon

/-! ### The normals, the weights and the hexagon -/

/-- The unit vectors `1`, `cos θ + i sin θ` and `cos θ - i sin θ`. -/
noncomputable def normal (θ : ℝ) : Fin 3 → ℂ :=
  ![1, ⟨Real.cos θ, Real.sin θ⟩, ⟨Real.cos θ, -Real.sin θ⟩]

/-- The defining formula for the three normals. -/
theorem normal_def (θ : ℝ) :
    normal θ = ![1, ⟨Real.cos θ, Real.sin θ⟩, ⟨Real.cos θ, -Real.sin θ⟩] := (rfl)

/-- The weights with which the three normals decompose the identity. -/
noncomputable def weight (θ : ℝ) : Fin 3 → ℝ :=
  ![1 - (Real.cos θ / Real.sin θ) ^ 2, (2 * Real.sin θ ^ 2)⁻¹, (2 * Real.sin θ ^ 2)⁻¹]

/-- The defining formula for the three weights. -/
theorem weight_def (θ : ℝ) : weight θ =
    ![1 - (Real.cos θ / Real.sin θ) ^ 2, (2 * Real.sin θ ^ 2)⁻¹, (2 * Real.sin θ ^ 2)⁻¹] := (rfl)

/-- The hexagon cut out by the constraints `|⟪v, z⟫| ≤ 1` for the three normals `v`. If `sin θ = 0`
it is the strip `|re z| ≤ 1`, and if `cos θ = 0` it is the square `[-1, 1]²`. -/
def hexagon (θ : ℝ) : Set ℂ :=
  {z | ∀ i, |⟪normal θ i, z⟫| ≤ 1}

/-- The defining formula for the hexagon. -/
theorem hexagon_def (θ : ℝ) : hexagon θ = {z | ∀ i, |⟪normal θ i, z⟫| ≤ 1} := (rfl)

/-- Membership in the hexagon, in coordinates. -/
theorem mem_hexagon {θ : ℝ} {z : ℂ} : z ∈ hexagon θ ↔
    |z.re| ≤ 1 ∧ |Real.cos θ| * |z.re| + |Real.sin θ| * |z.im| ≤ 1 := by
  have h : z ∈ hexagon θ ↔ |z.re| ≤ 1 ∧ |Real.cos θ * z.re + Real.sin θ * z.im| ≤ 1 ∧
      |Real.cos θ * z.re - Real.sin θ * z.im| ≤ 1 := by
    simp [hexagon, normal, Complex.inner, Fin.forall_fin_succ, sub_eq_add_neg, mul_comm]
  rw [h, ← abs_mul, ← abs_mul]
  grind

/-- The three normals are unit vectors. -/
theorem norm_normal (θ : ℝ) (i : Fin 3) : ‖normal θ i‖ = 1 := by
  fin_cases i <;> simp [normal, Complex.norm_def, Complex.normSq_apply, ← sq]

/-- The three normals decompose the identity. The first weight may be negative. -/
theorem sum_smul_inner_smul_normal {θ : ℝ} (hθ : Real.sin θ ≠ 0) (z : ℂ) :
    ∑ i, weight θ i • ⟪normal θ i, z⟫ • normal θ i = z := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_three, weight, normal, Complex.inner, -Complex.real_smul, Complex.smul_re,
      Complex.smul_im] <;>
    field_simp <;> ring

/-- The hexagon is convex. -/
theorem convex_hexagon (θ : ℝ) : Convex ℝ (hexagon θ) := by
  have h : hexagon θ = ⋂ i, (innerSL ℝ (normal θ i)).toLinearMap ⁻¹' Set.Icc (-1) 1 := by
    ext z
    simp [hexagon, abs_le]
  rw [h]
  exact convex_iInter fun i ↦ (convex_Icc (-1 : ℝ) 1).linear_preimage _

/-- The hexagon is bounded, also if one of the weights is negative. -/
theorem isBounded_hexagon {θ : ℝ} (hθ : Real.sin θ ≠ 0) : IsBounded (hexagon θ) :=
  Set.isBounded_of_isotropic (sum_smul_inner_smul_normal hθ) fun i _ hz ↦ hz i

/-- The hexagon contains the open unit disc. -/
theorem ball_subset_hexagon (θ : ℝ) : Metric.ball 0 1 ⊆ hexagon θ := fun z hz i ↦ by
  calc |⟪normal θ i, z⟫| ≤ ‖normal θ i‖ * ‖z‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 := by rw [norm_normal, one_mul]; exact (mem_ball_zero_iff.1 hz).le

/-! ### The perimeter -/

/-- Three consecutive sides of the hexagon, as vectors. -/
private noncomputable def side (θ : ℝ) : Fin 3 → ℂ :=
  ![⟨0, 2 * (1 - |Real.cos θ|) / |Real.sin θ|⟩, ⟨1, |Real.cos θ| / |Real.sin θ|⟩,
    ⟨1, -(|Real.cos θ| / |Real.sin θ|)⟩]

private theorem abs_cos_lt_one {θ : ℝ} (hθ : Real.sin θ ≠ 0) : |Real.cos θ| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hθ]

/-- The points `(x, y / s)` of the hexagon are those with coordinates in `[0, 1]` along three
consecutive sides. Here `c` and `s` stand for `|cos θ|` and `|sin θ|`. -/
private theorem exists_mem_Icc_iff {c x y : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) :
    (∃ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      x = t 1 + t 2 - 1 ∧ y = (2 * t 0 - 1) * (1 - c) + c * (t 1 - t 2)) ↔
      |x| ≤ 1 ∧ c * |x| + |y| ≤ 1 := by
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    have h0 := And.intro (ht.1 0) (ht.2 0)
    have h1 := And.intro (ht.1 1) (ht.2 1)
    have h2 := And.intro (ht.1 2) (ht.2 2)
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 h2
    have h12 : |x| + |t 1 - t 2| ≤ 1 := by grind
    have hy' : |y| ≤ 1 * (1 - c) + c * |t 1 - t 2| := by
      rw [hy]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos (sub_pos.2 hc)]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨by linarith [abs_nonneg (t 1 - t 2)], by nlinarith⟩
  · rintro ⟨hx, hy⟩
    have hpos : 0 < 1 - c * |x| := by nlinarith [abs_nonneg x]
    -- The coordinate `τ` along the vertical chord of the hexagon.
    obtain ⟨τ, hτ⟩ : ∃ τ, τ * (1 - c * |x|) = y :=
      ⟨y / (1 - c * |x|), div_mul_cancel₀ _ hpos.ne'⟩
    have hτ1 : |τ| ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hpos
      rw [← abs_of_pos hpos, ← abs_mul, hτ, abs_of_pos hpos]
      linarith
    have hτx : |τ * (1 - |x|)| ≤ 1 - |x| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hx)]
      exact mul_le_of_le_one_left (sub_nonneg.2 hx) hτ1
    have h1 : |x + τ * (1 - |x|)| ≤ 1 := (abs_add_le _ _).trans (by linarith)
    have h2 : |x - τ * (1 - |x|)| ≤ 1 := (abs_sub _ _).trans (by linarith)
    rw [abs_le] at hτ1 h1 h2
    refine ⟨![(1 + τ) / 2, (1 + x + τ * (1 - |x|)) / 2, (1 + x - τ * (1 - |x|)) / 2], ?_, ?_, ?_⟩
    · rw [Set.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
      intro i
      fin_cases i <;> simp <;> constructor <;> linarith
    · simp
      ring
    · simp
      linear_combination -hτ

/-- The hexagon is a translate of the parallelepiped spanned by three consecutive sides. -/
private theorem hexagon_eq_vadd_parallelepiped {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    hexagon θ = (⟨-1, -((1 - |Real.cos θ|) / |Real.sin θ|)⟩ : ℂ) +ᵥ parallelepiped ℝ (side θ) := by
  have hcoord (t : Fin 3 → ℝ) (z : ℂ) :
      -(⟨-1, -((1 - |Real.cos θ|) / |Real.sin θ|)⟩ : ℂ) +ᵥ z = ∑ i, t i • side θ i ↔
        z.re = t 1 + t 2 - 1 ∧ |Real.sin θ| * z.im =
          (2 * t 0 - 1) * (1 - |Real.cos θ|) + |Real.cos θ| * (t 1 - t 2) := by
    rw [Complex.ext_iff]
    simp only [vadd_eq_add, Fin.sum_univ_three, side, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Matrix.cons_val]
    field_simp
    exact and_congr ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  ext z
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_parallelepiped_iff, mem_hexagon]
  simp only [hcoord]
  rw [exists_mem_Icc_iff (abs_nonneg _) (abs_cos_lt_one hθ), abs_mul, abs_abs]

private theorem pi_mul_meanWidth_hexagon_mul_abs_sin {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Real.pi * Set.meanWidth (hexagon θ) * |Real.sin θ| = 4 * (2 - |Real.cos θ|) := by
  have hs : 0 < |Real.sin θ| := abs_pos.2 hθ
  have hc := abs_cos_lt_one hθ
  have hslant (a : ℝ) (ha : a ^ 2 = (Real.cos θ / Real.sin θ) ^ 2) :
      ‖(⟨1, a⟩ : ℂ)‖ = 1 / |Real.sin θ| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_mk,
      ← sq, ← sq, ha]
    field_simp
    simp
  have h0 : ‖side θ 0‖ = 2 * (1 - |Real.cos θ|) / |Real.sin θ| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (by linarith) hs.le), Complex.sq_norm]
    simp [side, Complex.normSq_mk, ← sq]
  have h1 : ‖side θ 1‖ = 1 / |Real.sin θ| := hslant _ (by simp [div_pow])
  have h2 : ‖side θ 2‖ = 1 / |Real.sin θ| := hslant _ (by simp [div_pow])
  have hb : IsBounded (parallelepiped ℝ (side θ)) :=
    (isCompact_Icc.image (by fun_prop)).isBounded
  rw [hexagon_eq_vadd_parallelepiped hθ, Set.meanWidth_vadd hb, parallelepiped_eq_sum_segment,
    Set.meanWidth_sum_segment, Complex.finrank_real_complex, sphereAbsMean_two, Fin.sum_univ_three]
  simp only [zero_sub, norm_neg, h0, h1, h2]
  field_simp
  ring

private theorem euclideanHausdorffMeasure_frontier_hexagon_eq_pi_mul {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) : μHE[1] (frontier (hexagon θ)) =
      ENNReal.ofReal (Real.pi * Set.meanWidth (hexagon θ)) :=
  (convex_hexagon θ).euclideanHausdorffMeasure_frontier Complex.finrank_real_complex
    (isBounded_hexagon hθ)
    ⟨0, interior_maximal (ball_subset_hexagon θ) Metric.isOpen_ball (Metric.mem_ball_self one_pos)⟩

/-- **The perimeter of the hexagon** is `4 (2 - |cos θ|) / |sin θ|`. -/
theorem euclideanHausdorffMeasure_frontier_hexagon {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    μHE[1] (frontier (hexagon θ)) =
      ENNReal.ofReal (4 * (2 - |Real.cos θ|) / |Real.sin θ|) := by
  rw [euclideanHausdorffMeasure_frontier_hexagon_eq_pi_mul hθ,
    ← pi_mul_meanWidth_hexagon_mul_abs_sin hθ, mul_div_cancel_right₀ _ (abs_ne_zero.2 hθ)]

/-! ### The regular hexagon -/

/-- For `θ = π / 3` all three weights are `2 / 3`. -/
theorem weight_pi_div_three (i : Fin 3) : weight (Real.pi / 3) i = 2 / 3 := by
  have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp [weight, div_pow, this] <;> norm_num

/-- The regular hexagon circumscribed about the unit disc has mean width `4 √3 / π`. -/
theorem meanWidth_hexagon_pi_div_three :
    Set.meanWidth (hexagon (Real.pi / 3)) = 4 * √3 / Real.pi := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := pi_mul_meanWidth_hexagon_mul_abs_sin (θ := Real.pi / 3) (by simp)
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three, abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at h
  rw [eq_div_iff Real.pi_ne_zero, ← mul_left_inj' (show √3 / 2 ≠ 0 by positivity)]
  linear_combination h - 2 * h3

/-- The regular hexagon circumscribed about the unit disc has perimeter `4 √3`. -/
theorem euclideanHausdorffMeasure_frontier_hexagon_pi_div_three :
    μHE[1] (frontier (hexagon (Real.pi / 3))) = ENNReal.ofReal (4 * √3) := by
  rw [euclideanHausdorffMeasure_frontier_hexagon_eq_pi_mul (by simp),
    meanWidth_hexagon_pi_div_three, mul_div_cancel₀ _ Real.pi_ne_zero]

/-- The cube bound is strict for the regular hexagon. -/
theorem meanWidth_hexagon_pi_div_three_lt : Set.meanWidth (hexagon (Real.pi / 3)) <
    2 * finrank ℝ ℂ * sphereAbsMean (finrank ℝ ℂ) := by
  rw [CubeBound.two_mul_finrank_mul_sphereAbsMean_complex, meanWidth_hexagon_pi_div_three]
  gcongr
  have h : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  linarith

/-! ### A negative weight -/

/-- For `θ = π / 6` the weights are `-2, 2, 2`. -/
theorem weight_pi_div_six : weight (Real.pi / 6) = ![-2, 2, 2] := by
  have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;> simp [weight, this] <;> norm_num

/-- The hexagon for `θ = π / 6` has mean width `(16 - 4 √3) / π`. -/
theorem meanWidth_hexagon_pi_div_six :
    Set.meanWidth (hexagon (Real.pi / 6)) = (16 - 4 * √3) / Real.pi := by
  have h := pi_mul_meanWidth_hexagon_mul_abs_sin (θ := Real.pi / 6) (by simp)
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six, abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at h
  rw [eq_div_iff Real.pi_ne_zero]
  linear_combination 2 * h

/-- The hexagon for `θ = π / 6` has perimeter `16 - 4 √3`. -/
theorem euclideanHausdorffMeasure_frontier_hexagon_pi_div_six :
    μHE[1] (frontier (hexagon (Real.pi / 6))) = ENNReal.ofReal (16 - 4 * √3) := by
  rw [euclideanHausdorffMeasure_frontier_hexagon_eq_pi_mul (by simp),
    meanWidth_hexagon_pi_div_six, mul_div_cancel₀ _ Real.pi_ne_zero]

/-- **The cube bound fails for weights of both signs.** The unit vectors `normal (π / 6)` decompose
the identity with the weights `-2, 2, 2`, but the mean width of the hexagon that they cut out is
larger than the cube bound. -/
theorem lt_meanWidth_hexagon_pi_div_six :
    2 * finrank ℝ ℂ * sphereAbsMean (finrank ℝ ℂ) < Set.meanWidth (hexagon (Real.pi / 6)) := by
  rw [CubeBound.two_mul_finrank_mul_sphereAbsMean_complex, meanWidth_hexagon_pi_div_six]
  gcongr
  have h : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  linarith

end TauCeti.Examples.Hexagon
