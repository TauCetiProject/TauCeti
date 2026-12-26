/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.ImaginaryAxisProjection
import TauCeti.Analysis.Complex.NormSq

/-!
# Distances to semicircles and a sharp ideal triangle bound

The distance to a semicircular geodesic depends on the absolute power of the point
with respect to the circle, divided by twice the radius times the height.
For points on the right side of the ideal triangle with vertices `-1, 1, ∞`, the
distance to the nearer of the other two sides is at most `arsinh 1`. Only the point
at height two attains this bound, giving a lower bound for uniform slimness constants.
-/

public section

open scoped UpperHalfPlane
open Metric Real

namespace UpperHalfPlane

-- Inversion at the right endpoint sends the unit semicircle to the line re = 1/2.
private noncomputable def invertAtOne (z : ℍ) : ℍ := ModularGroup.S • ((-1 : ℝ) +ᵥ z)

private theorem coe_invertAtOne (z : ℍ) : (invertAtOne z : ℂ) = (1 - (z : ℂ))⁻¹ := by
  rw [invertAtOne, modular_S_smul, coe_mk, coe_vadd]
  push_cast
  ring_nf

private theorem infDist_unitSemicircle (z : ℍ) :
    infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} =
      arsinh (|z.re ^ 2 + z.im ^ 2 - 1| / (2 * z.im)) := by
  have hi : Isometry invertAtOne :=
    (isometry_smul ℍ (ModularGroup.S : Matrix.SpecialLinearGroup (Fin 2) ℝ)).comp
      (isometry_real_vadd (-1))
  have hs : Function.Surjective invertAtOne :=
    (MulAction.surjective ModularGroup.S).comp (AddAction.surjective (-1 : ℝ))
  have hne (w : ℍ) : (w : ℂ) ≠ 1 := by simpa using w.ne_ofReal 1
  have hnorm (w : ℍ) : ‖(w : ℂ)‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coe_re, coe_im, sq, sq]
  have he : {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} =
      invertAtOne ⁻¹' {w : ℍ | w.re = 1 / 2} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← coe_re (invertAtOne w), coe_invertAtOne, Complex.re_inv_one_sub_eq_one_half_iff (hne w),
      ← hnorm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  have hp : 0 < ‖1 - (z : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne z).symm)
  rw [he, infDist_preimage hi hs, infDist_vertical, ← coe_re (invertAtOne z),
    ← coe_im (invertAtOne z), coe_invertAtOne, Complex.re_inv_one_sub_sub_one_half (hne z),
    Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg, coe_im,
    Complex.normSq_eq_norm_sq, hnorm, abs_div, abs_sub_comm 1,
    abs_of_pos (show 0 < 2 * ‖1 - (z : ℂ)‖ ^ 2 by positivity)]
  congr 1
  field_simp

/-- The hyperbolic distance to the geodesic with endpoints `c - r` and `c + r` is
`arsinh` of the absolute power of the point divided by `2 * r * z.im`. At radius zero the locus is
empty and both expressions are zero. -/
theorem infDist_semicircle (z : ℍ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    infDist z {w : ℍ | (w.re - c) ^ 2 + w.im ^ 2 = r ^ 2} =
      arsinh (|(z.re - c) ^ 2 + z.im ^ 2 - r ^ 2| / (2 * r * z.im)) := by
  obtain rfl | hr := hr.eq_or_lt
  · have he : {w : ℍ | (w.re - c) ^ 2 + w.im ^ 2 = (0 : ℝ) ^ 2} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false, zero_pow two_ne_zero]
      exact ne_of_gt (by positivity)
    rw [he, infDist_empty]
    simp
  let a : {x : ℝ // 0 < x} := ⟨r⁻¹, inv_pos.mpr hr⟩
  let f (w : ℍ) := a • ((-c) +ᵥ w)
  have hi : Isometry f := (isometry_pos_mul a).comp (isometry_real_vadd (-c))
  have hs : Function.Surjective f := by
    intro w
    refine ⟨c +ᵥ (⟨r, hr⟩ : {x : ℝ // 0 < x}) • w, ?_⟩
    unfold f
    rw [neg_vadd_vadd, smul_smul, show a * ⟨r, hr⟩ = 1 from
      Subtype.ext (inv_mul_cancel₀ hr.ne'), one_smul]
  have h (w : ℍ) : (f w).re ^ 2 + (f w).im ^ 2 =
      ((w.re - c) ^ 2 + w.im ^ 2) / r ^ 2 := by
    simp only [f, a, pos_real_re, pos_real_im, vadd_re, vadd_im]
    ring
  have he : {w : ℍ | (w.re - c) ^ 2 + w.im ^ 2 = r ^ 2} =
      f ⁻¹' {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h,
      div_eq_one_iff_eq (by positivity : r ^ 2 ≠ 0)]
  rw [he, infDist_preimage hi hs, infDist_unitSemicircle, h, div_sub_one (by positivity),
    abs_div, abs_of_pos (sq_pos_of_pos hr)]
  simp only [f, a, pos_real_im, vadd_im]
  congr 1
  field_simp

private theorem side_distances (z : ℍ) (hz : z.re = 1) :
    infDist z {w : ℍ | w.re = -1} = arsinh (2 / z.im) ∧
    infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} = arsinh (z.im / 2) := by
  rw [infDist_vertical, infDist_unitSemicircle, hz,
    show (1 : ℝ) - -1 = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 1 ^ 2 + z.im ^ 2 - 1 = z.im ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
    show z.im ^ 2 / (2 * z.im) = z.im / 2 by field_simp]
  exact ⟨rfl, rfl⟩

/-- On the right side of the ideal triangle with vertices `-1, 1, ∞`, at least one
of the other sides lies within distance `arsinh 1`. -/
theorem min_infDist_vertical_infDist_unitSemicircle_le_arsinh_one (z : ℍ) (hz : z.re = 1) :
    min (infDist z {w : ℍ | w.re = -1})
      (infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1}) ≤ arsinh 1 := by
  obtain ⟨ha, hb⟩ := side_distances z hz
  rw [ha, hb, min_le_iff, arsinh_le_arsinh, arsinh_le_arsinh, div_le_iff₀ z.im_pos,
    div_le_iff₀ (by norm_num), one_mul, one_mul]
  exact le_total _ _

/-- On the right side of the ideal triangle with vertices `-1, 1, ∞`, the distance
to the nearer of the other sides attains its maximum exactly at height two. -/
theorem min_infDist_vertical_infDist_unitSemicircle_eq_arsinh_one_iff (z : ℍ) (hz : z.re = 1) :
    min (infDist z {w : ℍ | w.re = -1})
      (infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1}) = arsinh 1 ↔ z.im = 2 := by
  obtain ⟨ha, hb⟩ := side_distances z hz
  rw [ha, hb]
  constructor
  · intro h
    obtain ⟨hu, hl⟩ := le_min_iff.mp h.ge
    rw [arsinh_le_arsinh, le_div_iff₀ z.im_pos, one_mul] at hu
    rw [arsinh_le_arsinh, le_div_iff₀ (by norm_num), one_mul] at hl
    exact le_antisymm hu hl
  · intro h
    norm_num [h]

/-- At height two on the right side of the ideal triangle with vertices `-1, 1, ∞`,
the other two sides are equally far away. -/
theorem infDist_vertical_eq_infDist_unitSemicircle_of_im_eq_two (z : ℍ) (hz : z.re = 1)
    (hy : z.im = 2) :
    infDist z {w : ℍ | w.re = -1} = infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} := by
  obtain ⟨ha, hb⟩ := side_distances z hz
  rw [ha, hb, hy]

end UpperHalfPlane
