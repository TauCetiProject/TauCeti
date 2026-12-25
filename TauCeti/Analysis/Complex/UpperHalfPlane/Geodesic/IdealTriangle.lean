/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.ImaginaryAxisProjection
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distances to the sides of an ideal triangle

Translation takes a vertical geodesic to the imaginary axis. Inversion about the endpoint
`1` takes the unit semicircle to a vertical geodesic. These two reductions give the exact
distance formulas and the sharp side bound for the ideal triangle with vertices `-1, 1, ∞`.
-/

public section

open scoped UpperHalfPlane
open Metric Real

namespace UpperHalfPlane

private theorem infDist_preimage {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (hf : Isometry f) (hs : Function.Surjective f) (z : X) (s : Set Y)
    : infDist z (f ⁻¹' s) = infDist (f z) s := by
  rw [← infDist_image (x := z) (t := f ⁻¹' s) hf, Set.image_preimage_eq _ hs]

/-- Hyperbolic distance to the vertical geodesic through the real endpoint `a`. -/
theorem infDist_vertical (z : ℍ) (a : ℝ) :
    infDist z {w : ℍ | w.re = a} = arsinh (|z.re - a| / z.im) := by
  let p := (-a) +ᵥ z
  have he : {w : ℍ | w.re = a} = (fun w : ℍ ↦ (-a) +ᵥ w) ⁻¹' {w : ℍ | w.re = 0} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, vadd_re]
    constructor <;> intro h <;> linarith
  rw [he, infDist_preimage _ (isometry_real_vadd (-a)) (AddAction.surjective (-a))]
  have hd : dist p p.imaginaryAxisProjection = arsinh (|z.re - a| / z.im) := by
    rw [dist_imaginaryAxisProjection, sub_eq_neg_add]
    simp only [p, vadd_re, vadd_im]
  rw [← hd]
  have hm : p.imaginaryAxisProjection ∈ {w : ℍ | w.re = 0} := p.re_imaginaryAxisProjection
  exact le_antisymm (infDist_le_dist_of_mem hm)
    ((le_infDist ⟨_, hm⟩).mpr fun _ hw ↦ p.dist_imaginaryAxisProjection_le hw)

private noncomputable def invertAtOne (z : ℍ) : ℍ := ModularGroup.S • ((-1 : ℝ) +ᵥ z)

private theorem invertAtOne_coords (z : ℍ) :
    (invertAtOne z).re = (1 - z.re) / ((1 - z.re) ^ 2 + z.im ^ 2) ∧
    (invertAtOne z).im = z.im / ((1 - z.re) ^ 2 + z.im ^ 2) := by
  simp only [invertAtOne, modular_S_smul, mk_re, mk_im, Complex.inv_re, Complex.inv_im,
    Complex.neg_re, Complex.neg_im, Complex.normSq_apply, coe_re, coe_im,
    vadd_re, vadd_im]
  constructor <;> ring

/-- Distance to the unit semicircle, obtained by sending its endpoint `1` to infinity. -/
theorem infDist_unitSemicircle (z : ℍ) :
    infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} =
      arsinh (|z.re ^ 2 + z.im ^ 2 - 1| / (2 * z.im)) := by
  have hi : Isometry invertAtOne :=
    (isometry_smul ℍ (ModularGroup.S : Matrix.SpecialLinearGroup (Fin 2) ℝ)).comp
      (isometry_real_vadd (-1))
  have hs : Function.Surjective invertAtOne :=
    (MulAction.surjective ModularGroup.S).comp (AddAction.surjective (-1 : ℝ))
  have he : {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} =
      invertAtOne ⁻¹' {w : ℍ | w.re = 1 / 2} := by
    ext w
    change _ ↔ (invertAtOne w).re = 1 / 2
    rw [(invertAtOne_coords w).1, div_eq_div_iff (by positivity) (by norm_num)]
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [he, infDist_preimage _ hi hs, infDist_vertical]
  obtain ⟨hr, hi'⟩ := invertAtOne_coords z
  rw [hr, hi', ← abs_of_pos (show 0 < z.im / ((1 - z.re) ^ 2 + z.im ^ 2) by positivity),
    ← abs_div, ← abs_of_pos (show 0 < 2 * z.im by positivity), ← abs_div, ← abs_neg]
  congr 2
  field_simp
  ring

/-- Along the right side of the ideal triangle with endpoints `-1, 1, ∞`, the nearer
of the two opposite sides is at most `arsinh 1` away. Equality holds exactly at height
two, where both sides are equally far away. -/
theorem idealTriangle_side_bound {z : ℍ} (hz : z.re = 1) :
    let a := infDist z {w : ℍ | w.re = -1}
    let b := infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1}
    min a b ≤ arsinh 1 ∧ (min a b = arsinh 1 ↔ z.im = 2) ∧
      (z.im = 2 → a = b) := by
  dsimp only
  rw [infDist_vertical, infDist_unitSemicircle, hz,
    show (1 : ℝ) - -1 = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 1 ^ 2 + z.im ^ 2 - 1 = z.im ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
    show z.im ^ 2 / (2 * z.im) = z.im / 2 by field_simp]
  have h₁ : arsinh (2 / z.im) ≤ arsinh 1 ↔ 2 ≤ z.im := by
    rw [arsinh_le_arsinh, div_le_iff₀ z.im_pos, one_mul]
  have h₂ : arsinh (z.im / 2) ≤ arsinh 1 ↔ z.im ≤ 2 := by
    rw [arsinh_le_arsinh, div_le_iff₀ (by norm_num), one_mul]
  refine ⟨min_le_iff.mpr ((le_total 2 z.im).imp h₁.mpr h₂.mpr), ⟨fun h ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨ha, hb⟩ := le_min_iff.mp h.ge
    rw [arsinh_le_arsinh, le_div_iff₀ z.im_pos, one_mul] at ha
    rw [arsinh_le_arsinh, le_div_iff₀ (by norm_num), one_mul] at hb
    exact le_antisymm ha hb
  · intro h
    norm_num [h]
  · intro h
    rw [h]

end UpperHalfPlane
