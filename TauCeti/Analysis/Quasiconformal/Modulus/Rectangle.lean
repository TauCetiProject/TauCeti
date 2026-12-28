/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiconformal.Modulus.Basic
import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The modulus of a rectangle

For `a, b > 0` let `R = (0, a) × (0, b)`, the open rectangle `Ioo 0 a ×ℂ Ioo 0 b` in `ℂ`. The paths
joining the two vertical sides of `R` through `R` form a family of modulus `b / a`, and the paths
joining the two horizontal sides form a family of modulus `a / b`. This is the first model
computation of a modulus: a quadrilateral is conformally equivalent to a rectangle carrying its two
distinguished arcs to a pair of opposite sides, and its modulus is then read off from this
computation.

Both bounds are elementary. The paths joining the vertical sides lie in the closed rectangle and
have length at least `a`, so the length–area bound `TauCeti.pathModulus_joiningPaths_le` gives
`M ≤ ab / a² = b / a`. Conversely, an admissible density `ρ` has `∫ ρ ds ≥ 1` along every
horizontal segment `[iy, a + iy]`, so by the Cauchy–Schwarz inequality `∫₀ᵃ ρ(x + iy)² dx ≥ 1 / a`;
integrating over `y ∈ (0, b)` gives `∫ ρ² dA ≥ b / a`.

## Main statements

* `TauCeti.pathModulus_joiningPaths_rectangle_vertical`: the paths joining the vertical sides of
  `(0, a) × (0, b)` have modulus `b / a`.
* `TauCeti.pathModulus_joiningPaths_rectangle_horizontal`: the paths joining the horizontal sides
  have modulus `a / b`.

Since a joining path stays in the closed rectangle, the families are unchanged when the sides are
replaced by the lines containing them (`TauCeti.joiningPaths_inter_closure`).

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Section D, Example 1.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Chapter I, §3.
-/

open Set MeasureTheory Complex
open scoped ENNReal

public section

namespace TauCeti

variable {a b : ℝ} {ρ : ℂ → ℝ≥0∞}

/-- The closed rectangle `[0, a] × [0, b]` has area `a b`. -/
private lemma volume_closure_rectangle (ha : 0 < a) (hb : 0 < b) :
    volume (closure (Ioo 0 a ×ℂ Ioo 0 b)) = ENNReal.ofReal a * ENNReal.ofReal b := by
  rw [closure_reProdIm, closure_Ioo ha.ne, closure_Ioo hb.ne, volume_reProdIm, Real.volume_Icc,
    Real.volume_Icc, sub_zero, sub_zero]

/-- `area / ℓ² = c / ℓ` for a rectangle of area `ℓ c`. -/
private lemma ofReal_mul_ofReal_div_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    ENNReal.ofReal ℓ * ENNReal.ofReal c / ENNReal.ofReal ℓ ^ 2 = ENNReal.ofReal (c / ℓ) := by
  rw [← ENNReal.ofReal_mul hℓ.le, ← ENNReal.ofReal_pow hℓ.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- Cauchy–Schwarz along a segment: if `∫ ρ ds ≥ 1` along the segment of length `ℓ > 0` from `p`
in the unit direction `v`, then `∫₀^ℓ ρ(p + s v)² ds ≥ 1 / ℓ`. -/
private lemma inv_le_setLIntegral_sq (p : ℂ) {v : ℂ} (hv : ‖v‖ = 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : 1 ≤ lineIntegral (AffineMap.lineMap p (p + ℓ • v) : ℝ → ℂ) ρ) :
    (ENNReal.ofReal ℓ)⁻¹ ≤ ∫⁻ s in Icc 0 ℓ, ρ (p + s • v) ^ 2 := by
  have hcs := lineIntegral_sq_le (AffineMap.lineMap p (p + ℓ • v) : ℝ → ℂ) ρ
  rw [arcLength_lineMap, sub_zero, ENNReal.ofReal_one, one_mul, edist_dist, dist_self_add_right,
    norm_smul, hv, mul_one, Real.norm_of_nonneg hℓ.le,
    lineIntegral_lineMap_add_smul hv p hℓ.le fun x => ρ x ^ 2] at hcs
  rw [ENNReal.inv_le_iff_le_mul (fun _ => (ENNReal.ofReal_pos.2 hℓ).ne')
    (fun h => absurd h ENNReal.ofReal_ne_top)]
  exact (one_le_pow₀ h).trans hcs

/-- **The modulus of a rectangle**, vertical sides: for `a > 0`, the paths joining the two
vertical sides `{0} × [0, b]` and `{a} × [0, b]` of the rectangle `(0, a) × (0, b)` through it
form a family of modulus `b / a`. For `b ≤ 0` the rectangle and the family are empty, and both
sides vanish. -/
theorem pathModulus_joiningPaths_rectangle_vertical (ha : 0 < a) (b : ℝ) :
    pathModulus (joiningPaths (Ioo 0 a ×ℂ Ioo 0 b) ({0} ×ℂ Icc 0 b) ({a} ×ℂ Icc 0 b)) =
      ENNReal.ofReal (b / a) := by
  rcases le_or_gt b 0 with hb | hb
  · rw [Ioo_eq_empty hb.not_gt, reProdIm_eq_empty.2 (Or.inr rfl), joiningPaths_empty,
      measure_empty, ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hb ha.le)]
  refine le_antisymm ?_ (le_pathModulus_iff.2 fun ρ hρ hadm => ?_)
  · -- The joining paths have length at least `a`.
    refine (pathModulus_joiningPaths_le (ENNReal.ofReal_pos.2 ha).ne' fun z hz w hw => ?_).trans_eq
      (by rw [volume_closure_rectangle ha hb, ofReal_mul_ofReal_div_sq ha b])
    rw [edist_dist, dist_eq]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (abs_re_le_norm (z - w)))
    obtain ⟨hz, -⟩ := mem_reProdIm.1 hz
    obtain ⟨hw, -⟩ := mem_reProdIm.1 hw
    rw [sub_re, mem_singleton_iff.1 hz, mem_singleton_iff.1 hw, zero_sub, abs_neg, abs_of_pos ha]
  · -- Each horizontal segment `[iy, a + iy]` joins the vertical sides.
    have hslice : ∀ y ∈ Ioo 0 b, (ENNReal.ofReal a)⁻¹ ≤ ∫⁻ x in Icc 0 a, ρ (x + y * I) ^ 2 := by
      intro y hy
      have hseg : (AffineMap.lineMap (y * I) (y * I + a • (1 : ℂ)) : ℝ → ℂ) ∈
          joiningPaths (Ioo 0 a ×ℂ Ioo 0 b) ({0} ×ℂ Icc 0 b) ({a} ×ℂ Icc 0 b) := by
        refine mem_joiningPaths.2
          ⟨(AffineMap.lineMap_continuous (R := ℝ)).continuousOn, ?_, ?_, fun t ht => ?_⟩
        · simp [mem_reProdIm, Ioo_subset_Icc_self hy]
        · simp [mem_reProdIm, Ioo_subset_Icc_self hy]
        · simp [mem_reProdIm, AffineMap.lineMap_apply, hy, mul_pos ht.1 ha,
            mul_lt_of_lt_one_left ha ht.2]
      simpa [add_comm] using inv_le_setLIntegral_sq (y * I) (by simp) ha (hadm _ hseg)
    calc ENNReal.ofReal (b / a) = volume (Ioo 0 b) * (ENNReal.ofReal a)⁻¹ := by
          rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv]
      _ ≤ ∫⁻ z in Icc 0 a ×ℂ Ioo 0 b, ρ z ^ 2 :=
          le_setLIntegral_reProdIm_of_le_horizontal (hρ.pow_const 2) hslice
      _ ≤ ∫⁻ z, ρ z ^ 2 := setLIntegral_le_lintegral _ _

/-- **The modulus of a rectangle**, horizontal sides: for `b > 0`, the paths joining the two
horizontal sides `[0, a] × {0}` and `[0, a] × {b}` of the rectangle `(0, a) × (0, b)` through it
form a family of modulus `a / b`. For `a ≤ 0` the rectangle and the family are empty, and both
sides vanish. -/
theorem pathModulus_joiningPaths_rectangle_horizontal (a : ℝ) (hb : 0 < b) :
    pathModulus (joiningPaths (Ioo 0 a ×ℂ Ioo 0 b) (Icc 0 a ×ℂ {0}) (Icc 0 a ×ℂ {b})) =
      ENNReal.ofReal (a / b) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Ioo_eq_empty ha.not_gt, reProdIm_eq_empty.2 (Or.inl rfl), joiningPaths_empty,
      measure_empty, ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hb.le)]
  refine le_antisymm ?_ (le_pathModulus_iff.2 fun ρ hρ hadm => ?_)
  · -- The joining paths have length at least `b`.
    refine (pathModulus_joiningPaths_le (ENNReal.ofReal_pos.2 hb).ne' fun z hz w hw => ?_).trans_eq
      (by rw [volume_closure_rectangle ha hb, mul_comm, ofReal_mul_ofReal_div_sq hb a])
    rw [edist_dist, dist_eq]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (abs_im_le_norm (z - w)))
    obtain ⟨-, hz⟩ := mem_reProdIm.1 hz
    obtain ⟨-, hw⟩ := mem_reProdIm.1 hw
    rw [sub_im, mem_singleton_iff.1 hz, mem_singleton_iff.1 hw, zero_sub, abs_neg, abs_of_pos hb]
  · -- Each vertical segment `[x, x + ib]` joins the horizontal sides.
    have hslice : ∀ x ∈ Ioo 0 a, (ENNReal.ofReal b)⁻¹ ≤ ∫⁻ y in Icc 0 b, ρ (x + y * I) ^ 2 := by
      intro x hx
      have hseg : (AffineMap.lineMap (x : ℂ) (x + b • I) : ℝ → ℂ) ∈
          joiningPaths (Ioo 0 a ×ℂ Ioo 0 b) (Icc 0 a ×ℂ {0}) (Icc 0 a ×ℂ {b}) := by
        refine mem_joiningPaths.2
          ⟨(AffineMap.lineMap_continuous (R := ℝ)).continuousOn, ?_, ?_, fun t ht => ?_⟩
        · simp [mem_reProdIm, Ioo_subset_Icc_self hx]
        · simp [mem_reProdIm, Ioo_subset_Icc_self hx]
        · simp [mem_reProdIm, AffineMap.lineMap_apply, hx, mul_pos ht.1 hb,
            mul_lt_of_lt_one_left hb ht.2]
      simpa using inv_le_setLIntegral_sq x (by simp) hb (hadm _ hseg)
    calc ENNReal.ofReal (a / b) = volume (Ioo 0 a) * (ENNReal.ofReal b)⁻¹ := by
          rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_div_of_pos hb, div_eq_mul_inv]
      _ ≤ ∫⁻ z in Ioo 0 a ×ℂ Icc 0 b, ρ z ^ 2 :=
          le_setLIntegral_reProdIm_of_le_vertical (hρ.pow_const 2) hslice
      _ ≤ ∫⁻ z, ρ z ^ 2 := setLIntegral_le_lintegral _ _

end TauCeti
