/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Logarithmic coordinates on the boundary of a vertical strip

For a pole `z` in the upper half-plane, the inverse boundary coordinate of the map
`v ↦ (exp (π i v) - z) / (exp (π i v) - conj z)` is

`w ↦ log (z.re + z.im * inverseCayleyCoord w) / (π i)`.

The two ends of the strip correspond to `1` and the Cayley image of `-z.re / z.im`.
Away from these two points the coordinate is continuous on the unit circle and takes values
on the two boundary lines. Consequently bounded continuous boundary data pull back to
circle-integrable functions, without requiring limits at the ends. These facts allow circle
boundary estimates to be transported to the strip. For real poles the chart is constant;
the continuity and integrability statements include this case.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, §4.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Lemmas C.2.9–C.2.10.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Real ComplexConjugate Topology

namespace TauCeti

/-- The logarithmic inverse coordinate is continuous on the circle away from its two ends.
Continuity is relative to the circle, so the negative-real branch of the logarithm is included. -/
theorem continuousOn_log_affine_inverseCayleyCoord {z : ℂ} :
    ContinuousOn
      (fun w ↦ log ((z.re + z.im * inverseCayleyCoord w : ℝ) : ℂ) / (π * I))
      (sphere (0 : ℂ) 1 \ {1, z / conj z}) := by
  by_cases hz : z.im = 0
  · simp only [hz, zero_mul, add_zero]
    exact continuousOn_const
  intro w hw
  have hw₁ : w ≠ 1 := fun h ↦ hw.2 (by simp [h])
  have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw.1
  have hx : z.re + z.im * inverseCayleyCoord w ≠ 0 := by
    intro h
    exact hw.2 (by simp [(affine_inverseCayleyCoord_eq_zero_iff hz hnorm hw₁).1 h])
  have hc : ContinuousAt (fun w ↦ ((z.re + z.im * inverseCayleyCoord w : ℝ) : ℂ)) w := by
    simp only [inverseCayleyCoord_def]
    fun_prop (disch := exact sub_ne_zero.mpr hw₁.symm)
  have hl : ContinuousWithinAt
      (fun w ↦ log ((z.re + z.im * inverseCayleyCoord w : ℝ) : ℂ))
      (sphere (0 : ℂ) 1 \ {1, z / conj z}) w := by
    rcases hx.lt_or_gt with hneg | hpos
    · exact (continuousWithinAt_log_of_re_neg_of_im_zero (by simpa using hneg) (by simp)).comp
        hc.continuousWithinAt (fun _ _ ↦ by simp)
    · exact (hc.clog (mem_slitPlane_iff.mpr (.inl (by simpa using hpos)))).continuousWithinAt
  exact hl.div_const _

/-- The logarithmic chart takes real data to the two boundary lines of the vertical
strip. The sign of the real datum determines the boundary line. -/
@[simp]
theorem log_ofReal_div_pi_mul_I_re {x : ℝ} :
    (log (x : ℂ) / (π * I)).re = if 0 ≤ x then 0 else 1 := by
  rw [div_re]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, zero_add, normSq_apply, add_zero, log_im]
  split_ifs with h
  · simp [arg_ofReal_of_nonneg h]
  · rw [arg_ofReal_of_neg (lt_of_not_ge h)]
    field_simp
    ring

/-- On either boundary line the logarithmic chart inverts the strip-to-disc map centred at
any pole of nonzero imaginary part. -/
@[simp]
theorem log_affine_inverseCayleyCoord_sub_div_sub_conj_exp {z v : ℂ} (hz : z.im ≠ 0)
    (hv : v.re = 0 ∨ v.re = 1) :
    log ((z.re : ℂ) + z.im * inverseCayleyCoord
      ((exp (π * I * v) - z) / (exp (π * I * v) - conj z))) / (π * I) = v := by
  rw [← ofReal_mul, ← ofReal_add]
  have him : (exp (π * I * v)).im = 0 := by
    rcases hv with hv | hv <;> simp [exp_im, hv]
  have he : ((exp (π * I * v)).re : ℂ) = exp (π * I * v) := by
    apply Complex.ext <;> simp [him]
  rw [← he, affine_inverseCayleyCoord_sub_div_sub_conj hz, he]
  have hlow : -π < (π * I * v : ℂ).im := by
    rcases hv with hv | hv <;> simp [hv, Real.pi_pos]
  have hupp : (π * I * v : ℂ).im ≤ π := by
    rcases hv with hv | hv <;> simp [hv, Real.pi_pos.le]
  rw [log_exp hlow hupp]
  field_simp

/-- Bounded continuous data on the two boundary lines become integrable on the unit circle
under the logarithmic chart. No limit at either end of the strip is assumed. -/
theorem circleIntegrable_comp_log_affine_inverseCayleyCoord
    {E : Type*} [NormedAddCommGroup E] {z : ℂ} {f : ℂ → E}
    (hf : ContinuousOn f {v : ℂ | v.re = 0 ∨ v.re = 1})
    (C : ℝ) (hC : ∀ v : ℂ, v.re = 0 ∨ v.re = 1 → ‖f v‖ ≤ C) :
    CircleIntegrable
      (fun w ↦ f (log ((z.re + z.im * inverseCayleyCoord w : ℝ) : ℂ) / (π * I))) 0 1 := by
  let s : Set ℂ := {1, z / conj z}
  let t : Set ℝ := (circleMap 0 1 ⁻¹' s)ᶜ
  have hcount : (circleMap 0 1 ⁻¹' s).Countable :=
    (toFinite s).countable.preimage_circleMap 0 one_ne_zero
  have ht : MeasurableSet t := hcount.measurableSet.compl
  have hfull : ∀ᵐ θ : ℝ, θ ∈ t := hcount.ae_notMem volume
  have hmem (θ : ℝ) (hθ : θ ∈ t) : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ s :=
    ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
  have hboundary (θ : ℝ) :
      (log ((z.re + z.im * inverseCayleyCoord (circleMap 0 1 θ) : ℝ) : ℂ) / (π * I)).re = 0 ∨
      (log ((z.re + z.im * inverseCayleyCoord (circleMap 0 1 θ) : ℝ) : ℂ) / (π * I)).re = 1 := by
    rw [log_ofReal_div_pi_mul_I_re]
    split_ifs <;> simp
  have hc := hf.comp
    ((continuousOn_log_affine_inverseCayleyCoord (z := z)).comp
      (continuous_circleMap 0 1).continuousOn hmem) (fun θ _ ↦ hboundary θ)
  have hm := hc.aestronglyMeasurable (μ := volume) ht
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at hm
  rw [circleIntegrable_def, intervalIntegrable_iff]
  exact IntegrableOn.of_bound (by finiteness) hm.restrict C
    (.of_forall fun θ ↦ hC _ (hboundary θ))

end TauCeti
