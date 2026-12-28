/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
import TauCeti.Analysis.Complex.Radial.Poisson
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Inverse
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.CircleAverage

/-!
# The Poisson representation of bounded holomorphic functions on the strip

Let `f` be a function on the closed strip `0 ≤ re z ≤ 1` with values in a complex Banach space,
bounded, continuous, and holomorphic on the open strip. Its value at a point `z = u + v i` of the
open strip is recovered from its values on the two boundary lines:

`f z = ∫ P(u, t - v) f (t i) dt + ∫ P(1 - u, t - v) f (1 + t i) dt`,

where `P = TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`
(`TauCeti.Complex.HadamardThreeLines.eq_stripPoisson_integrals`). The two densities are those of
the harmonic measure of the strip seen from `z`, of masses `1 - u` and `u`, so this is the strip
form of the Poisson integral formula. It writes values of strip functions, such as those defining
the complex interpolation method, as averages of their boundary values.

An affine change of variables gives the same formula on a horizontal strip `a < im z < b`
(`TauCeti.Complex.HadamardThreeLines.eq_stripPoisson_integrals_horizontal`).

## The argument

For a point `θ` of the real segment, the coordinate
`TauCeti.Complex.HadamardThreeLines.diskToStrip θ` identifies the open unit disc with the open
strip, sending `0` to `θ`, and pulls `f` back to a bounded holomorphic function on the disc. At
every point of the unit circle other than the two images of the ends of the strip, the pullback
is continuous from inside the disc
(`TauCeti.Complex.HadamardThreeLines.continuousWithinAt_comp_diskToStrip`), so the mean value
property holds for it despite the two exceptional points
(`TauCeti.circleAverage_of_continuousWithinAt_off_countable`). The circle average is a sum of
strip Poisson integrals of the boundary values
(`TauCeti.Complex.HadamardThreeLines.circleAverage_eq_stripPoisson_integrals`). A vertical
translation moves `θ` to an arbitrary point of the open strip.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3, pp. 93–94.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.9, p. 544.
-/

public section

open Bornology Complex Complex.HadamardThreeLines Filter Metric MeasureTheory Set Topology
open scoped ComplexConjugate Real

namespace TauCeti.Complex.HadamardThreeLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}

/-- The Poisson representation at a point `θ` of the real segment. -/
private theorem eq_stripPoisson_integrals_ofReal
    (hf : DiffContOnCl ℂ f (verticalStrip 0 1)) {S : ℝ}
    (hS : ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ S) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    f θ = (∫ t : ℝ, stripPoissonKernel θ t • f (t * I)) +
      ∫ t : ℝ, stripPoissonKernel (1 - θ) t • f (1 + t * I) := by
  have hcl : ContinuousOn f (verticalClosedStrip 0 1) :=
    closure_verticalStrip zero_lt_one ▸ hf.continuousOn
  have hmaps : MapsTo (diskToStrip θ) (ball 0 1) (verticalStrip 0 1) :=
    fun w hw ↦ diskToStrip_mem_verticalStrip hθ hw
  have hd : DifferentiableOn ℂ (f ∘ diskToStrip θ) (ball 0 1) :=
    hf.differentiableOn.comp (differentiableOn_diskToStrip hθ) hmaps
  have hb : ∀ w ∈ ball (0 : ℂ) 1, ‖(f ∘ diskToStrip θ) w‖ ≤ S :=
    fun w hw ↦ hS _ (verticalStrip_subset_verticalClosedStrip 0 1 (hmaps hw))
  have hs : ({1, exp (π * I * θ) / conj (exp (π * I * θ))} : Set ℂ).Countable :=
    (toFinite _).countable
  have hcont : ∀ w ∈ sphere (0 : ℂ) 1 \ {1, exp (π * I * θ) / conj (exp (π * I * θ))},
      ContinuousWithinAt (f ∘ diskToStrip θ) (ball 0 1) w := by
    rintro w ⟨-, hw'⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw'
    exact continuousWithinAt_comp_diskToStrip hθ hcl hw'.1 hw'.2
  have hint : CircleIntegrable (f ∘ diskToStrip θ) 0 1 :=
    circleIntegrable_of_tendsto_circleMap one_pos hd.continuousOn hb
      (ae_tendsto_circleMap_of_continuousWithinAt_off_countable one_pos hs hcont)
  have hmean := circleAverage_of_continuousWithinAt_off_countable zero_le_one hd hb hs hcont
  rw [Function.comp_apply, diskToStrip_zero hθ] at hmean
  rw [← hmean, circleAverage_eq_stripPoisson_integrals hθ hint]
  congr 1 <;> refine integral_congr_ae (.of_forall fun t ↦ ?_) <;> dsimp only <;>
    rw [Function.comp_apply, diskToStrip_stripToDisk hθ (by simp)]

/-- **Poisson representation on the strip.** Let `f` be bounded on the closed strip
`0 ≤ re z ≤ 1`, holomorphic on the open strip and continuous on its closure. At a point `z` of the
open strip, `f z` is the sum of the integrals of the boundary values `f (t i)` and `f (1 + t i)`
against the harmonic measure densities `P(re z, t - im z)` and `P(1 - re z, t - im z)`, where
`P` is `stripPoissonKernel`. -/
theorem eq_stripPoisson_integrals (hf : DiffContOnCl ℂ f (verticalStrip 0 1))
    (hb : IsBounded (f '' verticalClosedStrip 0 1)) {z : ℂ} (hz : z.re ∈ Ioo 0 1) :
    f z = (∫ t : ℝ, stripPoissonKernel z.re (t - z.im) • f (t * I)) +
      ∫ t : ℝ, stripPoissonKernel (1 - z.re) (t - z.im) • f (1 + t * I) := by
  obtain ⟨S, hS⟩ := isBounded_iff_forall_norm_le.1 hb
  -- Translate `z` vertically to the real point `re z`.
  set g : ℂ → E := fun w ↦ f (w + z.im * I) with hg
  have hmaps : MapsTo (fun w : ℂ ↦ w + z.im * I) (verticalStrip 0 1) (verticalStrip 0 1) :=
    fun w hw ↦ by simpa using hw
  have hgd : DiffContOnCl ℂ g (verticalStrip 0 1) :=
    hf.comp (Differentiable.diffContOnCl (by fun_prop)) hmaps
  have hgS : ∀ w ∈ verticalClosedStrip 0 1, ‖g w‖ ≤ S :=
    fun w hw ↦ hS _ (mem_image_of_mem f (by simpa using hw))
  have h := eq_stripPoisson_integrals_ofReal hgd hgS hz
  simp only [hg, re_add_im] at h
  rw [h, ← integral_sub_right_eq_self (fun t ↦ stripPoissonKernel z.re t • f (t * I + z.im * I))
    z.im, ← integral_sub_right_eq_self
      (fun t ↦ stripPoissonKernel (1 - z.re) t • f (1 + t * I + z.im * I)) z.im]
  congr 1 <;> refine integral_congr_ae (.of_forall fun t ↦ ?_) <;> dsimp only <;>
    congr 2 <;> push_cast <;> ring

/-- **Poisson representation on a horizontal strip.** Let `f` be holomorphic and bounded on the open
strip `a < im z < b` and continuous on its closure. At a point `z` of the open strip, `f z` is the
sum of the integrals of the values of `f` on the upper line at `(b - a) t + b i` and on the lower
line at `(b - a) t + a i`, for real `t`, against the densities `P(u, t - re z / (b - a))` with
`u = (b - im z) / (b - a)` and `u = (im z - a) / (b - a)`, where `P` is `stripPoissonKernel`. -/
theorem eq_stripPoisson_integrals_horizontal {a b : ℝ} (hf : DiffContOnCl ℂ f (im ⁻¹' Ioo a b))
    (hb : IsBounded (f '' (im ⁻¹' Ioo a b))) {z : ℂ} (hz : z.im ∈ Ioo a b) :
    f z = (∫ t : ℝ, stripPoissonKernel ((b - z.im) / (b - a)) (t - z.re / (b - a)) •
        f ((b - a) * t + b * I)) +
      ∫ t : ℝ, stripPoissonKernel ((z.im - a) / (b - a)) (t - z.re / (b - a)) •
        f ((b - a) * t + a * I) := by
  have hab : 0 < b - a := sub_pos.2 (hz.1.trans hz.2)
  have hcl : closure (im ⁻¹' Ioo a b) = im ⁻¹' Icc a b := by
    rw [closure_preimage_im, closure_Ioo (hz.1.trans hz.2).ne]
  -- The affine map `w ↦ b i - (b - a) i w` carries the unit vertical strip to the horizontal strip.
  set m : ℂ → ℂ := fun w ↦ b * I - (b - a) * I * w with hm
  have him (w : ℂ) : (m w).im = b - (b - a) * w.re := by simp [hm]
  have hopen : MapsTo m (verticalStrip 0 1) (im ⁻¹' Ioo a b) := fun w hw ↦ by
    rw [mem_verticalStrip_iff] at hw
    rw [mem_preimage, him]
    constructor <;> nlinarith [hw.1, hw.2]
  have hclosed : MapsTo m (verticalClosedStrip 0 1) (im ⁻¹' Icc a b) := fun w hw ↦ by
    rw [mem_verticalClosedStrip_iff] at hw
    rw [mem_preimage, him]
    constructor <;> nlinarith [hw.1, hw.2]
  have hbd : IsBounded ((f ∘ m) '' verticalClosedStrip 0 1) := by
    refine hb.closure.subset ?_
    rw [image_comp]
    refine (image_mono (hclosed.image_subset.trans hcl.ge)).trans ?_
    exact hf.continuousOn.image_closure
  -- `w` is the point of the unit strip that is mapped to `z`.
  set w : ℂ := ⟨(b - z.im) / (b - a), z.re / (b - a)⟩ with hw
  have hwz : m w = z := by
    apply Complex.ext
    · simp only [hm, hw, sub_re, mul_re, mul_im, ofReal_re, ofReal_im, sub_im, I_re, I_im]
      field_simp
      ring
    · rw [him, hw, mul_div_cancel₀ _ hab.ne', sub_sub_cancel]
  have hwre : 1 - w.re = (z.im - a) / (b - a) := by
    rw [hw]
    field_simp
    ring
  have h := eq_stripPoisson_integrals
    (hf.comp (Differentiable.diffContOnCl (by fun_prop)) hopen) hbd (z := w)
    ⟨div_pos (sub_pos.2 hz.2) hab, (div_lt_one hab).2 (by linarith [hz.1])⟩
  have hupper (t : ℝ) : m (t * I) = (b - a) * t + b * I := by
    simp only [hm]
    linear_combination (-(b - a) * t : ℂ) * I_sq
  have hlower (t : ℝ) : m (1 + t * I) = (b - a) * t + a * I := by
    simp only [hm]
    linear_combination (-(b - a) * t : ℂ) * I_sq
  simpa only [Function.comp_apply, hwz, hwre, hupper, hlower] using h

end TauCeti.Complex.HadamardThreeLines
