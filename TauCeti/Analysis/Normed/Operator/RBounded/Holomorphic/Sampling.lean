/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Representation
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.BoundedWeight
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Sampling estimates for holomorphic operator ranges

Let `F` be a function from a complex domain to the bounded operators `X →L[ℂ] Y`. The maximum
principles in `TauCeti.Analysis.Normed.Operator.RBounded.Holomorphic.Basic` control the range of
`F` over a strip or a sector by its range over the whole boundary. On a smaller strip or sector it
is enough to control sequences of boundary values, one sequence at a time:

* `TauCeti.RBounded.familyBound_image_setOf_abs_im_le_le`: for `0 ≤ a < b` and a step `h > 0`, the
  family bound of the range of `F` over the strip `|im z| ≤ a` is at most
  `exp (π h / (2 b)) (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z` with
  `|im z| = b`, of the family bounds of the translation orbits `{F (k h + z) | k ∈ ℤ}`.
* `TauCeti.RBounded.familyBound_image_setOf_abs_arg_le_le`: for `0 ≤ a < b ≤ π` and a ratio `r > 1`,
  the family bound of the range of `F` over the sector `{z ≠ 0 | |arg z| ≤ a}` is at most
  `r ^ (π / (2 b)) (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z ≠ 0` with
  `|arg z| = b`, of the family bounds of the dilation orbits `{F (r ^ k z) | k ∈ ℤ}`.

For `a < 0` the smaller strip and sector are empty, and the estimates are trivial.

Both hold for every field-symmetric probability law on `ℂ`, such as the law of uniform phases
(R-bounds) or of a standard complex Gaussian (γ-bounds), every output moment `1 ≤ p` and every input
moment `q`. The orbits `z ↦ F z x` must be bounded and holomorphic in the open strip `|im z| < b` or
the open sector `{z ≠ 0 | |arg z| < b}`, and continuous on its closure, without the vertex in the
case of a sector. Completeness is not needed.

The Poisson formula for the strip writes `F z x` as an average of boundary values. Each point `z` of
the smaller strip allows a translation by a multiple of `h` after which the Poisson density lies
below one integrable function, independent of `z`
(`TauCeti.Complex.HadamardThreeLines.exists_int_forall_eq_integral_add_integral_horizontal`). So for
each boundary coordinate `t`, a finite test of the range over the smaller strip becomes a test of
the orbit through the boundary point with coordinate `t`, and Minkowski's inequality for random sums
integrates these tests (`TauCeti.RBounded.lawNorm_integral_smul_apply_le`). The exponential function
carries strips to sectors and translations to dilations.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.5.b, Proposition 8.5.9, pp. 222–224. The constant there has
  `2 + 2 tan (π a / (2 b)) / π` in place of `1 + 2 tan (π a / (2 b)) / π`.
-/

public section

open Bornology Complex MeasureTheory MeasureTheory.Measure Set
open TauCeti.Complex.HadamardThreeLines
open scoped ENNReal Real

namespace TauCeti.RBounded

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ν : Measure ℂ} [IsProbabilityMeasure ν] {p q : ℝ≥0∞}

/-- The constant in the sampling estimates is the integral of the common majorant of the Poisson
densities over the two boundary lines. -/
private theorem two_mul_lintegral_stripPoissonMajorant {τ : ℝ} (hτ : 0 ≤ τ) (A : ℝ) :
    2 * ∫⁻ t, ENNReal.ofReal (stripPoissonMajorant τ A t) =
      ENNReal.ofReal (A * (1 + 2 * τ / π)) := by
  rw [lintegral_stripPoissonMajorant hτ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  congr 1
  ring

/-- The average over one boundary line, described by `ζ`. If the family bounds of the orbits
`{F (k h + ζ t) | k ∈ ℤ}` are at most `R < ∞`, and `x` has finite random norm `lawNorm ν q x`, then
the integrals of the values `F (k i h + ζ t) (x i)`, against weights with values between `0` and
`g t`, form a tuple of random norm at most `(∫ g) R` times that of `x`. The integrals are taken in a
space `Z` containing the codomain isometrically. -/
private theorem lawNorm_integral_smul_orbit_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (J : Y →ₗᵢ[ℂ] Z) (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p) {F : ℂ → X →L[ℂ] Y} {h : ℝ}
    {ζ : ℝ → ℂ} {R : ℝ≥0∞} (hR : R ≠ ∞)
    (hζ : ∀ t, familyBound ν p q (F '' range fun k : ℤ ↦ (k * h + ζ t : ℂ)) ≤ R) {n : ℕ}
    (k : Fin n → ℤ) {w : Fin n → ℝ → ℝ} {g : ℝ → ℝ} (hw : ∀ i t, w i t ∈ Icc 0 (g t))
    {x : Fin n → X} (hx : lawNorm ν q x ≠ ∞) :
    lawNorm ν p (fun i ↦ ∫ t, w i t • J (F (k i * h + ζ t) (x i))) ≤
      (∫⁻ t, ENNReal.ofReal (g t)) * R * lawNorm ν q x := by
  have hS (t : ℝ) : familyBound ν p q
      (J.postcomp '' (F '' range fun k : ℤ ↦ (k * h + ζ t : ℂ))) ≤ R :=
    (J.familyBound_image_postcomp _).trans_le (hζ t)
  have h := lawNorm_integral_smul_apply_le (μ := volume) hν hp
    (A := fun i t ↦ J.postcomp (F (k i * h + ζ t))) (φ := fun i t ↦ (w i t : ℂ))
    (M := fun t ↦ (g t).toNNReal)
    (fun i ↦ ae_of_all _ fun t ↦ mem_image_of_mem _ (mem_image_of_mem F (mem_range_self (k i))))
    (ae_of_all _ fun t ↦ ne_top_of_le_ne_top hR (hS t))
    (fun i ↦ ae_of_all _ fun t ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw i t).1]
      exact (hw i t).2.trans (Real.le_coe_toNNReal _)) hx
  simp only [Complex.coe_smul, LinearIsometry.postcomp_apply, ENNReal.ofNNReal_toNNReal] at h
  refine h.trans (mul_le_mul_left ((lintegral_mono fun t ↦ ?_).trans_eq
    (lintegral_mul_const' _ _ hR)) _)
  exact mul_le_mul_right (hS t) _

/-- **Sampling estimate on a strip.** Let `a < b` and `0 < h`, and let every orbit `z ↦ F z x` be
holomorphic and bounded on the open strip `|im z| < b` and continuous on its closure. Then for every
field-symmetric probability law, output moment `1 ≤ p` and input moment `q`, if `0 ≤ a`, the range
of `F` over the smaller strip `|im z| ≤ a` has family bound at most
`exp (π h / (2 b)) * (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z` of the
two boundary lines `|im z| = b`, of the family bounds of the orbits `{F (k h + z) | k ∈ ℤ}`. Each
orbit is tested separately. For `a < 0` the smaller strip is empty and the estimate is trivial.
Completeness of `Y` is not needed. -/
theorem familyBound_image_setOf_abs_im_le_le (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p) {a b h : ℝ}
    (hab : a < b) (hh : 0 < h) {F : ℂ → X →L[ℂ] Y}
    (hF : ∀ x, DiffContOnCl ℂ (fun z ↦ F z x) {z | |z.im| < b})
    (hB : ∀ x, IsBounded ((fun z ↦ F z x) '' {z | |z.im| < b})) :
    familyBound ν p q (F '' {z | |z.im| ≤ a}) ≤
      ENNReal.ofReal (Real.exp (π * h / (2 * b)) * (1 + 2 * Real.tan (π * a / (2 * b)) / π)) *
        ⨆ (z : ℂ) (_ : |z.im| = b), familyBound ν p q (F '' range fun k : ℤ ↦ (k * h + z : ℂ)) := by
  rcases lt_or_ge a 0 with ha | ha
  · have hempty : {z : ℂ | |z.im| ≤ a} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ (hz.trans_lt ha).not_ge (abs_nonneg _)
    simp [hempty]
  have hb : 0 < b := ha.trans_lt hab
  have hα : a / (2 * b) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hτ : 0 ≤ Real.tan (π * (a / (2 * b))) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity)
      ((mul_le_mul_of_nonneg_left hα.le Real.pi_pos.le).trans_eq (mul_one_div _ _))
  have hwidth : b - -b = 2 * b := by ring
  have hstrip : {z : ℂ | |z.im| < b} = im ⁻¹' Ioo (-b) b := by
    ext
    simp [abs_lt]
  simp only [hstrip] at hF hB
  rw [mul_div_assoc π a]
  set R := ⨆ (z : ℂ) (_ : |z.im| = b), familyBound ν p q (F '' range fun k : ℤ ↦ (k * h + z : ℂ))
  rcases eq_or_ne R ∞ with hR | hR
  · rw [hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  rw [← two_mul_lintegral_stripPoissonMajorant hτ]
  set g := stripPoissonMajorant (Real.tan (π * (a / (2 * b)))) (Real.exp (π * h / (2 * b)))
  refine familyBound_le_of_forall_of_ne_top fun n T hT x hx ↦ ?_
  choose z hz hzT using hT
  obtain rfl : (fun i ↦ F (z i)) = T := funext hzT
  -- Work in the completion of `Y`, where the Poisson formula holds.
  let J : Y →ₗᵢ[ℂ] UniformSpace.Completion Y := UniformSpace.Completion.toComplₗᵢ
  choose k w₁ w₂ hw₁ hw₂ hrep using fun i ↦
    exists_int_forall_eq_integral_add_integral_horizontal (UniformSpace.Completion Y)
      (neg_lt_self hb) hα hh (z := z i) (by
        rw [neg_add_cancel, zero_div, sub_zero, hwidth, div_mul_cancel₀ _ (by positivity)]
        exact hz i)
  simp only [hwidth] at hw₁ hw₂
  have hline {w : Fin n → ℝ → ℝ} (hw : ∀ i t, w i t ∈ Icc 0 (g t)) {y : ℝ} (hy : |y| = b) :
      lawNorm ν p (fun i ↦ ∫ t, w i t • J (F (k i * h + ((b - (-b : ℝ)) * t + y * I)) (x i))) ≤
        (∫⁻ t, ENNReal.ofReal (g t)) * R * lawNorm ν q x :=
    lawNorm_integral_smul_orbit_le J hν hp (ζ := fun t ↦ (b - (-b : ℝ)) * t + y * I) hR
      (fun t ↦ le_iSup₂ (f := fun (z : ℂ) (_ : |z.im| = b) ↦
        familyBound ν p q (F '' range fun k : ℤ ↦ (k * h + z : ℂ))) _ (by simpa using hy)) k hw hx
  have hsum := funext fun i ↦ hrep i (fun z ↦ J (F z (x i)))
    (J.toContinuousLinearMap.differentiable.comp_diffContOnCl (hF (x i)))
    (by simpa only [image_image] using J.lipschitzWith.isBounded_image (hB (x i)))
  calc lawNorm ν p (fun i ↦ F (z i) (x i))
      = lawNorm ν p (fun i ↦ J (F (z i) (x i))) := (J.lawNorm_comp _).symm
    _ ≤ (∫⁻ t, ENNReal.ofReal (g t)) * R * lawNorm ν q x +
        (∫⁻ t, ENNReal.ofReal (g t)) * R * lawNorm ν q x :=
      (congrArg (lawNorm ν p) hsum).trans_le <| (lawNorm_add_le hp _ _).trans <|
        add_le_add (hline hw₁ (abs_of_pos hb)) (hline hw₂ (by rw [abs_neg, abs_of_pos hb]))
    _ = _ := by ring

/-- **Sampling estimate on a sector.** Let `a < b ≤ π` and `1 < r`, and let every orbit
`z ↦ F z x` be holomorphic and bounded on the open sector `{z ≠ 0 | |arg z| < b}` and continuous on
the closed sector `{z ≠ 0 | |arg z| ≤ b}` without the vertex. Then for every field-symmetric
probability law, output moment `1 ≤ p` and input moment `q`, if `0 ≤ a`, the range of `F` over the
smaller sector `{z ≠ 0 | |arg z| ≤ a}` has family bound at most
`r ^ (π / (2 b)) * (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z` of the two
boundary rays without the vertex, of the family bounds of the orbits `{F (r ^ k z) | k ∈ ℤ}`. For
`a < 0` the smaller sector is empty and the estimate is trivial. No limit at zero is required, and
completeness of `Y` is not needed. -/
theorem familyBound_image_setOf_abs_arg_le_le (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p)
    {a b r : ℝ} (hab : a < b) (hb : b ≤ π) (hr : 1 < r) {F : ℂ → X →L[ℂ] Y}
    (hd : ∀ x, DifferentiableOn ℂ (fun z ↦ F z x) {z | z ≠ 0 ∧ |arg z| < b})
    (hc : ∀ x, ContinuousOn (fun z ↦ F z x) {z | z ≠ 0 ∧ |arg z| ≤ b})
    (hB : ∀ x, IsBounded ((fun z ↦ F z x) '' {z | z ≠ 0 ∧ |arg z| < b})) :
    familyBound ν p q (F '' {z | z ≠ 0 ∧ |arg z| ≤ a}) ≤
      ENNReal.ofReal (r ^ (π / (2 * b)) * (1 + 2 * Real.tan (π * a / (2 * b)) / π)) *
        ⨆ (z : ℂ) (_ : z ≠ 0 ∧ |arg z| = b),
          familyBound ν p q (F '' range fun k : ℤ ↦ (r : ℂ) ^ k * z) := by
  have hr₀ : 0 < r := one_pos.trans hr
  -- The exponential carries the strips to the sectors.
  have hopen : exp '' {w | |w.im| < b} = {z | z ≠ 0 ∧ |arg z| < b} :=
    image_exp_setOf_abs_im (t := Iio b) fun _ h ↦ h.le.trans hb
  have hclosed : exp '' {w | |w.im| ≤ b} = {z | z ≠ 0 ∧ |arg z| ≤ b} :=
    image_exp_setOf_abs_im (t := Iic b) (Iic_subset_Iic.2 hb)
  have hsmall : exp '' {w | |w.im| ≤ a} = {z | z ≠ 0 ∧ |arg z| ≤ a} :=
    image_exp_setOf_abs_im (t := Iic a) (Iic_subset_Iic.2 (hab.le.trans hb))
  have hcl : closure {w : ℂ | |w.im| < b} ⊆ {w | |w.im| ≤ b} :=
    closure_lt_subset_le (by fun_prop) continuous_const
  have h := familyBound_image_setOf_abs_im_le_le (q := q) hν hp hab (Real.log_pos hr)
    (F := F ∘ exp)
    (fun x ↦ ⟨(hd x).comp differentiable_exp.differentiableOn (hopen ▸ mapsTo_image _ _),
      ((hc x).comp continuous_exp.continuousOn (hclosed ▸ mapsTo_image _ _)).mono hcl⟩)
    fun x ↦ by
      have himg := image_comp (fun z ↦ F z x) exp {w | |w.im| < b}
      rw [hopen] at himg
      exact himg ▸ hB x
  rw [image_comp, hsmall] at h
  refine h.trans (mul_le_mul' (le_of_eq ?_) (iSup₂_le fun w hw ↦ ?_))
  · have hexp : π * Real.log r / (2 * b) = Real.log r * (π / (2 * b)) := by ring
    rw [Real.rpow_def_of_pos hr₀, hexp]
  · refine le_iSup₂_of_le (exp w)
      ⟨exp_ne_zero w, (abs_arg_exp_of_abs_im_le (hw.trans_le hb)).trans hw⟩ (le_of_eq ?_)
    rw [image_comp, ← range_comp]
    congr 3
    ext k
    rw [Function.comp_apply, exp_add, exp_intCast_mul, ← ofReal_exp, Real.exp_log hr₀]

end TauCeti.RBounded
