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
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Translate
import TauCeti.Probability.RandomSums.Norm.Integral
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Sampling estimates for holomorphic operator ranges

Let `F` be a function from a complex domain to the bounded operators `X →L[ℂ] Y`. The maximum
principles in `TauCeti.Analysis.Normed.Operator.RBounded.Holomorphic.Basic` control the range of
`F` over a strip or a sector by its range over the whole boundary. On a smaller strip or sector it
is enough to control sequences of boundary values, one sequence at a time:

* `TauCeti.RBounded.familyBound_image_setOf_abs_im_le_le`: for `a < b` and a step `h > 0`, the
  family bound of the range of `F` over the strip `|im z| ≤ a` is at most
  `exp (π h / (2 b)) (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z` with
  `|im z| = b`, of the family bounds of the translation orbits `{F (k h + z) | k ∈ ℤ}`.
* `TauCeti.RBounded.familyBound_image_setOf_abs_arg_le_le`: for `a < b ≤ π` and a ratio `r > 1`, the
  family bound of the range of `F` over the sector `{z ≠ 0 | |arg z| ≤ a}` is at most
  `r ^ (π / (2 b)) (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z ≠ 0` with
  `|arg z| = b`, of the family bounds of the dilation orbits `{F (r ^ k z) | k ∈ ℤ}`.

Both hold for every field-symmetric probability law on `ℂ`, such as the law of uniform phases
(R-bounds) or of a standard complex Gaussian (γ-bounds), every output moment `1 ≤ p` and every input
moment `q`. The orbits `z ↦ F z x` must be bounded and holomorphic in the open strip `|im z| < b` or
the open sector `{z ≠ 0 | |arg z| < b}`, and continuous on its closure, without the vertex in the
case of a sector. Completeness is not needed.

The Poisson formula for the strip writes `F z x` as an average of boundary values. Each point `z` of
the smaller strip allows a translation by a multiple of `h` after which the Poisson density lies
below one integrable function, independent of `z`
(`TauCeti.Complex.HadamardThreeLines.exists_int_forall_stripPoissonKernel_add_le`). So for each
boundary coordinate `t`, a finite test of the range over the smaller strip becomes a test of the
orbit through the boundary point with coordinate `t`, and Minkowski's inequality for random sums
integrates these tests. The exponential function carries strips to sectors and translations to
dilations.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.5.b, Proposition 8.5.9, pp. 222–224. The constant there has
  `2 + 2 tan (π a / (2 b)) / π` in place of `1 + 2 tan (π a / (2 b)) / π`.
-/

public section

open Bornology Complex MeasureTheory MeasureTheory.Measure Set
open TauCeti.Complex.HadamardThreeLines
open scoped ENNReal NNReal Real

namespace TauCeti.RBounded

/-- The common majorant of translated strip Poisson kernels from
`TauCeti.Complex.HadamardThreeLines.exists_int_forall_stripPoissonKernel_add_le`. -/
private noncomputable def translateMajorant (α δ t : ℝ) : ℝ≥0 :=
  (Real.exp (π * δ) * (Real.exp (π * t) /
    (1 + max (Real.exp (π * t) - Real.tan (π * α)) 0 ^ 2))).toNNReal

private theorem two_mul_lintegral_translateMajorant {α : ℝ} (hα : 0 ≤ Real.tan (π * α)) (δ : ℝ) :
    2 * ∫⁻ t, translateMajorant α δ t =
      ENNReal.ofReal (Real.exp (π * δ) * (1 + 2 * Real.tan (π * α) / π)) := by
  simp only [translateMajorant, ENNReal.ofNNReal_toNNReal,
    ENNReal.ofReal_mul (Real.exp_pos (π * δ)).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_div_one_add_max_sq hα,
    mul_left_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  congr 2
  ring

/-- The Poisson formula on the strip `|im z| < b`, with the boundary values translated by `c`. -/
private theorem eq_integral_add_integral_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {G : ℂ → E} {b : ℝ}
    (hG : DiffContOnCl ℂ G {z | |z.im| < b}) (hB : IsBounded (G '' {z | |z.im| < b})) {z : ℂ}
    (hz : |z.im| < b) (c : ℝ) :
    G z = (∫ t : ℝ, stripPoissonKernel (1 / 2 - z.im / (2 * b)) (t + (c / (2 * b) - z.re / (2 * b)))
        • G (c + (2 * b * t + b * I))) +
      ∫ t : ℝ, stripPoissonKernel (1 - (1 / 2 - z.im / (2 * b)))
        (t + (c / (2 * b) - z.re / (2 * b))) • G (c + (2 * b * t - b * I)) := by
  have hb : 0 < b := (abs_nonneg _).trans_lt hz
  have hS : {z : ℂ | |z.im| < b} = im ⁻¹' Ioo (-b) b := by
    ext w
    simp [abs_lt]
  rw [hS] at hG hB
  have hmaps : MapsTo (fun w : ℂ ↦ c + w) (im ⁻¹' Ioo (-b) b) (im ⁻¹' Ioo (-b) b) := fun w hw ↦ by
    simpa using hw
  have hB' : IsBounded ((fun w ↦ G (c + w)) '' (im ⁻¹' Ioo (-b) b)) := by
    refine hB.subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem G (hmaps hw)
  have h := eq_stripPoisson_integrals_horizontal
    (hG.comp (Differentiable.diffContOnCl (by fun_prop)) hmaps) hB' (z := z - c)
    (by simpa using abs_lt.1 hz)
  have hu : (b - (z - c).im) / (b - -b) = 1 / 2 - z.im / (2 * b) := by
    rw [sub_im, ofReal_im, sub_zero]
    field_simp
    ring
  have hu' : ((z - c).im - -b) / (b - -b) = 1 - (1 / 2 - z.im / (2 * b)) := by
    rw [sub_im, ofReal_im, sub_zero]
    field_simp
    ring
  have ht (t : ℝ) : t - (z - c).re / (b - -b) = t + (c / (2 * b) - z.re / (2 * b)) := by
    rw [sub_re, ofReal_re]
    field_simp
    ring
  have hupper (t : ℝ) : ((b : ℂ) - (-b : ℝ)) * t + b * I = 2 * b * t + b * I := by
    push_cast
    ring
  have hlower (t : ℝ) : ((b : ℂ) - (-b : ℝ)) * t + (-b : ℝ) * I = 2 * b * t - b * I := by
    push_cast
    ring
  simpa only [Function.comp_apply, hu, hu', ht, hupper, hlower, add_sub_cancel] using h

/-- For every point `z` of the strip `|im z| ≤ a` there is a multiple `k h` of the step such that
the value at `z` of every function `G` as in the Poisson formula is an average of its boundary
values translated by `k h`, with weights below `translateMajorant`. The multiple and the weights do
not depend on `G`. -/
private theorem exists_int_eq_integral_add_integral (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {a b h : ℝ} (hab : a < b) (hh : 0 < h) {z : ℂ}
    (hz : |z.im| ≤ a) :
    ∃ (k : ℤ) (w₁ w₂ : ℝ → ℝ),
      (∀ t, |w₁ t| ≤ translateMajorant (a / (2 * b)) (h / (2 * b)) t) ∧
      (∀ t, |w₂ t| ≤ translateMajorant (a / (2 * b)) (h / (2 * b)) t) ∧
      ∀ G : ℂ → E, DiffContOnCl ℂ G {z | |z.im| < b} → IsBounded (G '' {z | |z.im| < b}) →
        G z = (∫ t, w₁ t • G (k * h + (2 * b * t + b * I))) +
          ∫ t, w₂ t • G (k * h + (2 * b * t - b * I)) := by
  have hb : 0 < b := (abs_nonneg _).trans_lt (hz.trans_lt hab)
  have hu : |1 / 2 - z.im / (2 * b) - 1 / 2| ≤ a / (2 * b) := by
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * b)]
    exact div_le_div_of_nonneg_right hz (by positivity)
  have hα : a / (2 * b) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 (hu.trans_lt hα)
  obtain ⟨k, hk⟩ := exists_int_forall_stripPoissonKernel_add_le hu hα
    (δ := h / (2 * b)) (by positivity) (z.re / (2 * b))
  refine ⟨k, fun t ↦ stripPoissonKernel (1 / 2 - z.im / (2 * b))
      (t + (k * (h / (2 * b)) - z.re / (2 * b))),
    fun t ↦ stripPoissonKernel (1 - (1 / 2 - z.im / (2 * b)))
      (t + (k * (h / (2 * b)) - z.re / (2 * b))), fun t ↦ ?_, fun t ↦ ?_, fun G hG hB ↦ ?_⟩
  · rw [abs_of_pos (stripPoissonKernel_pos ⟨by linarith, by linarith⟩ _)]
    exact (hk t).1.trans (Real.le_coe_toNNReal _)
  · rw [abs_of_pos (stripPoissonKernel_pos ⟨by linarith, by linarith⟩ _)]
    exact (hk t).2.trans (Real.le_coe_toNNReal _)
  · simpa only [ofReal_mul, ofReal_intCast, mul_div_assoc] using
      eq_integral_add_integral_translate hG hB (hz.trans_lt hab) (k * h)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ν : Measure ℂ} [IsProbabilityMeasure ν] {p q : ℝ≥0∞}

/-- For each `t` let the operators `A i t` belong to a family `S t` of bound at most `R < ∞`, and
let `x` be a tuple of finite random norm. Then the integrals of the values `A i t (x i)`, against
weights of modulus at most a common function `M`, form a tuple of random norm at most `(∫ M) R`
times that of `x`. The integrals are taken in a space containing the codomain isometrically. -/
private theorem lawNorm_integral_smul_apply_le {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (J : Y →ₗᵢ[ℂ] Z) (hν : SymmetricLaw ℂ id ν)
    (hp : 1 ≤ p) {n : ℕ} {A : Fin n → Ω → X →L[ℂ] Y} {S : Ω → Set (X →L[ℂ] Y)}
    (hA : ∀ i t, A i t ∈ S t) {R : ℝ≥0∞} (hR : R ≠ ∞) (hS : ∀ t, familyBound ν p q (S t) ≤ R)
    {w : Fin n → Ω → ℝ} {M : Ω → ℝ≥0} (hw : ∀ i t, |w i t| ≤ M t) {x : Fin n → X}
    (hx : lawNorm ν q x ≠ ∞) :
    lawNorm ν p (fun i ↦ ∫ t, w i t • J (A i t (x i)) ∂μ) ≤
      (∫⁻ t, M t ∂μ) * (R * lawNorm ν q x) := by
  have h := lawNorm_integral_smul_le_lintegral_mul_lawNorm (μ := μ) hν hp
    (fun i t ↦ J (A i t (x i))) (φ := fun i t ↦ (w i t : ℂ)) (M := M)
    fun i ↦ ae_of_all _ fun t ↦ by simpa using hw i t
  simp only [Complex.coe_smul, J.lawNorm_comp] at h
  refine h.trans ((lintegral_mono fun t ↦ ?_).trans_eq
    (lintegral_mul_const' _ _ (ENNReal.mul_ne_top hR hx)))
  gcongr
  exact (lawNorm_le_familyBound_mul (ne_top_of_le_ne_top hR (hS t)) (hA · t) hx).trans
    (mul_le_mul_left (hS t) _)

/-- **Sampling estimate on a strip.** Let `a < b` and `0 < h`, and let every orbit `z ↦ F z x` be
holomorphic and bounded on the open strip `|im z| < b` and continuous on its closure. Then for every
field-symmetric probability law, output moment `1 ≤ p` and input moment `q`, the range of `F` over
the smaller strip `|im z| ≤ a` has family bound at most
`exp (π h / (2 b)) * (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z` of the
two boundary lines `|im z| = b`, of the family bounds of the orbits `{F (k h + z) | k ∈ ℤ}`. Each
orbit is tested separately. Completeness of `Y` is not needed. -/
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
  have hτ : 0 ≤ Real.tan (π * (a / (2 * b))) := by
    refine Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) ?_
    rw [div_eq_mul_one_div π 2]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [mul_div_assoc π h, mul_div_assoc π a, ← two_mul_lintegral_translateMajorant hτ]
  set M := translateMajorant (a / (2 * b)) (h / (2 * b))
  set R := ⨆ (z : ℂ) (_ : |z.im| = b), familyBound ν p q (F '' range fun k : ℤ ↦ (k * h + z : ℂ))
  rcases eq_or_ne R ∞ with hR | hR
  · have hpos : 2 * ∫⁻ t, (M t : ℝ≥0∞) ≠ 0 := by
      rw [two_mul_lintegral_translateMajorant hτ]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [hR, ENNReal.mul_top hpos]
    exact le_top
  refine familyBound_le_of_forall_of_ne_top fun n T hT x hx ↦ ?_
  choose z hz hzT using hT
  obtain rfl : (fun i ↦ F (z i)) = T := funext hzT
  -- Work in the completion of `Y`, where the Poisson formula holds.
  let J : Y →ₗᵢ[ℂ] UniformSpace.Completion Y := UniformSpace.Completion.toComplₗᵢ
  choose k w₁ w₂ hw₁ hw₂ hrep using fun i ↦
    exists_int_eq_integral_add_integral (UniformSpace.Completion Y) hab hh (hz i)
  -- The average over one boundary line, described by `ζ`.
  have hline {w : Fin n → ℝ → ℝ} (hw : ∀ i t, |w i t| ≤ M t) {ζ : ℝ → ℂ}
      (hζ : ∀ t, |(ζ t).im| = b) :
      lawNorm ν p (fun i ↦ ∫ t, w i t • J (F (k i * h + ζ t) (x i))) ≤
        (∫⁻ t, M t) * (R * lawNorm ν q x) :=
    lawNorm_integral_smul_apply_le J hν hp (A := fun i t ↦ F (k i * h + ζ t))
      (fun i t ↦ mem_image_of_mem F (mem_range_self (k i))) hR
      (fun t ↦ le_iSup₂ (f := fun (z : ℂ) (_ : |z.im| = b) ↦
        familyBound ν p q (F '' range fun k : ℤ ↦ (k * h + z : ℂ))) (ζ t) (hζ t)) hw hx
  have hsum : (fun i ↦ J (F (z i) (x i))) =
      (fun i ↦ ∫ t, w₁ i t • J (F (k i * h + (2 * b * t + b * I)) (x i))) +
        fun i ↦ ∫ t, w₂ i t • J (F (k i * h + (2 * b * t - b * I)) (x i)) := funext fun i ↦
    hrep i (fun z ↦ J (F z (x i)))
      (J.toContinuousLinearMap.differentiable.comp_diffContOnCl (hF (x i)))
      (by simpa only [image_image] using J.lipschitzWith.isBounded_image (hB (x i)))
  calc lawNorm ν p (fun i ↦ F (z i) (x i))
      = lawNorm ν p (fun i ↦ J (F (z i) (x i))) := (J.lawNorm_comp _).symm
    _ ≤ (∫⁻ t, M t) * (R * lawNorm ν q x) + (∫⁻ t, M t) * (R * lawNorm ν q x) := by
      rw [hsum]
      exact (lawNorm_add_le hp _ _).trans (add_le_add (hline hw₁ fun t ↦ by simp [abs_of_pos hb])
        (hline hw₂ fun t ↦ by simp [abs_of_pos hb]))
    _ = 2 * (∫⁻ t, M t) * R * lawNorm ν q x := by ring

/-- **Sampling estimate on a sector.** Let `a < b ≤ π` and `1 < r`, and let every orbit
`z ↦ F z x` be holomorphic and bounded on the open sector `{z ≠ 0 | |arg z| < b}` and continuous on
the closed sector `{z ≠ 0 | |arg z| ≤ b}` without the vertex. Then for every field-symmetric
probability law, output moment `1 ≤ p` and input moment `q`, the range of `F` over the smaller
sector `{z ≠ 0 | |arg z| ≤ a}` has family bound at most
`r ^ (π / (2 b)) * (1 + 2 tan (π a / (2 b)) / π)` times the supremum, over the points `z` of the two
boundary rays without the vertex, of the family bounds of the orbits `{F (r ^ k z) | k ∈ ℤ}`. No
limit at zero is required, and completeness of `Y` is not needed. -/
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
