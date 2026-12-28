/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Hardy

/-!
# Gagliardo's trace estimate on the half-space

Let `1 < p < ∞` and let `E` be a Euclidean space of dimension `n`. The boundary values
`f = u(a, ·)` of a function `u` on the half-space `{x₁ > a}` of `ℝ × E` with derivative in `Lᵖ` have
finite Gagliardo–Slobodeckij energy of order `1 - 1 / p`, and

`∫∫ |f x - f y|ᵖ / |x - y| ^ (n + p - 1) dx dy ≤ C ∫_{x₁ > a} |Du|ᵖ`.

This file proves the estimate for `C¹` functions, then for the traces of functions in `W^{1,p}` of
the half-space, and then, by flattening, for the traces of functions in `W^{1,p}` of the region
above a Lipschitz graph, with a constant that depends on the graph only through its Lipschitz
constant.

## Proof

For an increment `h` put `r = ‖h‖`. Going from `(a, y)` up to `(a + r, y)`, across to
`(a + r, y + h)` and down to `(a, y + h)` gives

`|f(y + h) - f(y)| ≤ A_r(y + h) + A_r(y) + |u(a + r, y + h) - u(a + r, y)|`,
`A_r(y) = ∫₀ʳ |Du(a + t, y)| dt`.

Take the `p`-th power, integrate in `y`, divide by `r ^ (n + p - 1)` and integrate in `h`. In polar
coordinates the kernel becomes `r ^ -p`, so the first two terms contribute
`∫ ∫₀^∞ (A_r(y) / r)ᵖ dr dy`, which Hardy's inequality (`TauCeti.hardy_le`) bounds on each normal
line, and the third contributes at most `∫₀^∞ ∫ |Du(a + r, y)|ᵖ dy dr`. The estimate passes to
`W^{1,p}` by density of restrictions of test functions, since the energy is lower semicontinuous on
`Lᵖ` (`TauCeti.lowerSemicontinuous_slobodeckijEnergy`).

## Main statements

* `TauCeti.exists_slobodeckijEnergy_hyperplane_le`: the estimate for `C¹` functions.
* `TauCeti.W1p.exists_slobodeckijEnergy_halfSpaceTrace_le`: the estimate for the trace on the
  boundary of a half-space.
* `TauCeti.W1p.exists_slobodeckijEnergy_normalEpigraphTrace_le`: the estimate for the trace on a
  Lipschitz graph, read in the tangential coordinate.

## References

* E. Gagliardo, *Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in n variabili*, Rend. Sem. Mat. Univ. Padova 27 (1957), Teorema 1.I.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS, 2017, Chapter 18.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Classical

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : WithLp 2 (ℝ × E) → G}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A `C¹` function moves along the normal segment from `(a, y)` to `(a + r, y)` by at most the
integral of its derivative there. -/
private theorem eNorm_normal_sub_le [NormedSpace ℝ E] (hu : ContDiff ℝ 1 u) (a : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (y : E) :
    ‖u (WithLp.toLp 2 (a + r, y)) - u (WithLp.toLp 2 (a, y))‖ₑ ≤
      ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (WithLp.toLp 2 (a + t, y))‖ₑ := by
  have h := enorm_sub_le_lintegral_fderiv_smul (u := fun z ↦ u (WithLp.toLp 2 (a, y) + z))
    (hu.comp (contDiff_const.add contDiff_id)) (ω := WithLp.toLp 2 (1, (0 : E))) (by simp) hr
  simpa [fderiv_comp_add_left, ← WithLp.toLp_smul, ← WithLp.toLp_add] using h

/-- The tangential increment of a `C¹` function on a hyperplane `{t} × E` is at most `‖h‖` times
its derivative there, in `Lᵖ`. -/
private theorem lintegral_tangential_sub_rpow_le (hu : ContDiff ℝ 1 u) (t : ℝ) {q : ℝ}
    (hq : 1 ≤ q) (h : E) :
    ∫⁻ y, ‖u (WithLp.toLp 2 (t, y + h)) - u (WithLp.toLp 2 (t, y))‖ₑ ^ q ≤
      ‖h‖ₑ ^ q * ∫⁻ y : E, ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ₑ ^ q := by
  have hg : ContDiff ℝ 1 (fun y : E ↦ u (WithLp.toLp 2 (t, y))) :=
    hu.comp (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  refine (hg.lintegral_enorm_comp_add_sub_rpow_le (mu := volume) hq h).trans ?_
  gcongr with y
  rw [eNorm_le_iff_norm_le]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  rw [fderiv_comp_toLp_snd (hu.differentiable one_ne_zero _)]
  simpa using (fderiv ℝ u (WithLp.toLp 2 (t, y))).le_opNorm (WithLp.toLp 2 (0, w))

/-- The integrals of the derivative along the normal segments depend measurably on the height and
the foot of the segment. -/
private theorem measurable_lintegral_Ioc_fderiv (hu : ContDiff ℝ 1 u) (a : ℝ) :
    Measurable fun z : ℝ × E ↦
      ∫⁻ t in Ioc 0 z.1, ‖fderiv ℝ u (WithLp.toLp 2 (a + t, z.2))‖ₑ := by
  have _ := hu.continuous_fderiv one_ne_zero
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × E) × ℝ ↦
    (Ioc 0 w.1.1).indicator (fun t ↦ ‖fderiv ℝ u (WithLp.toLp 2 (a + t, w.1.2))‖ₑ) w.2) ?_
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (by fun_prop))) (by fun_prop) measurable_const

/-- The bound of the three-segment estimate for increments of length `r`. -/
private def segmentBound (u : WithLp 2 (ℝ × E) → G) (a q r : ℝ) : ℝ≥0∞ :=
  2 ^ (q - 1) * (2 ^ (q - 1) * (2 * ∫⁻ y : E,
    (∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (WithLp.toLp 2 (a + t, y))‖ₑ) ^ q) +
    ENNReal.ofReal r ^ q * ∫⁻ y : E, ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ ^ q)

private theorem measurable_segmentBound (hu : ContDiff ℝ 1 u) (a q : ℝ) :
    Measurable (segmentBound u a q) := by
  have _ := hu.continuous_fderiv one_ne_zero
  have hI := ((measurable_lintegral_Ioc_fderiv hu a).pow_const q).lintegral_prod_right'
    (ν := (volume : Measure E))
  have _ : Measurable fun r : ℝ ↦ ∫⁻ y : E, ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ ^ q :=
    Measurable.lintegral_prod_right'
      (f := fun z : ℝ × E ↦ ‖fderiv ℝ u (WithLp.toLp 2 (a + z.1, z.2))‖ₑ ^ q) (by fun_prop)
  unfold segmentBound
  fun_prop

/-- **Three-segment estimate.** The increment `f(y + h) - f(y)` of the boundary values
`f = u(a, ·)` is estimated by going up to height `r = ‖h‖`, across, and down again. -/
private theorem lintegral_boundary_sub_rpow_le (hu : ContDiff ℝ 1 u) (a : ℝ) {q : ℝ}
    (hq : 1 ≤ q) (h : E) :
    ∫⁻ y, ‖u (WithLp.toLp 2 (a, y + h)) - u (WithLp.toLp 2 (a, y))‖ₑ ^ q ≤
      segmentBound u a q ‖h‖ := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  set A : E → ℝ≥0∞ := fun y ↦ ∫⁻ t in Ioc 0 ‖h‖, ‖fderiv ℝ u (WithLp.toLp 2 (a + t, y))‖ₑ
  set B : E → ℝ≥0∞ := fun y ↦
    ‖u (WithLp.toLp 2 (a + ‖h‖, y + h)) - u (WithLp.toLp 2 (a + ‖h‖, y))‖ₑ
  have _ := hu.continuous_fderiv one_ne_zero
  have hA : Measurable A :=
    (measurable_lintegral_Ioc_fderiv hu a).comp (measurable_const.prodMk measurable_id)
  have hK : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq) ENNReal.ofNat_ne_top
  have hpt (y : E) : ‖u (WithLp.toLp 2 (a, y + h)) - u (WithLp.toLp 2 (a, y))‖ₑ ^ q ≤
      2 ^ (q - 1) * (2 ^ (q - 1) * (A (y + h) ^ q + A y ^ q) + B y ^ q) := by
    have h3 : ‖u (WithLp.toLp 2 (a, y + h)) - u (WithLp.toLp 2 (a, y))‖ₑ ≤
        (A (y + h) + A y) + B y := by
      have h1 := eNorm_normal_sub_le hu a (norm_nonneg h) (y + h)
      have h2 := eNorm_normal_sub_le hu a (norm_nonneg h) y
      rw [eNorm_sub_rev] at h1
      calc _ = ‖(u (WithLp.toLp 2 (a, y + h)) - u (WithLp.toLp 2 (a + ‖h‖, y + h))) +
            (u (WithLp.toLp 2 (a + ‖h‖, y)) - u (WithLp.toLp 2 (a, y))) +
            (u (WithLp.toLp 2 (a + ‖h‖, y + h)) - u (WithLp.toLp 2 (a + ‖h‖, y)))‖ₑ := by
              congr 1; abel
        _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add_left
          ((eNorm_add_le _ _).trans (add_le_add h1 h2)) _)
    calc _ ≤ ((A (y + h) + A y) + B y) ^ q := ENNReal.rpow_le_rpow h3 hq0
      _ ≤ 2 ^ (q - 1) * ((A (y + h) + A y) ^ q + B y ^ q) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
      _ ≤ _ := by gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
  refine (lintegral_mono hpt).trans ?_
  have _ : Measurable fun y ↦ A (y + h) := hA.comp (measurable_add_const h)
  rw [lintegral_const_mul' _ _ hK, lintegral_add_left (by fun_prop),
    lintegral_const_mul' _ _ hK, lintegral_add_left (by fun_prop),
    lintegral_add_right_eq_self (fun y ↦ A y ^ q) h, ← two_mul, segmentBound, ofReal_norm]
  gcongr
  exact lintegral_tangential_sub_rpow_le hu _ hq h

/-- The integral over the half-space `(a, ∞) × E` in normal and tangential coordinates. -/
private theorem setLIntegral_halfSpace_eq (a : ℝ) {F : WithLp 2 (ℝ × E) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x in {x | a < x.fst}, F x = ∫⁻ r in Ioi 0, ∫⁻ y, F (WithLp.toLp 2 (a + r, y)) := by
  have hS : MeasurableSet {x : WithLp 2 (ℝ × E) | a < x.fst} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h1 := (WithLp.volume_preserving_toLp ℝ E).setLIntegral_comp_preimage hS hF
  have h2 : WithLp.toLp 2 ⁻¹' {x : WithLp 2 (ℝ × E) | a < x.fst} = Ioi a ×ˢ (univ : Set E) := by
    ext z; simp
  have h3 := (measurePreserving_add_left (volume : Measure ℝ) a).setLIntegral_comp_preimage
    (measurableSet_Ioi (a := a)) (f := fun t ↦ ∫⁻ y, F (WithLp.toLp 2 (t, y)))
    (Measurable.lintegral_prod_right' (f := fun z : ℝ × E ↦ F (WithLp.toLp 2 z)) (by fun_prop))
  have h4 : (fun r : ℝ ↦ a + r) ⁻¹' Ioi a = Ioi 0 := by ext r; simp
  rw [← h1, h2, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (by fun_prop), ← h3, h4]

/-- **The radial integral.** After polar coordinates in the increment `h`, the three-segment
estimate is integrated over `r = ‖h‖ ∈ (0, ∞)` by Hardy's inequality on every normal line. -/
private theorem lintegral_radial_le (hu : ContDiff ℝ 1 u) (a : ℝ) {q : ℝ} (hq : 1 < q) :
    ∫⁻ r in Ioi (0 : ℝ), (2 ^ (q - 1) * (2 * ∫⁻ y : E,
        ((∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (WithLp.toLp 2 (a + t, y))‖ₑ) / ENNReal.ofReal r) ^ q) +
        ∫⁻ y : E, ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ ^ q) ≤
      (2 ^ (q - 1) * (2 * ENNReal.ofReal ((q / (q - 1)) ^ q)) + 1) *
        ∫⁻ x in {x | a < x.fst}, ‖fderiv ℝ u x‖ₑ ^ q := by
  have _ := hu.continuous_fderiv one_ne_zero
  have hK : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq.le) ENNReal.ofNat_ne_top
  have hA := measurable_lintegral_Ioc_fderiv hu a
  have hD : Measurable fun z : ℝ × E ↦ ‖fderiv ℝ u (WithLp.toLp 2 (a + z.1, z.2))‖ₑ ^ q := by
    fun_prop
  rw [setLIntegral_halfSpace_eq a (by fun_prop), lintegral_add_right' _
    hD.lintegral_prod_right'.aemeasurable, lintegral_const_mul' _ _ hK,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, add_mul, one_mul, mul_assoc, mul_assoc]
  gcongr
  -- Exchange the two integrals and apply Hardy's inequality for every `y`.
  have hAr : Measurable fun z : ℝ × E ↦ ((∫⁻ t in Ioc 0 z.1,
      ‖fderiv ℝ u (WithLp.toLp 2 (a + t, z.2))‖ₑ) / ENNReal.ofReal z.1) ^ q :=
    (hA.div (by fun_prop)).pow_const q
  rw [lintegral_lintegral_swap hAr.aemeasurable, lintegral_lintegral_swap
    (f := fun r y ↦ ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ ^ q) hD.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y ↦ hardy_le hq (by fun_prop)

/-- Polar coordinates cancel the kernel: `rⁿ⁻¹ r ^ -(n + (1 - 1 / q) q) = r ^ -q`. -/
private theorem ofReal_pow_mul_inv_rpow_eq {n : ℕ} (hn : 0 < n) {q r : ℝ} (hq : 0 < q)
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ (n - 1)) * (ENNReal.ofReal r ^ ((n : ℝ) + (1 - 1 / q) * q))⁻¹ =
      (ENNReal.ofReal r ^ q)⁻¹ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hexp : (n : ℝ) + (1 - 1 / q) * q = ((n - 1 : ℕ) : ℝ) + q := by
    rw [Nat.cast_pred hn]; field_simp; ring
  rw [hexp, ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow hr.le, ENNReal.mul_inv (.inr (by finiteness)) (.inl (by finiteness)),
    ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (pow_pos hr _)).ne'
      ENNReal.ofReal_ne_top, one_mul]

/-- The integral over all increments `h` of the three-segment bound against the kernel is at most a
constant times the integral of `‖Du‖ᵠ` over the half-space. -/
private theorem lintegral_segmentBound_div_le [Nontrivial E] (hu : ContDiff ℝ 1 u) (a : ℝ) {q : ℝ}
    (hq : 1 < q) :
    ∫⁻ h : E, segmentBound u a q ‖h‖ / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + (1 - 1 / q) * q) ≤
      finrank ℝ E * volume (Metric.ball (0 : E) 1) * (2 ^ (q - 1) *
        ((2 ^ (q - 1) * (2 * ENNReal.ofReal ((q / (q - 1)) ^ q)) + 1) *
          ∫⁻ x in {x | a < x.fst}, ‖fderiv ℝ u x‖ₑ ^ q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hK : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq.le) ENNReal.ofNat_ne_top
  simp_rw [← ofReal_norm (_ : E)]
  rw [lintegral_fun_norm_addHaar (f := fun r ↦ segmentBound u a q r /
    ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) + (1 - 1 / q) * q))
    ((measurable_segmentBound hu a q).div (by fun_prop))]
  gcongr
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (lintegral_radial_le hu a hq))
  rw [← lintegral_const_mul' _ _ hK]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hinv : (ENNReal.ofReal r ^ q)⁻¹ ≠ ∞ := by simp [hr, hq0]
  have hcancel : ENNReal.ofReal r ^ q * (ENNReal.ofReal r ^ q)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp [hr]) (by finiteness)
  simp_rw [ENNReal.div_rpow_of_nonneg _ _ hq0.le, div_eq_mul_inv, lintegral_mul_const' _ _ hinv]
  rw [mul_left_comm, ← div_eq_mul_inv 1 q, ofReal_pow_mul_inv_rpow_eq finrank_pos hq0 hr,
    segmentBound]
  calc _ = 2 ^ (q - 1) * (2 ^ (q - 1) * (2 * ((∫⁻ y : E, (∫⁻ t in Ioc 0 r,
          ‖fderiv ℝ u (WithLp.toLp 2 (a + t, y))‖ₑ) ^ q) * (ENNReal.ofReal r ^ q)⁻¹)) +
        (ENNReal.ofReal r ^ q * (ENNReal.ofReal r ^ q)⁻¹) *
          ∫⁻ y : E, ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ ^ q) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- **Gagliardo's trace estimate for `C¹` functions.** For `p > 1` there is a constant `C` such
that the boundary values on the hyperplane `{a} × E` of every `C¹` function `u` on `ℝ × E` satisfy
`[u(a, ·)]ᵖ_{1 - 1/p, p} ≤ C ∫_{x₁ > a} ‖Du‖ᵖ`. Only the derivative on one side of the hyperplane
enters, and no decay of `u` is needed: the right side may be `∞`. The content is for `p < ∞`. -/
theorem exists_slobodeckijEnergy_hyperplane_le (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℝ G] {p : ℝ≥0∞} (hp1 : 1 < p) :
    ∃ C : ℝ≥0, ∀ (a : ℝ) (u : WithLp 2 (ℝ × E) → G), ContDiff ℝ 1 u →
      slobodeckijEnergy volume (1 - 1 / p.toReal) p (fun y : E ↦ u (WithLp.toLp 2 (a, y))) ≤
        C * ∫⁻ x in {x | a < x.fst}, ‖fderiv ℝ u x‖ₑ ^ p.toReal := by
  rcases eq_or_ne p ∞ with rfl | hp
  · -- The exponent `p.toReal` is zero, and the right side is the volume of the half-space.
    refine ⟨1, fun a u _ ↦ le_of_le_of_eq le_top ?_⟩
    simp [setLIntegral_halfSpace_eq a (F := fun _ : WithLp 2 (ℝ × E) ↦ 1) measurable_const,
      ENNReal.mul_top, NeZero.ne]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, fun a u _ ↦ by simp [slobodeckijEnergy_eq_zero_of_subsingleton hq0]⟩
  set q := p.toReal
  have hS : finrank ℝ E * volume (Metric.ball (0 : E) 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  set C : ℝ≥0∞ := finrank ℝ E * volume (Metric.ball (0 : E) 1) * (2 ^ (q - 1) *
    (2 ^ (q - 1) * (2 * ENNReal.ofReal ((q / (q - 1)) ^ q)) + 1)) with hCdef
  have hC : C ≠ ∞ := by
    have : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq.le) ENNReal.ofNat_ne_top
    finiteness
  refine ⟨C.toNNReal, fun a u hu ↦ ?_⟩
  have hcont := hu.continuous
  rw [ENNReal.coe_toNNReal hC, slobodeckijEnergy_eq_lintegral_eLpNorm_rpow hp0 hp
    (by fun_prop : Continuous fun y : E ↦ u (WithLp.toLp 2 (a, y))).aestronglyMeasurable]
  refine (lintegral_mono fun h ↦ ?_).trans ((lintegral_segmentBound_div_le hu a hq).trans_eq
    (by rw [hCdef]; ring))
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (by fun_prop : Continuous fun y : E ↦
    u (WithLp.toLp 2 (a, y + h)) - u (WithLp.toLp 2 (a, y))).aestronglyMeasurable]
  gcongr
  exact lintegral_boundary_sub_rpow_le hu a hq.le h

end Classical

section Sobolev

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Gagliardo's trace estimate for the restriction of a test function to a half-space, with the
constant of `TauCeti.exists_slobodeckijEnergy_hyperplane_le`. -/
private theorem slobodeckijEnergy_halfSpaceTrace_restrictL_ofTestFunctionₗ_le (hp : p ≠ ∞)
    {C : ℝ≥0∞} (a : ℝ) (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (hC : slobodeckijEnergy volume (1 - 1 / p.toReal) p (fun y : E ↦ φ (WithLp.toLp 2 (a, y))) ≤
      C * ∫⁻ x in {x | a < x.fst}, ‖fderiv ℝ φ x‖ₑ ^ p.toReal) :
    slobodeckijEnergy volume (1 - 1 / p.toReal) p (W1p.halfSpaceTrace hp a
        (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ p φ)))
      ≤ C * ‖W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p φ))‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [W1p.halfSpaceTrace_restrictL, slobodeckijEnergy_congr_ae
    (W1p.hyperplaneTrace_ofTestFunction_apply_ae hp a φ)]
  refine hC.trans_eq ?_
  rw [Lp.eNorm_def, ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (Lp.aestronglyMeasurable _),
    ← coe_normalHalfSpace]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : normalHalfSpace (E := E) a ≤ ⊤) φ] with x hx
  rw [hx, ← ofReal_norm, ← ofReal_norm, norm_gradient_eq_norm_fderiv]

/-- **Gagliardo's trace estimate on the half-space.** For `1 < p < ∞` there is a constant `C`
such that the trace on `{a} × E` of every `u ∈ W^{1,p}((a, ∞) × E)` satisfies
`[Tu]ᵖ_{1 - 1/p, p} ≤ C ‖∇u‖ᵖ`. In particular the trace lies in `W^{1-1/p,p}(E)`. -/
theorem W1p.exists_slobodeckijEnergy_halfSpaceTrace_le (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (a : ℝ) (u : W1p volume (normalHalfSpace (E := E) a) p),
      slobodeckijEnergy volume (1 - 1 / p.toReal) p (W1p.halfSpaceTrace hp a u) ≤
        C * ‖W1p.gradient u‖ₑ ^ p.toReal := by
  obtain ⟨C, hC⟩ := exists_slobodeckijEnergy_hyperplane_le (E := E) ℝ hp1
  refine ⟨C, fun a u ↦ ?_⟩
  have hclosed : IsClosed {v : W1p volume (normalHalfSpace (E := E) a) p |
      slobodeckijEnergy volume (1 - 1 / p.toReal) p (W1p.halfSpaceTrace hp a v) ≤
        C * ‖W1p.gradient v‖ₑ ^ p.toReal} :=
    (lowerSemicontinuous_slobodeckijEnergy (1 - 1 / p.toReal)).isClosed_epigraph.preimage
      ((W1p.halfSpaceTrace hp a).continuous.prodMk
        ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
          (ENNReal.continuous_rpow_const.comp W1p.gradient.continuous.eNorm)))
  exact (W1p.denseRange_restrictL_ofTestFunctionₗ_normalHalfSpace hp a).induction_on u hclosed
    fun φ ↦ slobodeckijEnergy_halfSpaceTrace_restrictL_ofTestFunctionₗ_le hp a φ
      (hC a φ (φ.contDiff.of_le (by simp)))

/-- **Gagliardo's trace estimate above a Lipschitz graph.** For `1 < p < ∞` there is a constant
`C`, the same for all graphs, such that for every `K`-Lipschitz `φ` the trace of every `u` in
`W^{1,p}` of the region above the graph of `φ`, read in the tangential coordinate, satisfies
`[Tu]ᵖ_{1 - 1/p, p} ≤ C ((1 + K) ‖u‖)ᵖ`. -/
theorem W1p.exists_slobodeckijEnergy_normalEpigraphTrace_le (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (φ : C(E, ℝ)) (K : ℝ≥0) (hφ : LipschitzWith K φ)
      (u : W1p volume (normalEpigraph φ) p),
      slobodeckijEnergy volume (1 - 1 / p.toReal) p (W1p.normalEpigraphTrace hp hφ u) ≤
        C * ((1 + K) * ‖u‖ₑ) ^ p.toReal := by
  obtain ⟨C, hC⟩ := W1p.exists_slobodeckijEnergy_halfSpaceTrace_le (E := E) hp1 hp
  refine ⟨C, fun φ K hφ u ↦ ?_⟩
  rw [W1p.normalEpigraphTrace_apply]
  refine (hC 0 _).trans ?_
  gcongr
  have h := (W1p.norm_gradient_le _).trans (W1p.norm_normalEpigraphEquivL_le hφ u)
  rw [← ofReal_norm, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one K.coe_nonneg]
  simp

end Sobolev

end TauCeti
