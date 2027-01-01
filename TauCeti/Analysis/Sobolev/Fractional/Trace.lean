/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod

/-!
# Gagliardo's trace estimate on the half-space

Let `1 < p < ∞` and let `E` be a Euclidean space of dimension `n`. The boundary values
`f = u(a, ·)` of a function `u` on the half-space `{x₁ > a}` of `ℝ × E` with derivative in `Lᵖ` have
finite Gagliardo–Slobodeckij energy of order `1 - 1 / p`, and

`∫∫ |f x - f y|ᵖ / |x - y| ^ (n + p - 1) dx dy ≤ C ∫_{x₁ > a} |Du|ᵖ`.

This file proves this estimate, in which only the derivative of `u` enters, for `C¹` functions and
then for the traces of functions in `W^{1,p}` of the half-space. By flattening, it then bounds the
trace of a function `u` in `W^{1,p}` of the region above the graph of a `K`-Lipschitz function, read
in the tangential coordinate, by the full Sobolev norm: its energy is at most
`C ((1 + K) ‖u‖_{W^{1,p}})ᵖ`, with a constant `C` that is the same for all graphs.

## Proof

For an increment `h` put `r = ‖h‖`. Going from `(a, y)` up to `(a + r, y)`, across to
`(a + r, y + h)` and down to `(a, y + h)` gives

`|f(y + h) - f(y)| ≤ A_r(y + h) + A_r(y) + |u(a + r, y + h) - u(a + r, y)|`,
`A_r(y) = ∫₀ʳ |Du(a + t, y)| dt`.

Take the `p`-th power, integrate in `y`, divide by `r ^ (n + p - 1)` and integrate in `h`. In polar
coordinates the kernel becomes `r ^ -p`. Up to constants depending only on `n` and `p`, the first
two terms therefore contribute at most `∫ ∫₀^∞ (A_r(y) / r)ᵖ dr dy`, which Hardy's inequality
(`TauCeti.hardy_le`) bounds on each normal line, and the third contributes at most
`∫₀^∞ ∫ |Du(a + r, y)|ᵖ dy dr`. The estimate passes to
`W^{1,p}` by density of restrictions of test functions, since the energy is lower semicontinuous on
`Lᵖ` (`TauCeti.lowerSemicontinuous_slobodeckijEnergy`).

## Main statements

* `TauCeti.exists_slobodeckijEnergy_hyperplane_le`: the bound by `C ∫_{x₁ > a} |Du|ᵖ` for `C¹`
  functions.
* `TauCeti.W1p.exists_slobodeckijEnergy_halfSpaceTrace_le`: the bound by `C ‖∇u‖ᵖ` for the trace on
  the boundary of a half-space.
* `TauCeti.W1p.exists_slobodeckijEnergy_normalEpigraphTrace_le`: the bound by
  `C ((1 + K) ‖u‖_{W^{1,p}})ᵖ` for the trace on the graph of a `K`-Lipschitz function, read in the
  tangential coordinate.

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

/-- The bound of the three-segment estimate for increments of length `r`. -/
private def segmentBound (u : WithLp 2 (ℝ × E) → G) (a q r : ℝ) : ℝ≥0∞ :=
  2 ^ (q - 1) * (2 ^ (q - 1) * (2 * ∫⁻ y : E,
    (∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (WithLp.toLp 2 (a + t, y))‖ₑ) ^ q) +
    ENNReal.ofReal r ^ q * ∫⁻ y : E, ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ ^ q)

private theorem measurable_segmentBound (hu : ContDiff ℝ 1 u) (a q : ℝ) :
    Measurable (segmentBound u a q) := by
  have _ := hu.continuous_fderiv one_ne_zero
  have hI := (((by fun_prop : Measurable fun z : (ℝ × E) × ℝ ↦
    ‖fderiv ℝ u (WithLp.toLp 2 (a + z.2, z.1.2))‖ₑ).setLIntegral_Ioc (μ := volume)
      (measurable_const (a := 0)) measurable_fst).pow_const q).lintegral_prod_right'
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
  have hA : Measurable A := (by fun_prop : Measurable fun z : E × ℝ ↦
    ‖fderiv ℝ u (WithLp.toLp 2 (a + z.2, z.1))‖ₑ).setLIntegral_Ioc measurable_const measurable_const
  have hK : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq) ENNReal.ofNat_ne_top
  have hpt (y : E) : ‖u (WithLp.toLp 2 (a, y + h)) - u (WithLp.toLp 2 (a, y))‖ₑ ^ q ≤
      2 ^ (q - 1) * (2 ^ (q - 1) * (A (y + h) ^ q + A y ^ q) + B y ^ q) := by
    have h3 : ‖u (WithLp.toLp 2 (a, y + h)) - u (WithLp.toLp 2 (a, y))‖ₑ ≤
        (A (y + h) + A y) + B y := by
      have h1 := hu.enorm_toLp_add_sub_le_lintegral_fderiv a (norm_nonneg h) (y + h)
      have h2 := hu.enorm_toLp_add_sub_le_lintegral_fderiv a (norm_nonneg h) y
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
  have hA' : Measurable fun y ↦ A (y + h) := hA.comp (measurable_add_const h)
  have hAA : Measurable fun y ↦ 2 ^ (q - 1) * (A (y + h) ^ q + A y ^ q) := by fun_prop
  calc _ ≤ ∫⁻ y, 2 ^ (q - 1) * (2 ^ (q - 1) * (A (y + h) ^ q + A y ^ q) + B y ^ q) :=
        lintegral_mono hpt
    _ = 2 ^ (q - 1) * (2 ^ (q - 1) * ((∫⁻ y, A (y + h) ^ q) + ∫⁻ y, A y ^ q) + ∫⁻ y, B y ^ q) := by
        simp only [lintegral_const_mul' _ _ hK, lintegral_add_left hAA,
          lintegral_add_left (hA'.pow_const q)]
    _ = 2 ^ (q - 1) * (2 ^ (q - 1) * (2 * ∫⁻ y, A y ^ q) + ∫⁻ y, B y ^ q) := by
        rw [lintegral_add_right_eq_self (fun y ↦ A y ^ q) h, two_mul]
    _ ≤ segmentBound u a q ‖h‖ := by
        rw [segmentBound, ofReal_norm]
        gcongr
        exact hu.lintegral_enorm_toLp_add_sub_rpow_le _ hq h

/-- **Hardy's inequality on every normal line**, integrated over the tangential variable. -/
private theorem lintegral_hardy_le {D : ℝ → E → ℝ≥0∞}
    (hD : Measurable fun z : ℝ × E ↦ D z.1 z.2) {q : ℝ} (hq : 1 < q) :
    ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E, ((∫⁻ t in Ioc 0 r, D t y) / ENNReal.ofReal r) ^ q ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E, D r y ^ q := by
  have hA : Measurable fun z : ℝ × E ↦ ∫⁻ t in Ioc 0 z.1, D t z.2 :=
    Measurable.setLIntegral_Ioc (g := fun w : (ℝ × E) × ℝ ↦ D w.2 w.1.2)
      (hD.comp (by fun_prop : Measurable fun w : (ℝ × E) × ℝ ↦ (w.2, w.1.2)))
      measurable_const measurable_fst
  have hAr : Measurable fun z : ℝ × E ↦ ((∫⁻ t in Ioc 0 z.1, D t z.2) / ENNReal.ofReal z.1) ^ q :=
    (hA.div (by fun_prop)).pow_const q
  calc _ = ∫⁻ y : E, ∫⁻ r in Ioi (0 : ℝ), ((∫⁻ t in Ioc 0 r, D t y) / ENNReal.ofReal r) ^ q :=
        lintegral_lintegral_swap hAr.aemeasurable
    _ ≤ ∫⁻ y : E, ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ r in Ioi (0 : ℝ), D r y ^ q :=
        lintegral_mono fun y ↦ hardy_le hq (hD.comp measurable_prodMk_right).aemeasurable
    _ = ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ y : E, ∫⁻ r in Ioi (0 : ℝ), D r y ^ q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg _ (lintegral_lintegral_swap (hD.pow_const q).aemeasurable).symm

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
  set D : ℝ → E → ℝ≥0∞ := fun r y ↦ ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ
  have hD : Measurable fun z : ℝ × E ↦ D z.1 z.2 := by unfold D; fun_prop
  have hDi : Measurable fun r ↦ ∫⁻ y : E, D r y ^ q := (hD.pow_const q).lintegral_prod_right'
  have hHardy := lintegral_hardy_le hD hq
  calc _ = 2 ^ (q - 1) * (2 * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E,
          ((∫⁻ t in Ioc 0 r, D t y) / ENNReal.ofReal r) ^ q) +
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E, D r y ^ q := by
        refine (lintegral_add_right _ hDi).trans ?_
        rw [lintegral_const_mul' _ _ hK, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 ^ (q - 1) * (2 * (ENNReal.ofReal ((q / (q - 1)) ^ q) *
          ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E, D r y ^ q)) +
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E, D r y ^ q := by gcongr
    _ = (2 ^ (q - 1) * (2 * ENNReal.ofReal ((q / (q - 1)) ^ q)) + 1) *
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E, D r y ^ q := by ring
    _ = _ := by
        rw [AEMeasurable.setLIntegral_lt_fst_eq_lintegral_lintegral_toLp (by fun_prop)]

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
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hinv : (ENNReal.ofReal r ^ q)⁻¹ ≠ ∞ := by simp [hr, hq0]
  have hcancel : ENNReal.ofReal r ^ q * (ENNReal.ofReal r ^ q)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp [hr]) (by finiteness)
  -- The Jacobian of polar coordinates cancels the kernel down to `r ^ -q`.
  have hexp : (finrank ℝ E : ℝ) + (1 - 1 / q) * q = ((finrank ℝ E - 1 : ℕ) : ℝ) + q := by
    rw [Nat.cast_pred finrank_pos]
    field_simp
    ring
  have hkernel : ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
      (ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) + (1 - 1 / q) * q))⁻¹ = (ENNReal.ofReal r ^ q)⁻¹ := by
    rw [hexp, ENNReal.ofReal_pow hr.le,
      ENNReal.pow_mul_inv_rpow_natCast_add hr0 ENNReal.ofReal_ne_top]
  calc _ = segmentBound u a q r * (ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
          (ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) + (1 - 1 / q) * q))⁻¹) := by
        rw [ENNReal.div_eq_inv_mul]
        ring
    _ = 2 ^ (q - 1) * (2 ^ (q - 1) * (2 * ((∫⁻ y : E, (∫⁻ t in Ioc 0 r,
          ‖fderiv ℝ u (WithLp.toLp 2 (a + t, y))‖ₑ) ^ q) * (ENNReal.ofReal r ^ q)⁻¹)) +
        (ENNReal.ofReal r ^ q * (ENNReal.ofReal r ^ q)⁻¹) *
          ∫⁻ y : E, ‖fderiv ℝ u (WithLp.toLp 2 (a + r, y))‖ₑ ^ q) := by
        rw [hkernel, segmentBound]
        ring
    _ = _ := by
        simp_rw [hcancel, one_mul, ENNReal.div_rpow_of_nonneg _ _ hq0.le, div_eq_mul_inv,
          lintegral_mul_const' _ _ hinv]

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
    simp [(aemeasurable_const (b := (1 : ℝ≥0∞))).setLIntegral_lt_fst_eq_lintegral_lintegral_toLp
      (V := E) (a := a), ENNReal.mul_top, NeZero.ne]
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
    (lowerSemicontinuous_slobodeckijEnergy (1 - 1 / p.toReal) p).isClosed_epigraph.preimage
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
