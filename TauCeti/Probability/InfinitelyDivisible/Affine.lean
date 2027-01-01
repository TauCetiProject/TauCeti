/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Uniqueness

/-!
# Affine images of laws with a Lévy–Khintchine triplet

If a law `μ` on `ℝ` has the Lévy–Khintchine triplet `T = (b, σ², ν)` and `a ≠ 0`, then the image
of `μ` under `x ↦ a x + d` has the triplet `(b', a² σ², ν ∘ (a ·)⁻¹)` with drift
`b' = a b + d + a ∫ x (1{|x| ≤ 1 / |a|} - 1{|x| ≤ 1}) dν`. The correction to the drift comes
from the truncation `x 1{|x| ≤ 1}` in the Lévy–Khintchine integrand: the jump `a x` of the image
is truncated where `|x| ≤ 1 / |a|`, and the jump `x` of `μ` where `|x| ≤ 1`. The integrand
`x (1{|x| ≤ 1 / |a|} - 1{|x| ≤ 1})` vanishes near `0` and is bounded, so it is integrable against
every Lévy measure.

The triplet of an `n`-fold convolution power, the other operation of Klenke's Lemma 16.24, is
`TauCeti.HasLevyTriplet.iidSumLaw`.

## Main definitions

* `TauCeti.LevyTriplet.mapAffine T ha d`: the triplet of the image under `x ↦ a x + d` of a law
  with triplet `T`, for `a ≠ 0`.

## Main results

* `TauCeti.integrable_truncate_sub_sin`: every Lévy measure integrates the difference of the
  compensators `x 1{|x| ≤ r}` and `sin x`, for `r > 0`.
* `TauCeti.LevyTriplet.exponent_mapAffine`: its exponent at `t` is `ψ(a t) + i d t`.
* `TauCeti.HasLevyTriplet.map_mul_add`: the image of a law with triplet `T` under `x ↦ a x + d`
  has triplet `T.mapAffine ha d`.
* `TauCeti.HasLevyTriplet.map_affine`: the same for `a > 0`, with the components spelled out.
* `TauCeti.HasLevyTriplet.natCast_smul_eq_mapAffine`: if the sum of `n` independent draws has the
  law of `a X + b`, then `n T = T.mapAffine ha b`.

## References

* A. Klenke, *Probability Theory*, 2nd ed., Springer, 2014, Lemma 16.24, p. 383. Klenke
  truncates with `1{|x| < 1}`; here the truncation is `1{|x| ≤ 1}`.
-/

public section

noncomputable section

open MeasureTheory Complex Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The drift correction `x (1{|x| ≤ r} - 1{|x| ≤ 1})` of an affine image is bounded by a multiple
of `min 1 x²` when `r > 0`: it vanishes for `|x| ≤ min 1 r` and is at most `max 1 r` in absolute
value. -/
theorem abs_mul_indicator_sub_indicator_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |x * ((Icc (-r) r).indicator 1 x - (Icc (-1) 1).indicator 1 x)| ≤
      max 1 r / min 1 r ^ 2 * min 1 (x ^ 2) := by
  have hm : 0 < min 1 r := lt_min one_pos hr
  simp only [indicator_apply, mem_Icc, ← abs_le, Pi.one_apply]
  -- Where both indicators agree the left side vanishes; otherwise `min 1 r < |x| ≤ max 1 r`.
  have key {s s' : ℝ} (hs : |x| ≤ s) (hs' : s' < |x|) (hss : min 1 r ≤ s') (hsM : s ≤ max 1 r) :
      |x| ≤ max 1 r / min 1 r ^ 2 * min 1 (x ^ 2) := by
    have hx2 : min 1 r ^ 2 ≤ min 1 (x ^ 2) := by
      rw [← min_self (min 1 r ^ 2)]
      refine min_le_min ?_ ?_
      · exact pow_le_one₀ hm.le (min_le_left _ _)
      · rw [← sq_abs x]; exact pow_le_pow_left₀ hm.le (hss.trans hs'.le) 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc |x| * min 1 r ^ 2 ≤ max 1 r * min 1 r ^ 2 := by gcongr; exact hs.trans hsM
      _ ≤ max 1 r * min 1 (x ^ 2) := by gcongr
  split_ifs with h₁ h₂ h₂
  · simp only [sub_self, mul_zero, abs_zero]; positivity
  · rw [sub_zero, mul_one]
    exact key h₁ (not_le.1 h₂) (min_le_left _ _) (le_max_right _ _)
  · rw [zero_sub, mul_neg_one, abs_neg]
    exact key h₂ (not_le.1 h₁) (min_le_right _ _) (le_max_left _ _)
  · simp only [sub_self, mul_zero, abs_zero]; positivity

/-- The drift correction `x (1{|x| ≤ r} - 1{|x| ≤ 1})` is integrable against every measure
integrating `min 1 x²`, for `r > 0`. -/
theorem integrable_mul_indicator_sub_indicator {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ x * ((Icc (-r) r).indicator 1 x - (Icc (-1) 1).indicator 1 x)) ν :=
  ((integrable_min_one_sq hν).const_mul _).mono'
    (by fun_prop (disch := measurability)) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_indicator_sub_indicator_le hr x)

/-- Every measure `ν` with `∫⁻ min 1 x² dν < ∞` integrates the difference of the compensators
`x 1_{|x| ≤ r}` and `sin x`, for every truncation level `r > 0`. -/
theorem integrable_truncate_sub_sin {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ Real.truncate r x - Real.sin x) ν := by
  refine ((integrable_truncate_one_sub_sin hν).add
    (integrable_mul_indicator_sub_indicator hν hr)).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, ← Real.truncate_sub_truncate]
  ring

/-- The Lévy–Khintchine integrand of a dilated jump:
`e^{i t a x} - 1 - i t (a x) 1{|a x| ≤ 1}` is the integrand at frequency `a t` and jump `x`, minus
`i t a x (1{|x| ≤ 1 / |a|} - 1{|x| ≤ 1})`. -/
theorem levyIntegrand_mul_right (a t x : ℝ) :
    levyIntegrand t (a * x) = levyIntegrand (a * t) x -
      ((t * a * (x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x)) : ℝ) :
        ℂ) * I := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h : |a * x| ≤ 1 ↔ |x| ≤ |a|⁻¹ := by
    rw [abs_mul]
    simpa using (le_inv_mul_iff₀ (a := |x|) (b := 1) (abs_pos.2 ha)).symm
  simp only [levyIntegrand_def, Real.truncate_apply, indicator_apply, mem_Icc, ← abs_le,
    Pi.one_apply, h]
  split_ifs <;> push_cast <;> ring_nf

namespace LevyTriplet

/-- The image of a Lévy measure under `x ↦ a x` integrates `min 1 y²`, since
`min 1 (a x)² ≤ max 1 a² min 1 x²`. -/
theorem lintegral_min_map_mul_lt_top (T : LevyTriplet) (a : ℝ) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.levyMeasure.map (a * ·) < ∞ := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have hle (x : ℝ) : min 1 ((a * x) ^ 2) ≤ max 1 (a ^ 2) * min 1 (x ^ 2) := by
    rcases le_total (x ^ 2) 1 with hx | hx
    · rw [min_eq_right hx, mul_pow]
      exact (min_le_right _ _).trans (by gcongr; exact le_max_right _ _)
    · rw [min_eq_left hx, mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
  calc ∫⁻ x, ENNReal.ofReal (min 1 ((a * x) ^ 2)) ∂T.levyMeasure
      ≤ ∫⁻ x, ENNReal.ofReal (max 1 (a ^ 2)) * ENNReal.ofReal (min 1 (x ^ 2)) ∂T.levyMeasure :=
        lintegral_mono fun x ↦ by
          rw [← ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]
          exact ENNReal.ofReal_le_ofReal (hle x)
    _ < ∞ := by
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.lintegral_min_lt_top

/-- The triplet of the image under `x ↦ a x + d` (`a ≠ 0`) of a law with triplet `T = (b, σ², ν)`:
drift `a b + d + a ∫ x (1{|x| ≤ 1 / |a|} - 1{|x| ≤ 1}) dν`, Gaussian variance `a² σ²` and Lévy
measure the image of `ν` under `x ↦ a x`. -/
def mapAffine (T : LevyTriplet) {a : ℝ} (ha : a ≠ 0) (d : ℝ) : LevyTriplet where
  drift := a * T.drift + d +
    a * ∫ x, x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x) ∂T.levyMeasure
  gaussVar := (a ^ 2).toNNReal * T.gaussVar
  levyMeasure := T.levyMeasure.map (a * ·)
  measure_zero := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    convert T.measure_zero using 2
    ext x
    simp [ha]
  lintegral_min_lt_top := T.lintegral_min_map_mul_lt_top a

variable (T : LevyTriplet) {a : ℝ} (ha : a ≠ 0) (d : ℝ)

/-- The drift of `T.mapAffine ha d` is `a b + d + a ∫ x (1{|x| ≤ 1 / |a|} - 1{|x| ≤ 1}) dν`. -/
@[simp]
theorem mapAffine_drift : (T.mapAffine ha d).drift = a * T.drift + d +
    a * ∫ x, x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x)
      ∂T.levyMeasure :=
  (rfl)

/-- For a triplet carried by `[0, ∞)` with integrable tail on `(1, ∞)`, the drift of the affine
image by `x ↦ a x + d` is
`a * (T.drift + ∫_{(1, ∞)} r dν - ∫_{(|a|⁻¹, ∞)} r dν) + d`. -/
theorem mapAffine_drift_eq_tail (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure) : (T.mapAffine ha d).drift =
      a * (T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure -
        ∫ r in Ioi |a|⁻¹, r ∂T.levyMeasure) + d := by
  have hI1 : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hIa : Integrable ((Ioi |a|⁻¹).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (LevyTriplet.integrableOn_id_Ioi T hint (inv_pos.mpr (abs_pos.mpr ha)))
  -- Stage 1: expand the structure formula for the affine drift.
  have hformula : (T.mapAffine ha d).drift = a * T.drift + d +
      a * ∫ x, x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator (1 : ℝ → ℝ) x -
        (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ∂T.levyMeasure := by
    rw [LevyTriplet.mapAffine_drift]
  -- Stage 2: rewrite the drift correction as a difference of tail moments.
  have hae : ∀ᵐ x ∂T.levyMeasure, x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator (1 : ℝ → ℝ) x -
          (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) = (Ioi (1 : ℝ)).indicator (fun x : ℝ => x) x -
          (Ioi |a|⁻¹).indicator (fun x : ℝ => x) x := by
    filter_upwards [hν] with x hx
    have hc_id := Real.truncate_add_indicator_Ioi_eq_self_of_nonneg |a|⁻¹ hx
    have h1_id := Real.truncate_add_indicator_Ioi_eq_self_of_nonneg 1 hx
    have hsub := Real.truncate_sub_truncate |a|⁻¹ 1 x
    rw [← hsub]
    linarith
  -- Stage 3: integrate over the Lévy measure.
  have hint_eq : (∫ x, x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator (1 : ℝ → ℝ) x -
      (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ∂T.levyMeasure) =
      ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure - ∫ r in Ioi |a|⁻¹, r ∂T.levyMeasure := by
    rw [integral_congr_ae hae, integral_sub hI1 hIa]
    simp only [integral_indicator measurableSet_Ioi]
  rw [hformula, hint_eq]
  ring
/-- The Gaussian variance of `T.mapAffine ha d` is `a² σ²`, with `a²` as a nonnegative real. -/
theorem mapAffine_gaussVar :
    (T.mapAffine ha d).gaussVar = (a ^ 2).toNNReal * T.gaussVar :=
  (rfl)

/-- The Gaussian variance of `T.mapAffine ha d` is `a² σ²`, as a real number. -/
@[simp]
theorem coe_mapAffine_gaussVar : ((T.mapAffine ha d).gaussVar : ℝ) = a ^ 2 * T.gaussVar := by
  rw [mapAffine_gaussVar, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg a)]

/-- The Lévy measure of `T.mapAffine ha d` is the image of `ν` under `x ↦ a x`. -/
@[simp]
theorem mapAffine_levyMeasure : (T.mapAffine ha d).levyMeasure = T.levyMeasure.map (a * ·) :=
  (rfl)

/-- The Lévy measure of `T.mapAffine ha d` assigns the same mass to `{|x| = r}` as `T.levyMeasure`
does to `{|x| = r / |a|}`. -/
theorem mapAffine_levyMeasure_setOf_abs_eq (T : LevyTriplet) {a : ℝ} (ha : a ≠ 0) (d r : ℝ) :
    (T.mapAffine ha d).levyMeasure {x | |x| = r} = T.levyMeasure {x | |x| = r / |a|} := by
  rw [mapAffine_levyMeasure, Measure.map_apply (by fun_prop)
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul]
  have hapos : 0 < |a| := abs_pos.mpr ha
  constructor
  · intro h; rw [eq_div_iff hapos.ne', mul_comm]; exact h
  · intro h; rw [h]; field_simp [hapos.ne']

/-- The exponent of the affine-image triplet: `ψ'(t) = ψ(a t) + i d t`. -/
@[simp]
theorem exponent_mapAffine (t : ℝ) :
    (T.mapAffine ha d).exponent t = T.exponent (a * t) + d * t * I := by
  have hint := integrable_mul_indicator_sub_indicator T.lintegral_min_lt_top
    (inv_pos.2 (abs_pos.2 ha))
  have hlevy : ∫ y, levyIntegrand t y ∂T.levyMeasure.map (a * ·) =
      ∫ x, levyIntegrand (a * t) x ∂T.levyMeasure - (t * a * ∫ x, x *
        ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x) ∂T.levyMeasure : ℝ) *
          I := by
    rw [integral_map (by fun_prop) (measurable_levyIntegrand t).aestronglyMeasurable]
    simp_rw [levyIntegrand_mul_right a t]
    rw [integral_sub (T.integrable_levyIntegrand _) ?_, integral_mul_const, integral_complex_ofReal,
      integral_const_mul]
    exact ((hint.const_mul (t * a)).ofReal (𝕜 := ℂ)).mul_const I
  rw [exponent_def, exponent_def, mapAffine_levyMeasure, hlevy, mapAffine_drift,
    coe_mapAffine_gaussVar]
  push_cast
  ring

end LevyTriplet

namespace HasLevyTriplet

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- **Affine images.** If `μ` has triplet `T` and `a ≠ 0`, the image of `μ` under `x ↦ a x + d`
has triplet `T.mapAffine ha d`: Gaussian variance `a² σ²`, Lévy measure the image of `ν` under
`x ↦ a x`, and drift `a b + d + a ∫ x (1{|x| ≤ 1 / |a|} - 1{|x| ≤ 1}) dν`. -/
theorem map_mul_add (h : HasLevyTriplet μ T) {a : ℝ} (ha : a ≠ 0) (d : ℝ) :
    HasLevyTriplet (μ.map fun x ↦ a * x + d) (T.mapAffine ha d) := hasLevyTriplet_iff.2 fun t ↦ by
  have hAffine : (fun x ↦ a * x + d) = fun x ↦ d + a * x := funext fun _ ↦ add_comm _ _
  rw [hAffine, Probability.charFun_map_affine, h.charFun_eq, LevyTriplet.exponent_mapAffine,
    Complex.exp_add, mul_comm]

/-- **Affine images**, for `a > 0`. If `μ` has triplet `T = (b, σ², ν)` and `a > 0`, the image of
`μ` under `x ↦ a x + d` has Gaussian variance `a² σ²`, Lévy measure the image of `ν` under
`x ↦ a x`, and drift `a b + d + a ∫ x (1{|x| ≤ 1/a} - 1{|x| ≤ 1}) dν`. -/
theorem map_affine (h : HasLevyTriplet μ T) {a : ℝ} (ha : 0 < a) (d : ℝ) :
    ∃ T' : LevyTriplet, HasLevyTriplet (μ.map fun x ↦ a * x + d) T' ∧
      (T'.gaussVar : ℝ) = a ^ 2 * T.gaussVar ∧
      T'.levyMeasure = T.levyMeasure.map (fun x ↦ a * x) ∧
      T'.drift = a * T.drift + d +
        a * ∫ x, x * ((Icc (-a⁻¹) a⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x)
          ∂T.levyMeasure :=
  ⟨T.mapAffine ha.ne' d, h.map_mul_add ha.ne' d, LevyTriplet.coe_mapAffine_gaussVar _ _ _,
    LevyTriplet.mapAffine_levyMeasure _ _ _, by rw [LevyTriplet.mapAffine_drift, abs_of_pos ha]⟩

/-- If the sum of `n` independent draws from `μ` has the law of `a X + b`, where `X` has law `μ` and
`a ≠ 0`, then `n` times the triplet of `μ` is its image under `x ↦ a x + b`. -/
theorem natCast_smul_eq_mapAffine (hT : HasLevyTriplet μ T) {n : ℕ} {a b : ℝ} (ha : a ≠ 0)
    (h : iidSumLaw μ n = μ.map fun x ↦ a * x + b) : (n : ℝ≥0) • T = T.mapAffine ha b :=
  (hT.iidSumLaw n).unique (h ▸ hT.map_mul_add ha b)

end HasLevyTriplet

end TauCeti
