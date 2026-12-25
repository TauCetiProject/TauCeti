/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.MixedIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds

/-!
# Weighted cosecant row bounds

Row sums of powers of cosecants over a finite family of points on `UnitAddCircle`, weighted by
individual spacings, are bounded by integrals between cuts at the poles. Unlike a
uniform-separation estimate, this retains the different spacings of the entries. These are the
row estimates of the weighted finite Hilbert inequality of Montgomery and Vaughan,
*Hilbert's inequality*, J. London Math. Soc. (2) 8 (1974), 73–82, §2.

## Main results

* `TauCeti.pi_mul_sum_erase_mul_le_integral`: the midpoint comparison of a weighted row of a
  convex function with its integral between the cuts.
* `TauCeti.sum_erase_div_sin_sq_le_cot` and `TauCeti.sum_erase_div_sin_sq_le`: the squared
  cosecant row, bounded by `(2 / π) cot (π δ / 2)` and by `4 / (π² δ)` (Lemma 2).
* `TauCeti.two_div_pi_mul_cot_le`: the step `(2 / π) cot (π δ / 2) ≤ 4 / (π² δ)` between them.
* `TauCeti.le_half_of_mem_erase`: under the separation hypothesis, a spacing is at most `1 / 2`
  as soon as there is a second point.
* `TauCeti.sum_erase_div_sin_pow_four_le`: the fourth-power row.
* `TauCeti.sum_erase_erase_div_sin_sq_mul_sin_sq_le`: the mixed row of products of squared
  cosecants about two points (Lemma 5).
-/

public section

open Real Set MeasureTheory intervalIntegral

namespace TauCeti

-- Taking fractional parts around the reference point cuts the circle at a pole.
-- The half-spacing intervals then stay within the symmetric cutoff and are separated.
private theorem halfSpacing_intervals_fract {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} (hi : i ∈ s)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    (∀ j ∈ s.erase i, π * δ i / 2 ≤ π * Int.fract (x j - x i) - π * δ j / 2 ∧
      π * Int.fract (x j - x i) + π * δ j / 2 ≤ π - π * δ i / 2) ∧
    (∀ j ∈ s.erase i, ∀ k ∈ s.erase i, j ≠ k →
      π * δ j ≤ |π * Int.fract (x j - x i) - π * Int.fract (x k - x i)|) := by
  let y j := Int.fract (x j - x i)
  have hy (j) : ((y j : ℝ) : UnitAddCircle) = ((x j - x i : ℝ) : UnitAddCircle) :=
    AddCircle.coe_fract _
  constructor
  · intro j hj
    have hji := Finset.ne_of_mem_erase hj
    have hjs := Finset.mem_of_mem_erase hj
    have hnorm : max (δ i) (δ j) ≤ ‖((x j - x i : ℝ) : UnitAddCircle)‖ := by
      refine max_le ?_ (hsep j hjs i hi hji)
      simpa only [AddCircle.coe_sub, norm_sub_rev] using hsep i hi j hjs hji.symm
    rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min] at hnorm
    obtain ⟨hl, hu⟩ := le_min_iff.mp hnorm
    have hlo := mul_le_mul_of_nonneg_left hl pi_pos.le
    have hup := mul_le_mul_of_nonneg_left hu pi_pos.le
    rw [mul_sub, mul_one] at hup
    have hd := mul_le_mul_of_nonneg_left (le_max_left (δ i) (δ j)) pi_pos.le
    have hr := mul_le_mul_of_nonneg_left (le_max_right (δ i) (δ j)) pi_pos.le
    exact ⟨by linarith only [hlo, hd, hr], by linarith only [hup, hd, hr]⟩
  · intro j hj k hk hne
    have hcomp : ((y j - y k : ℝ) : UnitAddCircle) = ((x j - x k : ℝ) : UnitAddCircle) := by
      simp only [AddCircle.coe_sub, hy, sub_sub_sub_cancel_right]
    have hdist : ‖((x j - x k : ℝ) : UnitAddCircle)‖ ≤ |y j - y k| := by
      rw [← hcomp, ← Real.norm_eq_abs]
      -- The unit circle is the normed quotient of ℝ by the integer multiples of 1.
      exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
    simpa only [← mul_sub, abs_mul, abs_of_pos pi_pos] using mul_le_mul_of_nonneg_left
      ((hsep j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hne).trans hdist)
      pi_pos.le

/-- A spacing is at most `1 / 2` as soon as there is a second point, since every circular
distance is. -/
theorem le_half_of_mem_erase {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i k : ι} (hi : i ∈ s) (hk : k ∈ s.erase i)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    δ i ≤ 1 / 2 :=
  (hsep i hi k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm).trans <|
    (AddCircle.norm_le_half_period 1 one_ne_zero).trans_eq (by norm_num)

/-- The midpoint comparison for a weighted row about `x i`. For `f` convex and nonnegative on
`(0, π)`, the values of `f` at the angles `π * fract (x j - x i)`, weighted by the spacings
`δ j`, are bounded by the integral of `f` between the cuts of radius `π * δ i / 2` about the
poles `0` and `π`. Each `δ j` is a lower bound for all circular distances from `x j` to the other
points. -/
theorem pi_mul_sum_erase_mul_le_integral {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 π) f)
    (hf₀ : ∀ t ∈ Ioo 0 π, 0 ≤ f t) (hi : i ∈ s) (hδi : 0 < δ i) (hδi₁ : δ i ≤ 1)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    π * ∑ j ∈ s.erase i, δ j * f (π * Int.fract (x j - x i)) ≤
      ∫ t in π * δ i / 2..π - π * δ i / 2, f t := by
  have ha : 0 < π * δ i / 2 := by positivity
  have hab : π * δ i / 2 ≤ π - π * δ i / 2 := by nlinarith [pi_pos]
  obtain ⟨hends, hsep'⟩ := halfSpacing_intervals_fract hi hsep
  have hdom : Icc (π * δ i / 2) (π - π * δ i / 2) ⊆ Ioo 0 π :=
    Icc_subset_Ioo ha (sub_lt_self π ha)
  -- Every other point is at positive distance `δ i` from `x i`, so its angle is in `(0, π)`.
  have hpt (j) (hj : j ∈ s.erase i) : π * Int.fract (x j - x i) ∈ Ioo 0 π := by
    have hpos : 0 < Int.fract (x j - x i) := by
      refine (Int.fract_nonneg _).lt_of_ne fun h ↦ ?_
      have hd : δ i ≤ ‖((x j - x i : ℝ) : UnitAddCircle)‖ := by
        simpa only [AddCircle.coe_sub, norm_sub_rev] using
          hsep i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      rw [← AddCircle.coe_fract (x j - x i), ← h, AddCircle.coe_zero, norm_zero] at hd
      exact hd.not_gt hδi
    exact ⟨mul_pos pi_pos hpos, mul_lt_of_lt_one_right pi_pos (Int.fract_lt_one _)⟩
  have hmain := (hf.subset hdom (convex_Icc _ _)).sum_mul_le_intervalIntegral_midpoint hab
    (fun t ht ↦ hf₀ t (hdom ht)) (fun j hj _ ↦ hf₀ _ (hpt j hj)) hends hsep'
  simpa only [Finset.mul_sum, mul_assoc] using hmain

/-- The cut integral of a power of cosecant is symmetric about `π / 2`, which turns it into
twice the value of an odd function of `cot` at the cut radius. -/
private theorem integral_cut_eq {a : ℝ} (ha : 0 < a) (haπ : a < π / 2) {F : ℝ → ℝ}
    (hF : ∀ y, F (-y) = -F y) {g : ℝ → ℝ}
    (hg : (∀ t ∈ uIcc a (π - a), sin t ≠ 0) →
      (∫ t in a..π - a, g t) = F (cot a) - F (cot (π - a))) :
    (∫ t in a..π - a, g t) = 2 * F (cot a) := by
  have hsub : uIcc a (π - a) ⊆ Ioo 0 π := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Ioo ha (by linarith)
  rw [hg fun t ht ↦ (sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2).ne']
  rw [cot_pi_sub, hF]
  ring

/-- The common argument of the squared and fourth-power row bounds. Let `f` be convex on
`(0, π)`, nonnegative, unchanged when its argument `π t` is replaced by `π * fract t`, and have
integrals `F (cot a) - F (cot b)` away from the poles for an odd `F`. Then the row of `f` about
`x i` weighted by the spacings is at most `(2 / π) F (cot (π δ i / 2))`. The cut integral between
`π δ i / 2` and `π - π δ i / 2` is `2 F (cot (π δ i / 2))`. -/
private theorem sum_erase_mul_le_two_div_pi_mul {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} {f F : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 π) f) (hf₀ : ∀ t, 0 ≤ f t)
    (hfract : ∀ t, f (π * Int.fract t) = f (π * t)) (hF : ∀ y, F (-y) = -F y)
    (hint : ∀ a b, (∀ t ∈ uIcc a b, sin t ≠ 0) → (∫ t in a..b, f t) = F (cot a) - F (cot b))
    (hi : i ∈ s) (hδi : 0 < δ i) (hδi₁ : δ i ≤ 1)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    ∑ j ∈ s.erase i, δ j * f (π * (x j - x i)) ≤ 2 / π * F (cot (π * δ i / 2)) := by
  have h := pi_mul_sum_erase_mul_le_integral hf (fun t _ ↦ hf₀ t) hi hδi hδi₁ hsep
  simp only [hfract] at h
  rcases (s.erase i).eq_empty_or_nonempty with hempty | ⟨k, hk⟩
  · -- With no other point, `F (cot (π δ i / 2))` is half the integral between the cuts, which
    -- bounds the empty row, or `F 0 = 0` when the cuts meet at `π / 2`.
    rw [hempty, Finset.sum_empty]
    refine mul_nonneg (by positivity) ?_
    rcases hδi₁.lt_or_eq with hlt | heq
    · have hcut := integral_cut_eq (a := π * δ i / 2) (by positivity) (by nlinarith [pi_pos]) hF
        (hint _ _)
      rw [hempty, Finset.sum_empty, mul_zero, hcut] at h
      linarith
    · have h0 := hF 0
      rw [neg_zero] at h0
      rw [heq, mul_one, cot_eq_cos_div_sin, cos_pi_div_two, zero_div]
      linarith
  have hd := le_half_of_mem_erase hi hk hsep
  rw [integral_cut_eq (a := π * δ i / 2) (by positivity) (by nlinarith [pi_pos]) hF
    (hint _ _)] at h
  calc
    _ = π⁻¹ * (π * ∑ j ∈ s.erase i, δ j * f (π * (x j - x i))) :=
      (inv_mul_cancel_left₀ pi_ne_zero _).symm
    _ ≤ π⁻¹ * (2 * F (cot (π * δ i / 2))) := by gcongr
    _ = _ := by ring

/-- The sum of squared cosecants over `s.erase i` with weights `δ j` is at most
`(2 / π) cot (π δ i / 2)`. Each `δ j` is a lower bound for all circular distances from `x j` to
the other points, and `δ i ≤ 1` (which holds automatically unless `x i` is the only point). Only
the reference spacing must be positive. This is the sharp form of the diagonal estimate of
Montgomery and Vaughan, *Hilbert's inequality* (1974), Lemma 2. -/
theorem sum_erase_div_sin_sq_le_cot {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} (hi : i ∈ s) (hδi : 0 < δ i) (hδi₁ : δ i ≤ 1)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    ∑ j ∈ s.erase i, δ j / sin (π * (x j - x i)) ^ 2 ≤ 2 / π * cot (π * δ i / 2) := by
  simpa only [div_eq_mul_inv, id_eq] using sum_erase_mul_le_two_div_pi_mul
    (f := fun t ↦ (sin t ^ 2)⁻¹) (F := id) (convexOn_inv_sin_pow_Ioo 2) (fun t ↦ by positivity)
    (fun t ↦ by simp only [sin_pi_mul_fract_sq]) (fun _ ↦ rfl) (fun _ _ ↦ integral_inv_sin_sq) hi
    hδi hδi₁ hsep

/-- At a cut radius `π δ / 2` with `0 < δ ≤ 2`, the cotangent bound `cot y ≤ 1 / y` gives
`(2 / π) cot (π δ / 2) ≤ 4 / (π² δ)`. -/
theorem two_div_pi_mul_cot_le {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ 2) :
    2 / π * cot (π * δ / 2) ≤ 4 / (π ^ 2 * δ) := by
  have hcot := cot_le_inv (by positivity : 0 ≤ π * δ / 2) (by nlinarith [pi_pos])
  calc
    _ ≤ 2 / π * (π * δ / 2)⁻¹ := by gcongr
    _ = _ := by field_simp; ring

/-- The sum of squared cosecants over `s.erase i` with weights `δ j` is at most
`4 / (π² * δ i)`. Each `δ j` is a lower bound for all circular distances from `x j` to the
other points. Only the reference spacing must be positive; negative weights contribute
nonpositively and need not be excluded. This is the diagonal estimate from Montgomery and
Vaughan, *Hilbert's inequality* (1974), Lemma 2. -/
theorem sum_erase_div_sin_sq_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} (hi : i ∈ s) (hδi : 0 < δ i)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    ∑ j ∈ s.erase i, δ j / sin (π * (x j - x i)) ^ 2 ≤ 4 / (π ^ 2 * δ i) := by
  rcases (s.erase i).eq_empty_or_nonempty with hempty | ⟨k, hk⟩
  · rw [hempty, Finset.sum_empty]
    positivity
  have hd := le_half_of_mem_erase hi hk hsep
  exact (sum_erase_div_sin_sq_le_cot hi hδi (by linarith) hsep).trans
    (two_div_pi_mul_cot_le hδi (by linarith))

/-- The sum of fourth powers of cosecants over `s.erase i` with weights `δ j` is at most
`(2 / π) (cot c + cot³ c / 3)` with `c = π δ i / 2`. Each `δ j` is a lower bound for all
circular distances from `x j` to the other points, and `δ i ≤ 1`. This is the fourth-power
diagonal estimate in the weighted Hilbert inequality. -/
theorem sum_erase_div_sin_pow_four_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {i : ι} (hi : i ∈ s) (hδi : 0 < δ i) (hδi₁ : δ i ≤ 1)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    ∑ j ∈ s.erase i, δ j / sin (π * (x j - x i)) ^ 4 ≤
      2 / π * (cot (π * δ i / 2) + cot (π * δ i / 2) ^ 3 / 3) := by
  simpa only [div_eq_mul_inv] using sum_erase_mul_le_two_div_pi_mul
    (f := fun t ↦ (sin t ^ 4)⁻¹) (F := fun y ↦ y + y ^ 3 / 3) (convexOn_inv_sin_pow_Ioo 4)
    (fun t ↦ by positivity)
    (fun t ↦ by simp only [show 4 = 2 * 2 from rfl, pow_mul, sin_pi_mul_fract_sq])
    (fun y ↦ by ring) (fun _ _ ↦ integral_inv_sin_pow_four) hi hδi hδi₁ hsep

/-- The product of the squared cosecants at the reduced positions `π fract (t - a)` and
`π fract (t - a) - π fract (b - a)` is the product at `π (t - a)` and `π (t - b)`. -/
private theorem mixed_kernel_fract (a b t : ℝ) :
    (sin (π * Int.fract (t - a)) ^ 2)⁻¹ *
        (sin (π * Int.fract (t - a) - π * Int.fract (b - a)) ^ 2)⁻¹ =
      (sin (π * (t - a)) ^ 2 * sin (π * (t - b)) ^ 2)⁻¹ := by
  have he : Int.fract (t - a) - Int.fract (b - a) = (t - b) - ((⌊t - a⌋ - ⌊b - a⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub]
    ring
  rw [← mul_sub, he, sin_pi_mul_fract_sq, mul_inv,
    ← sin_pi_mul_fract_sq (t - b - ((⌊t - a⌋ - ⌊b - a⌋ : ℤ) : ℝ)), Int.fract_sub_intCast,
    sin_pi_mul_fract_sq]

/-- The midpoint comparison on one gap: for `φ` convex and nonnegative on `[l, u]`, the points
of `T ⊆ s.erase r` whose half-spacing intervals about `π fract (x j - x r)` lie in `[l, u]`
contribute at most the integral of `φ` over `[l, u]`. -/
private theorem sum_mul_le_integral_of_subset {ι : Type*} [DecidableEq ι] {s T : Finset ι}
    {x δ : ι → ℝ} {r : ι} (hr : r ∈ s)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖)
    (hT : T ⊆ s.erase r) {l u : ℝ} (hlu : l ≤ u) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc l u) φ)
    (hφ₀ : ∀ t, 0 ≤ φ t)
    (hin : ∀ j ∈ T, l ≤ π * Int.fract (x j - x r) - π * δ j / 2 ∧
      π * Int.fract (x j - x r) + π * δ j / 2 ≤ u) :
    ∑ j ∈ T, π * δ j * φ (π * Int.fract (x j - x r)) ≤ ∫ t in l..u, φ t :=
  hφ.sum_mul_le_intervalIntegral_midpoint hlu (fun t _ ↦ hφ₀ t) (fun _ _ _ ↦ hφ₀ _) hin
    fun j hj k hk hjk ↦ (halfSpacing_intervals_fract hr hsep).2 j (hT hj) k (hT hk) hjk

/-- The two-gap midpoint comparison for the mixed row sum: about `x r`, the other points split
into those before and after `x m`, and each part is compared with the integral of the mixed
kernel over its gap between the cuts. -/
private theorem pi_mul_sum_erase_erase_le_integral_add_integral {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {x δ : ι → ℝ} {r m : ι} (hr : r ∈ s) (hm : m ∈ s) (hrm : r ≠ m)
    (hδr : 0 < δ r) (hδm : 0 < δ m)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    π * ∑ j ∈ (s.erase r).erase m,
        δ j / (sin (π * (x j - x r)) ^ 2 * sin (π * (x j - x m)) ^ 2) ≤
      (∫ t in π * δ r / 2..π * Int.fract (x m - x r) - π * δ m / 2,
          (sin t ^ 2)⁻¹ * (sin (t - π * Int.fract (x m - x r)) ^ 2)⁻¹) +
        ∫ t in π * Int.fract (x m - x r) + π * δ m / 2..π - π * δ r / 2,
          (sin t ^ 2)⁻¹ * (sin (t - π * Int.fract (x m - x r)) ^ 2)⁻¹ := by
  let y (j : ι) : ℝ := π * Int.fract (x j - x r)
  let A := y m
  let φ (t : ℝ) : ℝ := (sin t ^ 2)⁻¹ * (sin (t - A) ^ 2)⁻¹
  obtain ⟨hends, hsep'⟩ := halfSpacing_intervals_fract hr hsep
  have hends' : ∀ j ∈ s.erase r,
      π * δ r / 2 ≤ y j - π * δ j / 2 ∧ y j + π * δ j / 2 ≤ π - π * δ r / 2 := hends
  have hm' : m ∈ s.erase r := Finset.mem_erase.mpr ⟨hrm.symm, hm⟩
  have hb : 0 < π * δ r / 2 := by positivity
  have hc : 0 < π * δ m / 2 := by positivity
  obtain ⟨hbA, hAb⟩ : π * δ r / 2 ≤ A - π * δ m / 2 ∧ A + π * δ m / 2 ≤ π - π * δ r / 2 :=
    hends m hm'
  have hT (p : ι → Prop) [DecidablePred p] : ((s.erase r).erase m).filter p ⊆ s.erase r :=
    (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  -- Each other point is at distance at least its own spacing and the spacing of `x m` from `A`.
  have hgap (j : ι) (hj : j ∈ (s.erase r).erase m) :
      π * δ j ≤ |y j - A| ∧ π * δ m ≤ |y j - A| :=
    ⟨hsep' j (Finset.mem_of_mem_erase hj) m hm' (Finset.ne_of_mem_erase hj), by
      simpa only [abs_sub_comm] using hsep' m hm' j (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj).symm⟩
  have hA₀ : 0 ≤ A := mul_nonneg pi_pos.le (Int.fract_nonneg _)
  have hAπ : A < π := by
    have := Int.fract_lt_one (x m - x r)
    dsimp only [A, y]
    nlinarith [pi_pos]
  have hL := sum_mul_le_integral_of_subset (φ := φ) hr hsep (hT fun j ↦ y j < A)
    (l := π * δ r / 2) (u := A - π * δ m / 2) (by linarith)
    ((convexOn_inv_sin_sq_mul_inv_sin_sub_sq_Ioo_left hAπ.le).subset
      (Icc_subset_Ioo hb (by linarith)) (convex_Icc _ _)) (fun t ↦ by positivity) fun j hj ↦ by
    obtain ⟨hj, hlt⟩ := Finset.mem_filter.mp hj
    have h := hgap j hj
    rw [abs_of_neg (sub_neg.mpr hlt)] at h
    exact ⟨(hends' j (Finset.mem_of_mem_erase hj)).1, by linarith [h.1, h.2]⟩
  have hR := sum_mul_le_integral_of_subset (φ := φ) hr hsep (hT fun j ↦ ¬ y j < A)
    (l := A + π * δ m / 2) (u := π - π * δ r / 2) (by linarith)
    ((convexOn_inv_sin_sq_mul_inv_sin_sub_sq_Ioo_right hA₀).subset
      (Icc_subset_Ioo (by linarith) (by linarith)) (convex_Icc _ _))
    (fun t ↦ by positivity) fun j hj ↦ by
    obtain ⟨hj, hle⟩ := Finset.mem_filter.mp hj
    have h := hgap j hj
    rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hle))] at h
    exact ⟨by linarith [h.1, h.2], (hends' j (Finset.mem_of_mem_erase hj)).2⟩
  have hterm (j : ι) : π * δ j * φ (y j) =
      π * (δ j / (sin (π * (x j - x r)) ^ 2 * sin (π * (x j - x m)) ^ 2)) := by
    simp only [φ, y, A, mixed_kernel_fract, div_eq_mul_inv, mul_assoc]
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun j ↦ y j < A)]
  simp only [← hterm]
  exact add_le_add hL hR

/-- The mixed row sum in the weighted Hilbert inequality. For distinct points `x r` and `x m`,
the products of the squared cosecants at `x j - x r` and `x j - x m` over the other points,
weighted by `δ j`, sum to at most `(2 / π) (cot (π δ r / 2) + cot (π δ m / 2))` divided by the
squared sine at `x r - x m`. Each `δ j` is a lower bound for all circular distances from `x j`
to the other points, and only the spacings at `x r` and `x m` must be positive. This is the
estimate of Montgomery and Vaughan, *Hilbert's inequality* (1974), Lemma 5. -/
theorem sum_erase_erase_div_sin_sq_mul_sin_sq_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {x δ : ι → ℝ} {r m : ι} (hr : r ∈ s) (hm : m ∈ s) (hrm : r ≠ m)
    (hδr : 0 < δ r) (hδm : 0 < δ m)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ j ≤ ‖((x j - x k : ℝ) : UnitAddCircle)‖) :
    ∑ j ∈ (s.erase r).erase m, δ j / (sin (π * (x j - x r)) ^ 2 * sin (π * (x j - x m)) ^ 2) ≤
      2 / π * (cot (π * δ r / 2) + cot (π * δ m / 2)) / sin (π * (x r - x m)) ^ 2 := by
  have hb : 0 < π * δ r / 2 := by positivity
  have hc : 0 < π * δ m / 2 := by positivity
  obtain ⟨hbA, hAb⟩ := (halfSpacing_intervals_fract hr hsep).1 m
    (Finset.mem_erase.mpr ⟨hrm.symm, hm⟩)
  have hint := integral_inv_sin_sq_mul_inv_sin_sub_sq_add_integral_le
    (a := π * Int.fract (x m - x r)) hb hc (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hsinA : sin (π * Int.fract (x m - x r)) ^ 2 = sin (π * (x r - x m)) ^ 2 := by
    rw [sin_pi_mul_fract_sq, ← neg_sub, mul_neg, sin_neg, neg_sq]
  rw [hsinA] at hint
  have htotal := (pi_mul_sum_erase_erase_le_integral_add_integral hr hm hrm hδr hδm hsep).trans hint
  calc
    _ = π⁻¹ * (π * ∑ j ∈ (s.erase r).erase m,
        δ j / (sin (π * (x j - x r)) ^ 2 * sin (π * (x j - x m)) ^ 2)) := by
      field_simp [pi_ne_zero]
    _ ≤ π⁻¹ * ((2 * cot (π * δ r / 2) + 2 * cot (π * δ m / 2)) /
        sin (π * (x r - x m)) ^ 2) := by gcongr
    _ = _ := by ring

end TauCeti
