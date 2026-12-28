/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Algebra.Field
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# Affine changes of variables in interval integrals

The lower integral over an unoriented interval transforms by the reciprocal absolute slope
under an invertible affine change of variables. No measurability hypothesis on the integrand
is needed: the change of variables is a measurable equivalence. This form also handles reversal
of time and infinite integrals, as needed when integrating the speed of a metric curve.

For functions valued in a normed group, `IntervalIntegrable.comp_two_mul_sub_one_iff` and (in a
real normed space) `intervalIntegral.integral_comp_two_mul_sub_one` record the substitution
`x = 2t - 1` from `[0, 1]` to `[-1, 1]` for interval integrability and for the interval integral,
used to relate beta integrals and Jacobi weights.

`IntervalIntegrable.comp_mul_add` pulls interval integrability back along an affine map.
In `MeasureTheory.LocallyIntegrable.intervalIntegrable_comp_mul_add`, the composite of a locally
integrable function with an affine map `s ↦ c * s + d` is interval integrable on every interval,
also for `c = 0`.

`intervalIntegral.integral_eq_smul_setIntegral_Icc_ite` rescales an integral from `a` to
`x ≤ a + c` to `c` times an integral over the fixed interval `[0, 1]`, in which `x` appears only
through a cut-off. This is the form in which iterated coordinate integrals over a box are
parametrized by the unit cube.
-/

public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace TauCeti

/-- An invertible affine change of variables in a lower integral over an unoriented interval.
The integrand need not be measurable, and either integral may be infinite. -/
theorem setLIntegral_comp_mul_add_uIoc (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : c ≠ 0)
    (d a b : ℝ) :
    ∫⁻ t in Ι a b, f (c * t + d) =
      ENNReal.ofReal |c⁻¹| * ∫⁻ t in Ι (c * a + d) (c * b + d), f t := by
  let e : ℝ ≃ᵐ ℝ :=
    (affineHomeomorph c d hc).toMeasurableEquiv
  have heq : (e : ℝ → ℝ) = (fun t ↦ t + d) ∘ (fun t ↦ c * t) := by
    funext t
    simp only [e, Homeomorph.toMeasurableEquiv_coe, affineHomeomorph_apply,
      Function.comp_apply]
  have hmap : volume.map e = ENNReal.ofReal |c⁻¹| • volume := by
    simpa only [heq, Function.comp_def] using map_volume_mul_add hc d
  have hpre : e ⁻¹' uIcc (c * a + d) (c * b + d) = uIcc a b := by
    rw [heq, preimage_comp, preimage_add_const_uIcc, preimage_const_mul_uIcc hc]
    simp [hc]
  have h := setLIntegral_comp_preimage_of_map_eq_smul hmap f
    (uIcc (c * a + d) (c * b + d))
  rw [hpre] at h
  have hrestrict (u v : ℝ) : volume.restrict (Ι u v) = volume.restrict (uIcc u v) :=
    restrict_Ioc_eq_restrict_Icc
  simpa only [heq, Function.comp_def, hrestrict] using h

end TauCeti

/-- The substitution `x = 2t - 1` carries `[0, 1]` onto `[-1, 1]`: interval integrability on
`[-1, 1]` is interval integrability of the composite on `[0, 1]`. -/
theorem IntervalIntegrable.comp_two_mul_sub_one_iff {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} :
    IntervalIntegrable (fun t => f (2 * t - 1)) volume 0 1 ↔
      IntervalIntegrable f volume (-1) 1 := by
  have h := (IntervalIntegrable.comp_mul_left_iff (f := fun x => f (x - 1)) (a := -1 + 1)
    (b := 1 + 1) two_ne_zero).trans
    (IntervalIntegrable.comp_sub_right_iff (f := f) (a := -1) (b := 1) (c := 1))
  rwa [show (-1 + 1 : ℝ) / 2 = 0 by norm_num, show (1 + 1 : ℝ) / 2 = 1 by norm_num] at h

/-- An affine map pulls integrability on the image interval back to the original interval. -/
theorem IntervalIntegrable.comp_mul_add {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    {c d a b : ℝ} (hu : IntervalIntegrable u volume (c * a + d) (c * b + d)) :
    IntervalIntegrable (fun s ↦ u (c * s + d)) volume a b := by
  rcases eq_or_ne c 0 with hc | hc
  · simp [hc]
  simpa only [add_sub_cancel_right, mul_div_cancel_left₀ _ hc] using
    (hu.comp_add_right d).comp_mul_left (c := c)

/-- The composite of a locally integrable function with an affine map `s ↦ c * s + d` is interval
integrable on every interval. For `c = 0` the composite is constant. -/
theorem MeasureTheory.LocallyIntegrable.intervalIntegrable_comp_mul_add {E : Type*}
    [NormedAddCommGroup E] {u : ℝ → E} (hu : LocallyIntegrable u volume) (c d a b : ℝ) :
    IntervalIntegrable (fun s ↦ u (c * s + d)) volume a b := by
  exact IntervalIntegrable.comp_mul_add
    (hu.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

namespace intervalIntegral

/-- An interval integral starting at `a` is a rescaled integral over `[0, 1]`: if
`a ≤ x ≤ a + c`, then `∫ y in a..x, g y` is `c` times the integral over `s ∈ [0, 1]` of
`g (a + c * s)`, cut off where `a + c * s` exceeds `x`. No integrability is needed. -/
theorem integral_eq_smul_setIntegral_Icc_ite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) {a c x : ℝ} (hax : a ≤ x) (hxc : x ≤ a + c) :
    ∫ y in a..x, g y = c • ∫ s in Icc (0 : ℝ) 1, if a + c * s ≤ x then g (a + c * s) else 0 := by
  rcases (show (0 : ℝ) ≤ c by linarith).eq_or_lt with rfl | hc
  · rw [show x = a by linarith, integral_same, zero_smul]
  have hu₀ : 0 ≤ (x - a) / c := div_nonneg (by linarith) hc.le
  have hu₁ : (x - a) / c ≤ 1 := (div_le_one hc).2 (by linarith)
  have hiff (s : ℝ) : a + c * s ≤ x ↔ s ≤ (x - a) / c := by
    rw [le_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  have hind : (fun s : ℝ ↦ if a + c * s ≤ x then g (a + c * s) else 0) =
      (Iic ((x - a) / c)).indicator (fun s ↦ g (a + c * s)) := by
    ext s
    simp only [indicator_apply, mem_Iic, hiff]
  -- The cut-off restricts `[0, 1]` to `[0, (x - a) / c]`.
  have hset : Icc 0 1 ∩ Iic ((x - a) / c) = Icc 0 ((x - a) / c) := by
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · exact fun h ↦ ⟨⟨h.1, h.2.trans hu₁⟩, h.2⟩
  rw [hind, setIntegral_indicator measurableSet_Iic, hset, integral_Icc_eq_integral_Ioc,
    ← integral_of_le hu₀]
  -- Substitute `y = a + c * s`.
  rw [integral_comp_add_mul _ hc.ne']
  simp [hc.ne', smul_smul, mul_div_cancel₀]

/-- The substitution `x = 2t - 1` carries `[0, 1]` onto `[-1, 1]`: an integral over `[-1, 1]` is
twice the integral of the composite over `[0, 1]`. -/
theorem integral_comp_two_mul_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x in (-1)..1, f x = (2 : ℝ) • ∫ t in 0..1, f (2 * t - 1) := by
  have h := intervalIntegral.smul_integral_comp_mul_add f (a := 0) (b := 1) 2 (-1)
  norm_num only [mul_zero, zero_add, mul_one] at h
  simpa only [← sub_eq_add_neg] using h.symm

end intervalIntegral
