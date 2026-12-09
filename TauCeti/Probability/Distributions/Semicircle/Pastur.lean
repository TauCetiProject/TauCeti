/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Pastur
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import Mathlib.Tactic.LinearCombination

/-!
# The Pastur equation of a point mass

For the point mass `δ_a` the Pastur equation `m = m_{δ_a}(z + v m)` reads
`m = (a - z - v m)⁻¹`, that is `v m² + (z - a) m + 1 = 0`. Its root in the upper half-plane is the
resolvent transform of `semicircleReal a v`. So for `ν = δ_a` the unique solution of the Pastur
equation with nonnegative imaginary part, given by
`TauCeti.Probability.existsUnique_resolventTransform_add_mul_eq`, is the semicircle transform.
This is the expected answer for the free convolution of `δ_a` with the semicircle law of
variance `v`; free convolution is not formalised here, and this file proves only the statement
about the Pastur equation.

## Main results

* `TauCeti.Probability.resolventTransform_dirac_add_mul_resolventTransform_semicircleReal`: the
  semicircle transform solves the Pastur equation of `δ_a`.
* `TauCeti.Probability.resolventTransform_dirac_add_mul_eq_iff`: it is the only solution with
  nonnegative imaginary part.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Probability

variable {a : ℝ} {v : ℝ≥0} {z : ℂ}

/-- In the upper half-plane the resolvent transform `m` of `semicircleReal a v` solves the Pastur
equation of the point mass at `a`: `m = (a - z - v m)⁻¹`. -/
theorem resolventTransform_dirac_add_mul_resolventTransform_semicircleReal (hz : 0 < z.im) :
    resolventTransform (Measure.dirac a)
        (z + (v : ℝ) * resolventTransform (semicircleReal a v) z) =
      resolventTransform (semicircleReal a v) z := by
  obtain ⟨-, hq⟩ := (eq_resolventTransform_semicircleReal_iff (a := a) (v := v) hz).1 rfl
  rw [resolventTransform_dirac, Complex.resolvent_real_eq_inv]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  linear_combination -hq

/-- **The Pastur equation of a point mass.** For `Im z > 0`, the unique solution with
`0 ≤ Im m` of `m = m_{δ_a}(z + v m)` is the resolvent transform of `semicircleReal a v`. -/
theorem resolventTransform_dirac_add_mul_eq_iff (hz : 0 < z.im) {m : ℂ} :
    0 ≤ m.im ∧ resolventTransform (Measure.dirac a) (z + (v : ℝ) * m) = m ↔
      m = resolventTransform (semicircleReal a v) z := by
  have hsc := resolventTransform_dirac_add_mul_resolventTransform_semicircleReal
    (a := a) (v := v) hz
  have hpos := ((eq_resolventTransform_semicircleReal_iff (a := a) (v := v) hz).1 rfl).1
  refine ⟨fun ⟨hm, heq⟩ ↦ eq_of_resolventTransform_add_mul_eq hz v.coe_nonneg hm hpos.le heq hsc,
    ?_⟩
  rintro rfl
  exact ⟨hpos.le, hsc⟩

end TauCeti.Probability
