/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DivFunction.RealFun

import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Affine substitution in divergence functions

For a divergence function `f` and weights `a, b : ℝ≥0` with `a + b = 1`, the function
`x ↦ f (a * x + b)` is again a divergence function, `f.compAffine a b`. It is the function that
appears when the first argument of an `f`-divergence is replaced by its mixture with the second one:
the density `d(a μ + b ν)/dν` is `a (dμ/dν) + b`.

## Main definitions

* `TauCeti.DivFunction.compAffine`: the divergence function `x ↦ f (a * x + b)`.

## Main statements

* `TauCeti.DivFunction.compAffine_compAffine`: two affine substitutions compose to one.
* `TauCeti.DivFunction.realFun_compAffine`, `TauCeti.DivFunction.rightDeriv_compAffine`: the real
  function of `f.compAffine a b` and its right derivative, at the nonnegative reals.
* `TauCeti.DivFunction.xmin_compAffine`, `TauCeti.DivFunction.xmax_compAffine`: the end points of
  the effective domain are `(f.xmin - b) / a` and `(f.xmax - b) / a`, with the truncated subtraction
  and the division of `ℝ≥0∞`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/CompAffine.lean` by Rémy Degenne, declarations
`DivFunction.compAffine` and `DivFunction.compAffine_apply`. That file is adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds), by Rémy Degenne and
Lorenzo Luccioli.
-/

public section

open Set
open scoped ENNReal NNReal Pointwise

namespace TauCeti

namespace DivFunction

variable (f g : DivFunction) {a b : ℝ≥0}

/-- The divergence function `x ↦ f (a * x + b)` obtained from `f` by an affine substitution with
nonnegative weights `a`, `b` of sum `1`. -/
noncomputable def compAffine (a b : ℝ≥0) (hab : a + b = 1) : DivFunction where
  toFun x := f (a * x + b)
  apply_one' := by rw [mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one, apply_one]
  convexOn' := by
    simpa [Function.comp_def] using
      (f.convexOn.translate_left (b : ℝ≥0∞)).comp_linearMap (LinearMap.mulLeft ℝ≥0 (a : ℝ≥0∞))
  continuous' := f.continuous.comp <|
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).add continuous_const

@[simp] lemma compAffine_apply (hab : a + b = 1) (x : ℝ≥0∞) :
    f.compAffine a b hab x = f (a * x + b) := (rfl)

/-! ### Identity, constant and composed substitutions -/

@[simp] lemma compAffine_one_zero : f.compAffine 1 0 (add_zero 1) = f := by ext; simp

/-- The substitution by the constant `1` gives the zero divergence function. -/
@[simp] lemma compAffine_zero_one : f.compAffine 0 1 (zero_add 1) = 0 := by ext; simp

/-- Substituting `x ↦ c * x + d` in `f.compAffine a b` gives the substitution
`x ↦ a * c * x + (a * d + b)` in `f`. -/
@[simp] lemma compAffine_compAffine {c d : ℝ≥0} (hab : a + b = 1) (hcd : c + d = 1) :
    (f.compAffine a b hab).compAffine c d hcd =
      f.compAffine (a * c) (a * d + b) (by rw [← add_assoc, ← mul_add, hcd, mul_one, hab]) := by
  ext x
  simp [mul_add, mul_assoc, add_assoc]

/-! ### Linearity in the divergence function -/

@[simp] lemma zero_compAffine (hab : a + b = 1) : (0 : DivFunction).compAffine a b hab = 0 := by
  ext; simp

@[simp] lemma add_compAffine (hab : a + b = 1) :
    (f + g).compAffine a b hab = f.compAffine a b hab + g.compAffine a b hab := by ext; simp

@[simp] lemma smul_compAffine (c : ℝ≥0) (hab : a + b = 1) :
    (c • f).compAffine a b hab = c • f.compAffine a b hab := by ext; simp

/-! ### The real function and its right derivative -/

/-- At a nonnegative real, the real function of `f.compAffine a b` is that of `f` after the affine
substitution. -/
lemma realFun_compAffine (hab : a + b = 1) {x : ℝ} (hx : 0 ≤ x) :
    (f.compAffine a b hab).realFun x = f.realFun (a * x + b) := by
  simp [realFun_def, ENNReal.ofReal_add (mul_nonneg a.coe_nonneg hx) b.coe_nonneg,
    ENNReal.ofReal_mul a.coe_nonneg]

/-- The chain rule for the right derivative under an affine substitution, at a nonnegative real.
No differentiability or finiteness is assumed. -/
lemma rightDeriv_compAffine (hab : a + b = 1) {x : ℝ} (hx : 0 ≤ x) :
    (f.compAffine a b hab).rightDeriv x = a * f.rightDeriv (a * x + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp
  have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
  have h : EqOn (f.compAffine a b hab).realFun (fun y ↦ f.realFun (a * y + b)) (Ioi x) :=
    fun y hy ↦ f.realFun_compAffine hab (hx.trans (mem_Ioi.1 hy).le)
  rw [rightDeriv_def, derivWithin_congr h (f.realFun_compAffine hab hx),
    derivWithin_comp_mul_left (a : ℝ) (fun z ↦ f.realFun (z + b)), derivWithin_comp_add_const,
    LinearOrderedField.smul_Ioi ha', ← image_vadd]
  simp only [vadd_eq_add, add_comm (b : ℝ), image_add_const_Ioi, smul_eq_mul, rightDeriv_def]

/-! ### The effective domain -/

/-- The lower end point of the effective domain after an affine substitution. For `a = 0` the
numerator vanishes and both sides are `0`. -/
@[simp] lemma xmin_compAffine (hab : a + b = 1) :
    (f.compAffine a b hab).xmin = (f.xmin - b) / a := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp [tsub_eq_zero_of_le f.xmin_lt_one.le]
  have ha' : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha
  have hab' : (a : ℝ≥0∞) + b = 1 := mod_cast hab
  have hlt : (f.xmin - b) / a < 1 := by
    rw [ENNReal.div_lt_iff (.inl ha') (.inl ENNReal.coe_ne_top), one_mul]
    rcases le_or_gt f.xmin b with h | h
    · rwa [tsub_eq_zero_of_le h, pos_iff_ne_zero]
    · exact ENNReal.sub_lt_of_lt_add h.le (hab' ▸ f.xmin_lt_one)
  rw [xmin_def (f.compAffine a b hab)]
  refine le_antisymm ?_ (le_sInf fun x hx ↦ ENNReal.div_le_of_le_mul' ?_)
  · rw [← csInf_Ioo hlt]
    refine sInf_le_sInf fun x hx ↦ ne_top_of_mem_Ioo (f := f) (x := a * x + b) ⟨?_, ?_⟩
    · refine ENNReal.lt_add_of_sub_lt_right (.inr ENNReal.coe_ne_top) ?_
      rw [mul_comm]
      exact (ENNReal.div_lt_iff (.inl ha') (.inl ENNReal.coe_ne_top)).1 hx.1
    · calc (a : ℝ≥0∞) * x + b ≤ a * 1 + b := by gcongr; exact hx.2.le
        _ < f.xmax := by rw [mul_one, hab']; exact f.one_lt_xmax
  · exact tsub_le_iff_right.2 (xmin_le (by simpa using hx))

/-- The upper end point of the effective domain after an affine substitution. For `a = 0` the
numerator does not vanish and both sides are `∞`. -/
@[simp] lemma xmax_compAffine (hab : a + b = 1) :
    (f.compAffine a b hab).xmax = (f.xmax - b) / a := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp [ENNReal.div_zero (tsub_pos_of_lt f.one_lt_xmax).ne']
  have ha' : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha
  have hab' : (a : ℝ≥0∞) + b = 1 := mod_cast hab
  have hlt : 1 < (f.xmax - b) / a := by
    rw [ENNReal.lt_div_iff_mul_lt (.inl ha') (.inl ENNReal.coe_ne_top), one_mul]
    exact lt_tsub_iff_right.2 (hab' ▸ f.one_lt_xmax)
  rw [xmax_def (f.compAffine a b hab)]
  refine le_antisymm (sSup_le fun x hx ↦ ?_) ?_
  · rw [ENNReal.le_div_iff_mul_le (.inl ha') (.inl ENNReal.coe_ne_top), mul_comm]
    exact ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top (le_xmax (by simpa using hx))
  · rw [← csSup_Ioo hlt]
    refine sSup_le_sSup fun x hx ↦ ne_top_of_mem_Ioo (f := f) (x := a * x + b) ⟨?_, ?_⟩
    · calc f.xmin < a * 1 + b := by rw [mul_one, hab']; exact f.xmin_lt_one
        _ ≤ a * x + b := by gcongr; exact hx.1.le
    · refine lt_tsub_iff_right.1 ?_
      rw [mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (.inl ha') (.inl ENNReal.coe_ne_top)).1 hx.2

end DivFunction

end TauCeti
