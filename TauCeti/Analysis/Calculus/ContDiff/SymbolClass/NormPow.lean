/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Powers of the norm and inversion as symbols at infinity

On a real inner product space the power `‖x‖ ^ p` is a symbol of order `p` and of every regularity
at infinity (`TauCeti.isSymbolAtInfinity_norm_rpow`): each derivative gains a factor `‖x‖⁻¹`.
Since the inversion `x ↦ (R / ‖x‖) ^ 2 • x` in a sphere about the origin is a multiple of
`‖x‖ ^ (-2) • x`, it is a symbol of order `-1` (`TauCeti.isSymbolAtInfinity_inversion_zero`).

Composing with the inversion turns a function `h` that is smooth at the origin into a function
near infinity which differs from its limit `h 0` by a symbol of order `-1`
(`TauCeti.isSymbolAtInfinity_comp_inversion_zero_sub`). Products `‖x‖ ^ p • h (inversion 0 R x)` are
therefore equal to `h 0 • ‖x‖ ^ p` up to a symbol of order `p - 1`
(`TauCeti.isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero_sub`). For `p = 2 - n`, where `n` is
the dimension, and `R = 1` this product is the Kelvin transform `TauCeti.kelvinTransform h`: it is a
symbol of order `2 - n` (`TauCeti.isSymbolAtInfinity_kelvinTransform`) with leading term
`‖x‖ ^ (2 - n) • h 0` (`TauCeti.isSymbolAtInfinity_kelvinTransform_sub`). This is the form in which
expansions at infinity of harmonic functions arise.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137, 2001,
  Chapter 4.
-/

public section

open Asymptotics Bornology EuclideanGeometry Filter Metric Module Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The power `‖x‖ ^ p` is a symbol of order `p` and of every regularity at infinity. -/
theorem isSymbolAtInfinity_norm_rpow (k : ℕ) (p : ℝ) :
    IsSymbolAtInfinity k p fun x : E ↦ ‖x‖ ^ p := by
  have hne : ∀ᶠ x : E in cobounded E, x ≠ 0 :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono fun _ ↦ norm_pos_iff.1
  induction k generalizing p with
  | zero =>
    refine isSymbolAtInfinity_iff.2 ⟨hne.mono fun x hx ↦ contDiffAt_norm_rpow_of_ne p hx,
      fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    refine IsBigO.of_bound 1 (.of_forall fun x ↦ ?_)
    simp
  | succ k ih =>
    refine isSymbolAtInfinity_add_one_iff.2
      ⟨hne.mono fun x hx ↦ contDiffAt_norm_rpow_of_ne p hx, isBigO_refl _ _, ?_⟩
    -- The derivative `p ‖x‖ ^ (p - 2) ⟪x, ·⟫` is a product of symbols of orders `p - 2` and `1`.
    have h := ((ih (p - 2)).const_smul p).smul (innerSL ℝ (E := E)).isSymbolAlong
    rw [show p - 2 + 1 = p - 1 by ring] at h
    refine IsSymbolAtInfinity.congr h (.of_forall fun x ↦ ?_)
    simp only [TauCeti.fderiv_norm_rpow, smul_eq_mul]

/-- The inversion in a sphere about the origin is a symbol of order `-1` and of every regularity
at infinity. -/
theorem isSymbolAtInfinity_inversion_zero (k : ℕ) (R : ℝ) :
    IsSymbolAtInfinity k (-1) (inversion (0 : E) R) := by
  have h := ((isSymbolAtInfinity_norm_rpow (E := E) k (-2)).const_smul (R ^ 2)).smul
    (ContinuousLinearMap.id ℝ E).isSymbolAlong
  rw [show (-2 + 1 : ℝ) = -1 by norm_num] at h
  refine IsSymbolAtInfinity.congr h (.of_forall fun x ↦ ?_)
  simp [inversion_def, div_eq_mul_inv, mul_pow, Real.rpow_neg (norm_nonneg x)]

/-- If `h` is smooth at the origin, then `x ↦ h (inversion 0 R x)` differs from its limit `h 0`
at infinity by a symbol of order `-1`. -/
theorem isSymbolAtInfinity_comp_inversion_zero_sub {k : ℕ} {h : E → F}
    (hh : ContDiffAt ℝ (max k 1 : ℕ) h 0) (R : ℝ) :
    IsSymbolAtInfinity k (-1) fun x ↦ h (inversion 0 R x) - h 0 :=
  IsSymbolAtInfinity.comp_sub (by simpa using isSymbolAtInfinity_inversion_zero k R)
    (by norm_num) hh

/-- If `h` is smooth at the origin, then `‖x‖ ^ p • h (inversion 0 R x)` is a symbol of order `p`
at infinity. -/
theorem isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero {k : ℕ} {h : E → F}
    (hh : ContDiffAt ℝ k h 0) (p R : ℝ) :
    IsSymbolAtInfinity k p fun x ↦ ‖x‖ ^ p • h (inversion 0 R x) := by
  have h0 : IsSymbolAtInfinity k 0 fun x ↦ h (inversion 0 R x) :=
    IsSymbolAtInfinity.comp_of_contDiffAt (by simpa using isSymbolAtInfinity_inversion_zero k R)
      (by norm_num) hh
  simpa using (isSymbolAtInfinity_norm_rpow k p).smul h0

/-- **Leading term at infinity.** If `h` is smooth at the origin, then
`‖x‖ ^ p • h (inversion 0 R x)` is equal to `‖x‖ ^ p • h 0` up to a symbol of order `p - 1` at
infinity. -/
theorem isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero_sub {k : ℕ} {h : E → F}
    (hh : ContDiffAt ℝ (max k 1 : ℕ) h 0) (p R : ℝ) :
    IsSymbolAtInfinity k (p - 1) fun x ↦ ‖x‖ ^ p • h (inversion 0 R x) - ‖x‖ ^ p • h 0 := by
  simpa only [smul_sub, sub_eq_add_neg p] using
    (isSymbolAtInfinity_norm_rpow k p).smul (isSymbolAtInfinity_comp_inversion_zero_sub hh R)

/-- **Decay of the Kelvin transform.** If `h` is smooth at the origin of a real inner product space
of dimension `n`, then its Kelvin transform is a symbol of order `2 - n` at infinity. -/
theorem isSymbolAtInfinity_kelvinTransform {k : ℕ} {h : E → F} (hh : ContDiffAt ℝ k h 0) :
    IsSymbolAtInfinity k (2 - finrank ℝ E : ℝ) (kelvinTransform h) := by
  simpa only [← kelvinTransform_apply] using
    isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero hh (2 - finrank ℝ E) 1

/-- **Leading term of the Kelvin transform.** If `h` is smooth at the origin of a real inner product
space of dimension `n`, then its Kelvin transform is equal to `‖x‖ ^ (2 - n) • h 0` up to a symbol
of order `1 - n` at infinity. -/
theorem isSymbolAtInfinity_kelvinTransform_sub {k : ℕ} {h : E → F}
    (hh : ContDiffAt ℝ (max k 1 : ℕ) h 0) :
    IsSymbolAtInfinity k (1 - finrank ℝ E : ℝ) fun x ↦
      kelvinTransform h x - ‖x‖ ^ (2 - finrank ℝ E : ℝ) • h 0 := by
  have key := isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero_sub hh (2 - finrank ℝ E) 1
  rw [show (2 - finrank ℝ E - 1 : ℝ) = 1 - finrank ℝ E by ring] at key
  simpa only [← kelvinTransform_apply] using key

end TauCeti
