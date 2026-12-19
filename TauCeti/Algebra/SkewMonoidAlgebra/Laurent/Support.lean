/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Support

/-!
# Support bounds and integer-indexed monomial coefficients for skew Laurent operators

This file provides integer-indexed monomial multiplication coefficient formulas
(`SkewMonoidAlgebra.coeff_single_mul_ofAdd` and `SkewMonoidAlgebra.coeff_mul_single_ofAdd`) and
a product support bound (`SkewMonoidAlgebra.coeff_mul_eq_zero_outside`) for skew Laurent operators.
-/

public section

open Multiplicative

namespace SkewMonoidAlgebra

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The integer-indexed coefficient of a left monomial product `single a c * P`. -/
theorem coeff_single_mul_ofAdd (a : Multiplicative ℤ) (c : R)
    (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (i : ℤ) :
    (single a c * P).coeff (ofAdd i) = c * (a • P.coeff (ofAdd (i - a.toAdd))) := by
  rw [coeff_single_mul, inv_mul_eq_div, ofAdd_sub, ofAdd_toAdd]

/-- The integer-indexed coefficient of a right monomial product `P * single a c`. -/
theorem coeff_mul_single_ofAdd (P : SkewMonoidAlgebra R (Multiplicative ℤ))
    (a : Multiplicative ℤ) (c : R) (i : ℤ) :
    (P * single a c).coeff (ofAdd i) =
      P.coeff (ofAdd (i - a.toAdd)) * (ofAdd (i - a.toAdd) • c) := by
  rw [coeff_mul_single, ← div_eq_mul_inv, ofAdd_sub, ofAdd_toAdd]

/-- If `f` vanishes outside `[a₁, b₁]` and `g` vanishes outside `[a₂, b₂]`, then `f * g`
vanishes outside `[a₁ + a₂, b₁ + b₂]`. -/
theorem coeff_mul_eq_zero_outside
    {f g : SkewMonoidAlgebra R (Multiplicative ℤ)} {a₁ b₁ a₂ b₂ : ℤ}
    (hf : ∀ i : ℤ, i < a₁ ∨ b₁ < i → f.coeff (ofAdd i) = 0)
    (hg : ∀ i : ℤ, i < a₂ ∨ b₂ < i → g.coeff (ofAdd i) = 0)
    {i : ℤ} (hi : i < a₁ + a₂ ∨ b₁ + b₂ < i) : (f * g).coeff (ofAdd i) = 0 := by
  classical
  by_contra h0
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.mp (support_mul f g (mem_support_iff.mpr h0))
  have hx' : a₁ ≤ x.toAdd ∧ x.toAdd ≤ b₁ :=
    by_contra fun h ↦ mem_support_iff.mp hx (hf x.toAdd (by omega))
  have hy' : a₂ ≤ y.toAdd ∧ y.toAdd ≤ b₂ :=
    by_contra fun h ↦ mem_support_iff.mp hy (hg y.toAdd (by omega))
  have hsum : x.toAdd + y.toAdd = i := by
    simpa [toAdd_mul] using congrArg toAdd hxy
  omega

end SkewMonoidAlgebra
