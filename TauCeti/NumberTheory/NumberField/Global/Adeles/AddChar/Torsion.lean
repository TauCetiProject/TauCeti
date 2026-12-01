/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex

/-!
# Torsion values of the finite adelic character

The standard finite adelic character takes values in roots of unity: a positive integer
multiple of any finite adele lies in the integral adeles, on which the character is trivial.
Thus its phases remain units at every valuation, even after changing the embedding.
-/

public section

open NumberField NumberField.FiniteAdeleRing
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

/-- The value of the standard additive character at a finite adele is a root of unity. -/
theorem isOfFinOrder_finiteAdeleAddChar {K : Type*} [Field K] [NumberField K] (a : 𝔸ᶠ[K]) :
    IsOfFinOrder (finiteAdeleAddChar K a) := by
  obtain ⟨m, hm, ha⟩ := exists_natCast_mul_mem_integralAdeles a
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  exact finiteAdeleAddChar_apply_of_mem_integralAdeles ha

/-- The finite adelic phase has value one under any multiplicative valuation of `ℂ`. -/
@[simp↓] theorem valuation_finiteAdeleAddChar {K Γ₀ : Type*} [Field K] [NumberField K]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation ℂ Γ₀) (a : 𝔸ᶠ[K]) :
    v (finiteAdeleAddChar K a : ℂ) = 1 := by
  obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_finiteAdeleAddChar a).exists_pow_eq_one
  have h := congrArg (fun z : Circle ↦ v (z : ℂ)) hpow
  simp only [Circle.coe_pow, Circle.coe_one, map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hm.ne').mp h

end TauCeti.GlobalNumberFields
