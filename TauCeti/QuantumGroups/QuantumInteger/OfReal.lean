/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev

/-!
# Real quantum integers over the complex numbers

At a real loop parameter, the complex quantum integer is the cast of the real quantum integer.
In particular, positive real quantum integers become units over ℂ.
-/

public section

namespace TauCeti

/-- Casting a real quantum integer to ℂ gives the quantum integer at the cast parameter. -/
@[simp, norm_cast]
theorem ofReal_qInt (δ : ℝ) (n : ℕ) :
    (qInt ℝ δ n : ℂ) = qInt ℂ (δ : ℂ) n := by
  simpa only [Complex.ofRealHom_eq_coe] using Complex.ofRealHom.map_qInt δ n

/-- A positive real quantum integer is a unit at the corresponding complex loop parameter. -/
theorem isUnit_qInt_ofReal_of_pos {δ : ℝ} {n : ℕ} (h : 0 < qInt ℝ δ n) :
    IsUnit (qInt ℂ (δ : ℂ) n) := by
  rw [← ofReal_qInt]
  exact (Complex.ofReal_ne_zero.mpr h.ne').isUnit

end TauCeti
