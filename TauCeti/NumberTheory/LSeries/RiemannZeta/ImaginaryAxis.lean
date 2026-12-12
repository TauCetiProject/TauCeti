/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Nonvanishing of the Riemann zeta function on the imaginary axis

Every zero of ζ in the closed left half-plane is a negative even integer, so none lies
on its boundary.
-/

public section

open Complex

namespace TauCeti

/-- The Riemann zeta function has no zeros on the imaginary axis. -/
theorem riemannZeta_ne_zero_of_re_eq_zero {s : ℂ} (hs : s.re = 0) : riemannZeta s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hs.le).mp h
  exact (re_neg_two_mul_nat_add_one_lt_zero n).ne ((congrArg re hn).symm.trans hs)

end TauCeti
