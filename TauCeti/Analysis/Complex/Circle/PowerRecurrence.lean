/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Simultaneous recurrence of complex phases

Arbitrarily large common powers of a finite family of complex numbers have their
phases in a prescribed sector around the positive real axis. This is recurrence at
one for the tuple of phases in a compact product of circles.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti

/-- For every finite family of complex numbers and every `c < 1`, arbitrarily large
exponents bring the real part of every power to at least `c` times its modulus. -/
theorem frequently_mul_norm_pow_le_re_pow {ι : Type*} [Finite ι] (z : ι → ℂ) {c : ℝ}
    (hc : c < 1) : ∃ᶠ n : ℕ in atTop, ∀ i, c * ‖z i‖ ^ n ≤ (z i ^ n).re := by
  let u (i : ι) := Circle.exp (z i).arg
  have hU : ∀ᶠ v : ι → Circle in 𝓝 1, ∀ i, c < (v i : ℂ).re := by
    refine eventually_all.2 fun i ↦ ?_
    have hcont : Continuous fun v : ι → Circle ↦ (v i : ℂ).re := by fun_prop
    exact hcont.continuousAt.tendsto.eventually_const_lt (by simpa using hc)
  refine ((mapClusterPt_one_atTop_pow u).frequently hU).mono fun n hn i ↦ ?_
  have hi : c ≤ ((u i : ℂ) ^ n).re := by simpa using (hn i).le
  have hpolar : (‖z i‖ : ℂ) * (u i : ℂ) = z i := by
    simpa only [u, Circle.coe_exp] using norm_mul_exp_arg_mul_I (z i)
  calc
    _ ≤ ‖z i‖ ^ n * ((u i : ℂ) ^ n).re := by rw [mul_comm c]; gcongr
    _ = _ := by rw [← re_ofReal_mul, ofReal_pow, ← mul_pow, hpolar]

end TauCeti
