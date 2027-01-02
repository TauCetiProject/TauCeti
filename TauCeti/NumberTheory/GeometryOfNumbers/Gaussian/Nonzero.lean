/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Mass
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Gaussian mass away from the origin

If the open ball of radius `√n` contains only the zero lattice vector, the Gaussian
tail estimate bounds the total mass away from zero without a lattice-dependent factor.
This is the explicit bound from the argument of Oded Regev, *Transference Theorems*,
Lecture 11, Corollary 8. The identification of the tail with the nonzero mass also
applies at other radii in the covering argument.
-/

public section

open Module Real

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E]

/-- If the origin is the only lattice vector in the open ball of positive radius `r`,
the Gaussian mass off the origin is exactly the tail starting at `r`. -/
theorem tsum_gaussian_ne_zero_eq_tsum_outside (L : Submodule ℤ E) {r : ℝ} (hr : 0 < r)
    (hshort : ∀ x ∈ L, x ≠ 0 → r ≤ ‖x‖) :
    (∑' x : {x : L // x ≠ 0}, exp (-π * ‖(x.val : E)‖ ^ 2)) =
      ∑' x : {x : L // r ≤ ‖(0 : E) + (x : E)‖}, exp (-π * ‖0 + (x.val : E)‖ ^ 2) := by
  have hindex (x : L) : r ≤ ‖(0 : E) + (x : E)‖ ↔ x ≠ 0 := by
    rw [zero_add]
    refine ⟨?_, fun hx ↦ hshort x x.property (Subtype.coe_ne_coe.mpr hx)⟩
    rintro hx rfl
    exact hr.not_ge (by simpa using hx)
  simpa only [Equiv.subtypeEquivRight_apply, Subtype.coe_mk, zero_add] using
    ((Equiv.subtypeEquivRight hindex).tsum_eq
      (fun x ↦ exp (-π * ‖(x.val : E)‖ ^ 2))).symm

/-- **Regev's nonzero mass bound.** In positive dimension `n`, if all nonzero lattice
vectors have norm at least `√n`, their unit-scale Gaussian mass is at most
`c ^ n / (1 - c ^ n)`, where `c = 2 exp(-3π/4) < 1/4`. -/
theorem tsum_gaussian_ne_zero_le_div [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 0 < finrank ℝ E)
    (hshort : ∀ x ∈ L, x ≠ 0 → √(finrank ℝ E : ℝ) ≤ ‖x‖) :
    (∑' x : {x : L // x ≠ 0}, exp (-π * ‖(x.val : E)‖ ^ 2)) ≤
      (2 * exp (-3 * π / 4)) ^ finrank ℝ E / (1 - (2 * exp (-3 * π / 4)) ^ finrank ℝ E) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hn
  have htail := tsum_gaussian_outside_sqrt_finrank_le L 0
  simp only [← tsum_gaussian_ne_zero_eq_tsum_outside L
    (sqrt_pos.2 (Nat.cast_pos.2 hn)) hshort, gaussianSum_zero_eq_one_add_tsum_ne_zero L
    one_ne_zero, one_pow, div_one] at htail
  have hc := TauCeti.two_mul_exp_neg_three_pi_div_four_lt_one_div_four
  have hp := pow_lt_one₀ (by positivity : 0 ≤ 2 * exp (-3 * π / 4))
    (hc.trans (by norm_num : (1 : ℝ) / 4 < 1)) hn.ne'
  rw [le_div_iff₀ (sub_pos.mpr hp)]
  linarith only [htail]

end ZLattice
