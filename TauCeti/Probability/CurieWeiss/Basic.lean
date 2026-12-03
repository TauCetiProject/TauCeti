/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Curie–Weiss free energy

The zero-field free energy `TauCeti.CurieWeiss.freeEnergy` combines a quadratic
interaction term with `Real.binEntropy`. We prove its symmetry under magnetization
reversal and compute its values at `0` and `1`; the value at `-1` follows by symmetry.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete
  Mathematical Introduction*, Cambridge University Press, 2017, p. 61.
-/

public section

namespace TauCeti.CurieWeiss

/-- The zero-field Curie–Weiss free energy at inverse temperature `β` and magnetization `m`,
as in Friedli and Velenik, Eq. (2.5), p. 61. This is the physical free energy for
`m ∈ [-1, 1]`; outside this interval, `Real.binEntropy` takes junk values, and
statements about the physics restrict `m` to `[-1, 1]`. -/
noncomputable def freeEnergy (β m : ℝ) : ℝ :=
  -β * m ^ 2 / 2 - Real.binEntropy ((1 + m) / 2)

/-- The free energy is the quadratic interaction term minus the binary entropy at `(1 + m) / 2`. -/
theorem freeEnergy_def (β m : ℝ) :
    freeEnergy β m = -β * m ^ 2 / 2 - Real.binEntropy ((1 + m) / 2) := by
  rw [freeEnergy]

/-- The free energy is unchanged when the magnetization `m` is reversed. -/
@[simp] theorem freeEnergy_neg (β m : ℝ) : freeEnergy β (-m) = freeEnergy β m := by
  have h : (1 + -m) / 2 = 1 - (1 + m) / 2 := by ring
  simp only [freeEnergy_def, h, neg_sq, Real.binEntropy_one_sub]

/-- At zero magnetization the free energy is `-Real.log 2`, independently of `β`. -/
@[simp] theorem freeEnergy_zero (β : ℝ) : freeEnergy β 0 = -Real.log 2 := by
  have h : (1 + 0 : ℝ) / 2 = 2⁻¹ := by rw [add_zero, one_div]
  rw [freeEnergy_def, h, Real.binEntropy_two_inv]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, zero_sub]

/-- At magnetization `1` the entropy term vanishes, leaving `-β / 2`. -/
@[simp] theorem freeEnergy_one (β : ℝ) : freeEnergy β 1 = -β / 2 := by
  have h : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  simp only [freeEnergy_def, h, Real.binEntropy_one, one_pow, mul_one, sub_zero]

end TauCeti.CurieWeiss
