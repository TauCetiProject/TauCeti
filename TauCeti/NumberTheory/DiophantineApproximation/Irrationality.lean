/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Rat.Lemmas
import TauCeti.Data.Rat.Cast.Order

/-!
# Irrationality from small integer linear forms

For a rational number `r`, every nonzero value of `x - r y` at integer arguments has absolute
value at least `1 / r.den`. Thus arbitrarily small nonzero errors certify irrationality.
The same separation bound forces simultaneous approximations to a finite family of rationals
to be exact once all the errors are sufficiently small.

## References

* J.-H. Evertse, *Diophantine Approximation* (2019), Chapter 1, Lemma 1.9, p. 6.
-/

public section

open Filter Topology

/-- Every nonzero value of `x - r y` at integer arguments has absolute value at least the
reciprocal of the denominator of the rational number `r`. -/
theorem Rat.inv_den_le_abs_sub_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : ℚ) {x y : ℤ} (h : (x : K) ≠ r * y) :
    (r.den : K)⁻¹ ≤ |(x : K) - r * y| := by
  have hne : (x : ℚ) - r * y ≠ 0 := by
    exact sub_ne_zero.mpr fun he ↦ h (by exact_mod_cast he)
  have hd : ((x : ℚ) - r * y).den ∣ r.den := by
    simpa using Rat.mul_den_dvd r y
  have hle := Nat.le_of_dvd r.den_pos hd
  refine (inv_anti₀ (Nat.cast_pos.mpr (Rat.den_pos _)) (Nat.cast_le.mpr hle)).trans ?_
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast] using
    Rat.inv_den_le_abs (K := K) hne

/-- **Irrationality criterion.** If the errors `|x - α y|` of integer approximations tend to
zero and are frequently nonzero, then `α` is irrational. In particular this applies to
positive denominators with `x / y ≠ α`. -/
theorem TauCeti.irrational_of_tendsto_abs_sub_mul {ι : Type*} {l : Filter ι} {α : ℝ}
    {x y : ι → ℤ} (h : Tendsto (fun i ↦ |(x i : ℝ) - α * y i|) l (𝓝 0))
    (hne : ∃ᶠ i in l, (x i : ℝ) ≠ α * y i) : Irrational α := by
  by_contra hrat
  obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational hrat
  have hpos : 0 < (r.den : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr r.den_pos)
  obtain ⟨i, hi, hlt⟩ := (hne.and_eventually (h.eventually (gt_mem_nhds hpos))).exists
  exact hlt.not_ge (r.inv_den_le_abs_sub_mul hi)
