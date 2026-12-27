/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concave functions with reciprocal symmetry

Reciprocal symmetry `w t = t ^ p * w t⁻¹` just to the left of `1` determines the left
derivative at `1` from the right derivative. Their sum is `p * w 1`. For a function
concave on a set containing `a < 1` and a neighborhood of `1`, both derivatives exist
and are bounded above by `slope w 1 a`. Thus `p * w 1 ≤ 2 * slope w 1 a`, even at a corner.

This is the secant estimate used in the scalar lower bound for martingale transform
constants. The power-difference consequence is in
`TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Basic`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 337–343.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. 12 (1984), §§14–15.
-/

public section

open Set Filter
open scoped Topology

/-- Under reciprocal symmetry to the left of one, a right derivative `D` at one gives a
left derivative `p * w 1 - D` there. No concavity or sign restriction on `p` is needed. -/
theorem HasDerivWithinAt.Iio_of_reciprocal {w : ℝ → ℝ} {D p : ℝ}
    (hw : HasDerivWithinAt w D (Ioi 1) 1) (hs : ∀ᶠ t in 𝓝[<] 1, w t = t ^ p * w t⁻¹) :
    HasDerivWithinAt w (p * w 1 - D) (Iio 1) 1 := by
  -- Inversion takes the positive part of the left neighborhood into the right one.
  have hi : HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-1) (Ioo 0 1) 1 := by
    simpa using hasDerivWithinAt_inv (one_ne_zero : (1 : ℝ) ≠ 0) (Ioo 0 1)
  have hc := hw.comp_of_eq 1 hi (fun _ ht ↦ (one_lt_inv₀ ht.1).2 ht.2) (inv_one.symm)
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := p) (x := 1) (Or.inl one_ne_zero)
  have h := hp.hasDerivWithinAt.fun_mul (hc.mono_of_mem_nhdsWithin (Ioo_mem_nhdsLT zero_lt_one))
  simp only [Function.comp_apply, inv_one, Real.one_rpow, one_mul, mul_neg_one,
    ← sub_eq_add_neg] at h
  exact h.congr_of_eventuallyEq hs (by simp)

namespace ConcaveOn

/-- If `w` is concave on `s`, `a ∈ s` with `a < 1`, and `1 ∈ interior s`, reciprocal
symmetry eventually to the left of `1` gives `p * w 1 ≤ 2 * slope w 1 a`.
The exponent is arbitrary, and differentiability of `w` is not required. -/
theorem mul_le_two_mul_slope_of_reciprocal {w : ℝ → ℝ} {s : Set ℝ} {p a : ℝ}
    (hw : ConcaveOn ℝ s w) (ha_mem : a ∈ s) (h1 : 1 ∈ interior s)
    (hs : ∀ᶠ t in 𝓝[<] 1, w t = t ^ p * w t⁻¹) (ha : a < 1) :
    p * w 1 ≤ 2 * slope w 1 a := by
  have hr := (hw.neg.hasDerivWithinAt_rightDeriv_of_mem_interior h1).neg
  simp only [derivWithin.neg, neg_neg] at hr
  have hl := hr.Iio_of_reciprocal hs
  have heq := hl.derivWithin (uniqueDiffWithinAt_Iio 1)
  have hord := hw.neg.leftDeriv_le_rightDeriv_of_mem_interior h1
  simp only [derivWithin.neg, neg_le_neg_iff] at hord
  have hsec := hw.le_slope_of_hasDerivWithinAt_Iio ha_mem (interior_subset h1) ha hl
  rw [slope_comm] at hsec
  linarith

end ConcaveOn
