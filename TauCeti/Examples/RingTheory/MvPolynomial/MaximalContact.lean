/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.MaximalContact
import Mathlib.Tactic.Ring

/-!
# Maximal contact for the cusp

These examples follow the marked cusp `(y² - x³, 2)` in the affine plane over `ℚ`, with
`x = X 0` and `y = X 1`, through the blowup of the origin:

* the second derivative along `y` is the unit `2`, and the contact hypersurface `z = 2y` has
  order one at the origin;
* in the chart `y = xv` of `x` the controlled transform is `v² - x`, and the transformed contact
  equation `2v` satisfies `x · 2v = z(x, xv)`;
* in the chart `x = yu` of `y` the controlled transform is `1 - u³y`, which does not vanish at
  the origin, so the origin of that chart leaves the cosupport.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Example 4.16, p. 245.
-/

public section

open MvPolynomial TauCeti

namespace TauCeti.Examples.MaximalContact

/-- The cusp `y² - x³`. -/
noncomputable abbrev cusp : MvPolynomial (Fin 2) ℚ := X 1 ^ 2 - X 0 ^ 3

theorem two_le_orderAt_cusp : ((1 + 1 : ℕ) : ℕ∞) ≤ cusp.orderAt 0 := by
  rw [le_orderAt_iff_eval_foldl_pderiv]
  rintro (_ | ⟨i, _ | ⟨j, l⟩⟩) hl
  · simp
  · fin_cases i <;> simp [pderiv_X]
  · simp at hl

theorem eval_iterate_pderiv_cusp : eval 0 ((pderiv 1)^[1 + 1] cusp) = 2 := by
  simp [pderiv_X, map_ofNat]

/-- The contact hypersurface `z = 2y` of the cusp has order one at the origin. -/
example : ((pderiv 1)^[1] cusp).orderAt 0 = 1 :=
  orderAt_iterate_pderiv_eq_one two_le_orderAt_cusp (by rw [eval_iterate_pderiv_cusp]; norm_num)

theorem coordinateBlowupSubst_cusp :
    coordinateBlowupSubst {0, 1} 0 cusp = X 0 ^ (1 + 1) * (X 1 ^ 2 - X 0) := by
  simp only [map_sub, map_pow, coordinateBlowupSubst_X_pivot,
    coordinateBlowupSubst_X_of_mem {0, 1} 0 (by simp : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)))
      (by decide)]
  ring

/-- In the chart of `x`, the transformed contact equation `2v` of the controlled transform
`v² - x` is the controlled transform of `z = 2y`. -/
example : X 0 ^ (1 + 1 - 1) * (pderiv 1)^[1] (X 1 ^ 2 - X 0 : MvPolynomial (Fin 2) ℚ) =
    coordinateBlowupSubst {0, 1} 0 ((pderiv 1)^[1] cusp) :=
  pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq (by simp) (by decide)
    coordinateBlowupSubst_cusp (by norm_num)

theorem coordinateBlowupSubst_pivot_cusp :
    coordinateBlowupSubst {0, 1} 1 cusp = X 1 ^ (1 + 1) * (1 - X 0 ^ 3 * X 1) := by
  simp only [map_sub, map_pow, coordinateBlowupSubst_X_pivot,
    coordinateBlowupSubst_X_of_mem {0, 1} 1 (by simp : (0 : Fin 2) ∈ ({0, 1} : Set (Fin 2)))
      (by decide)]
  ring

/-- In the chart of `y`, the controlled transform `1 - u³y` does not vanish at the origin. -/
example : (1 - X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℚ).orderAt 0 = 0 :=
  orderAt_eq_zero_of_coordinateBlowupSubst_self_eq (by simp) coordinateBlowupSubst_pivot_cusp
    (by simp) (by rw [eval_iterate_pderiv_cusp]; norm_num)

end TauCeti.Examples.MaximalContact
