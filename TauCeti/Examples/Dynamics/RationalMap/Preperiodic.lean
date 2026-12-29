/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.Preperiodic
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Checks for the canonical height and preperiodic points of rational maps

Here `F` is a field algebraic over `ℚ`, such as an algebraic closure of `ℚ`.

* The preperiodic points `[x : 1]` of the squaring map are those with `x = 0` or `x` a root of
  unity (`TauCeti.Examples.RationalMap.isPreperiodicPt_ofPolynomial_X_sq_mk_iff`), as Kronecker's
  theorem predicts.
* The canonical height of `z ↦ z²` at `[2 : 1]` is `log 2`
  (`TauCeti.Examples.RationalMap.canonicalHeight_ofPolynomial_X_sq_mk_two`).
* The point `[-2 : 1]` is preperiodic for `z ↦ z² - 2`, so its canonical height is zero, although
  its height is `log 2` (`TauCeti.Examples.RationalMap.canonicalHeight_ofPolynomial_X_sq_sub_two`):
  the canonical height is not the Weil height in general.
* Over `ℚ` the absolute and the relative canonical heights agree.
-/

open Polynomial NumberField
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.RationalMap

open TauCeti.RationalMap

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

/-- The point `[x : 1]` is preperiodic for the squaring map if and only if `x` is zero or a root of
unity. -/
theorem isPreperiodicPt_ofPolynomial_X_sq_mk_iff (x : F) :
    Function.IsPreperiodicPt (toEnd (ofPolynomial (X ^ 2 : F[X])))
      (Projectivization.mk F ![x, 1] (by simp)) ↔ x = 0 ∨ IsOfFinOrder x := by
  rw [← canonicalHeight_eq_zero_iff (by simp [degree_ofPolynomial]),
    canonicalHeight_ofPolynomial_X_pow, Projectivization.normalizedHeight_rat_mk_one,
    absLogHeight₁_eq_zero_iff (Algebra.IsAlgebraic.isAlgebraic x).isIntegral]

/-- The canonical height of `z ↦ z²` at `[2 : 1]` is `log 2`. -/
theorem canonicalHeight_ofPolynomial_X_sq_mk_two :
    (ofPolynomial (X ^ 2 : F[X])).canonicalHeight (Projectivization.mk F ![2, 1] (by simp)) =
      Real.log 2 := by
  rw [canonicalHeight_ofPolynomial_X_pow, Projectivization.normalizedHeight_rat_mk_one]
  exact absLogHeight₁_ofNat 2

/-- The point `[-2 : 1]` has canonical height zero for `z ↦ z² - 2`, being mapped to the fixed point
`[2 : 1]`, while its absolute logarithmic height is `log 2`. -/
theorem canonicalHeight_ofPolynomial_X_sq_sub_two :
    (ofPolynomial (X ^ 2 - C 2 : F[X])).canonicalHeight
        (Projectivization.mk F ![-2, 1] (by simp)) = 0 ∧
      (Projectivization.mk F ![-2, 1] (by simp)).normalizedHeight ℚ = Real.log 2 := by
  let f : RationalMap F := ofPolynomial (X ^ 2 - C 2)
  have hstep : toEnd f (Projectivization.mk F ![-2, 1] (by simp)) =
      Projectivization.mk F ![2, 1] (by simp) :=
    (toEnd_ofPolynomial_mk _ _).trans (by congr 2; norm_num)
  have hfix : toEnd f (Projectivization.mk F ![2, 1] (by simp)) =
      Projectivization.mk F ![2, 1] (by simp) :=
    (toEnd_ofPolynomial_mk _ _).trans (by congr 2; norm_num)
  constructor
  · refine (canonicalHeight_eq_zero_iff
      (by rw [degree_ofPolynomial, natDegree_X_pow_sub_C])).mpr
      (Function.isPreperiodicPt_iff_exists_iterate_add_eq.mpr ⟨1, 1, one_pos, ?_⟩)
    exact (congrArg (toEnd f) hstep).trans (hfix.trans hstep.symm)
  · rw [Projectivization.normalizedHeight_rat_mk_one, absLogHeight₁_neg]
    exact absLogHeight₁_ofNat 2

/-- Over `ℚ` the absolute and the relative canonical heights agree. -/
example (f : RationalMap ℚ) :
    f.canonicalHeight = f.relCanonicalHeight :=
  funext fun P ↦ by simp [canonicalHeight_eq_div]

end TauCeti.Examples.RationalMap
