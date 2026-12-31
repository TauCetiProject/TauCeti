/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.RatFunc.Basic

/-!
# The monodromy polynomial

For a polynomial `f` over an integral domain `L`, `Polynomial.monodromyPoly f` is the polynomial
`f(Y) - t` over `L(t)`. We compute its degree, derivative and values and characterize its roots.

The definition is adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/Composition/Monodromy.lean`.
-/

public section

namespace Polynomial

variable {L : Type*} [CommRing L] [IsDomain L]

/-- The polynomial `f(Y) - t` over the field `L(t)` of rational functions. For `f' ≠ 0` its Galois
group, acting on its roots, is the **monodromy group** of `f`. For constant `f` it is a nonzero
constant. -/
noncomputable def monodromyPoly (f : L[X]) : (RatFunc L)[X] :=
  f.map (algebraMap L (RatFunc L)) - C RatFunc.X

theorem monodromyPoly_def (f : L[X]) :
    monodromyPoly f = f.map (algebraMap L (RatFunc L)) - C RatFunc.X :=
  (rfl)

@[simp]
theorem natDegree_monodromyPoly (f : L[X]) : (monodromyPoly f).natDegree = f.natDegree := by
  rw [monodromyPoly_def, natDegree_sub_C, RatFunc.algebraMap_eq_C,
    natDegree_map_eq_of_injective RatFunc.C_injective]

@[simp]
theorem derivative_monodromyPoly (f : L[X]) :
    derivative (monodromyPoly f) = (derivative f).map (algebraMap L (RatFunc L)) := by
  rw [monodromyPoly_def, derivative_sub, derivative_C, sub_zero, derivative_map]

section Algebra

variable {A : Type*} [Ring A] [Algebra L A] [Algebra (RatFunc L) A]
  [IsScalarTower L (RatFunc L) A]

/-- The value of `f(Y) - t` at `y` is `f(y) - t`. -/
@[simp]
theorem aeval_monodromyPoly (f : L[X]) (y : A) :
    aeval y (monodromyPoly f) = aeval y f - algebraMap (RatFunc L) A RatFunc.X := by
  rw [monodromyPoly_def, map_sub, aeval_map_algebraMap, aeval_C]

end Algebra

/-- The polynomial `f(Y) - t` is nonzero even for constant `f`. -/
@[simp]
theorem monodromyPoly_ne_zero (f : L[X]) : monodromyPoly f ≠ 0 := by
  intro h
  have hc := congrArg (fun p : (RatFunc L)[X] ↦ p.coeff 0) h
  simp only [monodromyPoly_def, coeff_sub, coeff_map, coeff_C_zero, coeff_zero,
    RatFunc.algebraMap_eq_C, sub_eq_zero] at hc
  exact TauCeti.RatFunc.X_sub_C_ne_zero _ (sub_eq_zero.mpr hc.symm)

/-- The roots of `f(Y) - t` are exactly the solutions of `f(x) = t`. -/
@[simp]
theorem mem_rootSet_monodromyPoly {E : Type*} [CommRing E] [IsDomain E] [Algebra L E]
    [Algebra (RatFunc L) E] [IsScalarTower L (RatFunc L) E] {f : L[X]} {x : E} :
    x ∈ (monodromyPoly f).rootSet E ↔ aeval x f = algebraMap (RatFunc L) E RatFunc.X := by
  rw [mem_rootSet_of_ne (monodromyPoly_ne_zero f), aeval_monodromyPoly, sub_eq_zero]

end Polynomial
