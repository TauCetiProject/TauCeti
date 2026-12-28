/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.BivariatePolynomial
public import TauCeti.Algebra.Polynomial.Bivariate.Specialization
public import TauCeti.FieldTheory.RatFunc.Polynomial.Relation

/-!
# Algebraic values of meromorphic functions

Let `k` be a subfield of `ℂ`, and let `f` be algebraic over `k(g)` in the meromorphic function
field of a connected Riemann surface. At any point where
both functions are finite, algebraicity of the value of `g` over `k` implies algebraicity of
the value of `f` over `k`.

The polynomial relation is made primitive before specialization. Thus the conclusion also
holds at zeros of denominators of its original coefficients; excluding those points would
lose precisely the special values for which the result is useful.
-/

public noncomputable section

open Polynomial OnePoint
open scoped IntermediateField Polynomial.Bivariate Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X]

/-- A primitive relation between two meromorphic functions specializes to an algebraic
relation between their finite values when the value of the inner variable is algebraic. -/
theorem isAlgebraic_of_isPrimitive_aevalAeval_eq_zero {k : Subfield ℂ}
    {f g : MeromorphicFunction X} {P : k[X][Y]} (hP : P.IsPrimitive)
    (hrel : aevalAeval g f P = 0) {x : X} {z w : ℂ}
    (hfx : f x = z) (hgx : g x = w) (hw : IsAlgebraic k w) : IsAlgebraic k z := by
  have hval : aevalAeval w z P = 0 := by
    have h := aevalAeval_apply_of_eq_coe hgx hfx P
    rw [hrel, coe_zero] at h
    exact OnePoint.coe_injective h.symm
  exact hP.isAlgebraic_of_aevalAeval_eq_zero hval hw

/-- A finite value of a function algebraic over `k(g)` is algebraic over `k` whenever the
finite value of `g` is algebraic over `k`. -/
theorem isAlgebraic_of_isAlgebraic_adjoin {k : Subfield ℂ}
    {f g : MeromorphicFunction X} (hf : IsAlgebraic k⟮g⟯ f) {x : X} {z w : ℂ}
    (hfx : f x = z) (hgx : g x = w) (hw : IsAlgebraic k w) : IsAlgebraic k z := by
  obtain ⟨P, hP, hrel⟩ := hf.exists_isPrimitive_aevalAeval_eq_zero
  exact isAlgebraic_of_isPrimitive_aevalAeval_eq_zero hP hrel hfx hgx hw

end TauCeti.RiemannSurface.MeromorphicFunction
