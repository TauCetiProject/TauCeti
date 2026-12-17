/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.GroupTheory.SpecificGroups.Affine.AxB

/-!
# The exponential action of the positive affine group

The operators `R_λ(a,b) f(x) = exp(λ b x) • f(a x)` form a representation on functions on
the line with values in any space with a unital multiplicative action of `ℂ`. The cases `b = 0`
and `λ = 0` reduce to dilation, which acts diagonally under the Mellin transform.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, §3.4.1, pp. 128–129.
* The action follows the conventions of B. Braams, lean-SFVK,
  <https://github.com/bjbraams/lean-SFVK>, `SFVK/AffineHeisenberg/Affine.lean`.
-/

public section

noncomputable section

open Complex

namespace TauCeti.AxB

variable {E : Type*}

/-- Vilenkin–Klimyk's operator `R_λ(a,b)` on functions on the line. -/
def affineAction [SMul ℂ E] (lam : ℂ) (g : AxB) (f : ℝ → E) (x : ℝ) : E :=
  exp (lam * g.b * x) • f (g.a * x)

/-- Evaluation of the affine operator at a point. -/
@[simp]
theorem affineAction_apply [SMul ℂ E] (lam : ℂ) (g : AxB) (f : ℝ → E) (x : ℝ) :
    affineAction lam g f x = exp (lam * g.b * x) • f (g.a * x) := (rfl)

/-- The identity acts trivially. -/
@[simp]
theorem affineAction_one [MulAction ℂ E] (lam : ℂ) (f : ℝ → E) : affineAction lam 1 f = f := by
  funext x
  simp

/-- The operators respect the affine product `(a,b)(a',b') = (aa',ab'+b)`. -/
theorem affineAction_mul [SemigroupAction ℂ E] (lam : ℂ) (g h : AxB) (f : ℝ → E) :
    affineAction lam (g * h) f = affineAction lam g (affineAction lam h f) := by
  funext x
  simp only [affineAction_apply, mul_b, mul_a, ofReal_add, ofReal_mul, ← mul_smul, ← exp_add]
  congr 2 <;> ring

/-- With zero translation the action is pure dilation. -/
@[simp]
theorem affineAction_mk_zero [MulAction ℂ E] (lam : ℂ) (a : ℝ) (ha : 0 < a) (f : ℝ → E) :
    affineAction lam (mk a 0 ha) f = fun x ↦ f (a * x) := by
  funext x
  simp

/-- At parameter zero only the dilation acts. -/
@[simp]
theorem affineAction_zero [MulAction ℂ E] (g : AxB) (f : ℝ → E) :
    affineAction 0 g f = fun x ↦ f (g.a * x) := by
  funext x
  simp

end TauCeti.AxB
