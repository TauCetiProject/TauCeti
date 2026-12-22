/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import Mathlib.Algebra.Polynomial.Bivariate
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Evaluation of a bivariate polynomial in meromorphic functions

At a point where two meromorphic functions on a connected Riemann surface take finite values,
evaluation commutes with substitution into a bivariate polynomial over a commutative semiring
acting on `ℂ`.

## Provenance

Xiangmiao Yin's [`evalJLevelHol_apply`](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/ModularFunctionField.lean#L55-L62)
evaluates a polynomial at the pair of holomorphic functions `j` and `levelJ`.
Here evaluation on the holomorphic subalgebra gives the formula for any pair of meromorphic
functions finite at the point.
-/

public noncomputable section

open Polynomial
open scoped Manifold Polynomial.Bivariate

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  [ConnectedSpace S]

/-- If both meromorphic functions take finite values at a point, evaluating a bivariate
polynomial at those functions gives the polynomial in the two values there. The coefficient
ring acts through the complex constants. -/
theorem aevalAeval_apply_of_eq_coe {R : Type*} [CommSemiring R] [Algebra R ℂ]
    [Algebra R (MeromorphicFunction S)] [IsScalarTower R ℂ (MeromorphicFunction S)]
    {f g : MeromorphicFunction S} {t : S}
    {x y : ℂ} (hf : f t = x) (hg : g t = y) (p : R[X][Y]) :
    aevalAeval f g p t = (aevalAeval x y p : ℂ) := by
  let A := holomorphicSubalgebra ({t} : Set S)
  let F : A := ⟨f, by simp [A, mem_holomorphicSubalgebra, hf]⟩
  let G : A := ⟨g, by simp [A, mem_holomorphicSubalgebra, hg]⟩
  let e := (evalFiniteOn (Set.mem_singleton t)).restrictScalars R
  let v := aevalAeval F G p
  have hv : (v : MeromorphicFunction S) t = (e v : ℂ) := by
    rw [AlgHom.restrictScalars_apply, evalFiniteOn_apply, coe_finitePart
      ((mem_holomorphicSubalgebra.mp v.property) t (Set.mem_singleton t))]
  have h : aevalAeval f g p = (v : MeromorphicFunction S) := by
    simpa only [AlgHom.restrictScalars_apply, Subalgebra.val_apply, F, G, v] using
      aevalAeval_algHom_apply (A.val.restrictScalars R) F G p
  rw [h, hv, ← aevalAeval_algHom_apply e F G p]
  simp only [e, AlgHom.restrictScalars_apply, evalFiniteOn_apply, F, G,
    finitePart_of_eq_coe hf, finitePart_of_eq_coe hg]

end TauCeti.RiemannSurface.MeromorphicFunction
