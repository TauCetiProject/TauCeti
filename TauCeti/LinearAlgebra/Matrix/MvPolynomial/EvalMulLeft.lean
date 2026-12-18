/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft

/-!
# Evaluating matrix polynomials along a continuous family of row substitutions

Let `z : C(X, Φ → Matrix (Fin N) (Fin N) k)` be continuous and `y : Φ → Matrix (Fin N) (Fin n) k`
fixed. Evaluating a polynomial in the variables `x_{τ,a,s}` at `z γ τ * y τ` gives a continuous
function of `γ`; this is a `k`-algebra map from the polynomial ring to `C(X, k)`.

## Main definitions

* `ContinuousMap.evalMulLeft`: the algebra map `F ↦ (γ ↦ F (z γ * y))`.

## Main results

* `ContinuousMap.evalMulLeft_X`: the value on a variable.
* `ContinuousMap.evalMulLeft_apply`: the value at `γ` is that of the row substitution by `z γ`
  (`Matrix.prodMvPolynomialMulLeft`) at `y`.

## References

Adapted from the evaluation map in the proof of `New.mem_uniformClosure_weylRep_coeff` in
`src/Lib/GaloisRep/WeightCongruence.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace ContinuousMap

variable {X k Φ : Type*} [TopologicalSpace X] {N n : ℕ}
  [CommSemiring k] [TopologicalSpace k] [IsTopologicalSemiring k]

/-- Evaluation at `z γ * y`: the `k`-algebra map sending a polynomial `F` in the variables
`x_{τ,a,s}` to the continuous function `γ ↦ F (z γ * y)`, where the variable `x_{τ,a,s}` takes the
value `(z γ τ * y τ) a s`. -/
noncomputable def evalMulLeft (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) :
    MvPolynomial (Σ _ : Φ, Fin N × Fin n) k →ₐ[k] C(X, k) :=
  MvPolynomial.aeval fun p ↦ ⟨fun γ ↦ (z γ p.1 * y p.1) p.2.1 p.2.2,
    ((((continuous_apply p.1).comp z.continuous).matrix_mul continuous_const).matrix_elem _ _)⟩

/-- The value of `z.evalMulLeft y` on a variable. -/
@[simp]
theorem evalMulLeft_X (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (p : Σ _ : Φ, Fin N × Fin n) (γ : X) :
    z.evalMulLeft y (MvPolynomial.X p) γ = (z γ p.1 * y p.1) p.2.1 p.2.2 := by
  rw [evalMulLeft, MvPolynomial.aeval_X, coe_mk]

/-- The value of `z.evalMulLeft y F` at `γ` is the value at `y` of the row substitution of `F` by
the family of matrices `z γ`. -/
theorem evalMulLeft_apply (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (F : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k) (γ : X) :
    z.evalMulLeft y F γ =
      MvPolynomial.eval (fun p ↦ y p.1 p.2.1 p.2.2) (prodMvPolynomialMulLeft (z γ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [evalMulLeft]
  | add F G hF hG => simp [hF, hG]
  | mul_X F p hF => simp [hF, Matrix.mul_apply]

end ContinuousMap
