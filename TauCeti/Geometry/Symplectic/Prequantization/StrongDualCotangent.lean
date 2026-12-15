/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Reflexive
public import TauCeti.Geometry.Symplectic.Prequantization.Operator

/-!
# Position and momentum operators on the linear cotangent space

On the linear cotangent space `V × V*`, with `V* = StrongDual ℝ V`, the canonical symplectic form
`ω((q, α), (q', β)) = β(q) - α(q')` (`TauCeti.strongDualCotangentSmoothForm`) has the Liouville
primitive `λ_(q, α)(δq, δα) = α(δq)`, `ω = -dλ`
(`TauCeti.mextDeriv_cotangentLiouvilleSmoothForm`). This file computes the prequantum operators
`Q_f = iℏ ∇_{X_f} + f` (`TauCeti.SmoothTwoForm.prequantumOperator`) of the exact line `d + iλ/ℏ`
(`TauCeti.exactPrequantumConnection`) on the position and momentum coordinates, for a reflexive
space `V`, where the Hamiltonian vector fields `X_f = (ω♭)⁻¹ df` of these coordinates are the
constant fields `(0, -a)` and `(b, 0)`
(`TauCeti.hamiltonianVectorField_strongDualCotangentSmoothForm`).

* The Liouville form vanishes on vertical vectors, so along them the connection is the ordinary
  derivative, and the position coordinate `a(q)` acts by `Q_{a(q)} = iℏ ∂_{(0, -a)} + a(q)`.
* For `ℏ ≠ 0`, the Liouville term of the connection cancels the function term of the momentum
  coordinate `α(b)`: `Q_{α(b)} = iℏ ∂_{(b, 0)}`.
* The operators satisfy the canonical commutation relation `[Q_{a(q)}, Q_{α(b)}] = -iℏ a(b)` at
  every point near which the section is `C²`: the mixed second derivatives cancel.

## Main declarations

* `TauCeti.prequantumOperator_strongDualCotangentSmoothForm_linear_apply`: the operator of
  `a(q) + α(b)`.
* `TauCeti.prequantumOperator_strongDualCotangentSmoothForm_position_apply`,
  `TauCeti.prequantumOperator_strongDualCotangentSmoothForm_momentum_apply`: the position and
  momentum operators.
* `TauCeti.prequantumOperator_strongDualCotangentSmoothForm_position_momentum_commutator`: the
  canonical commutation relation.

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Example 7.3 and
  Section 9.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992, Section 5.4.
-/

public noncomputable section

open Function NormedSpace
open scoped Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Along a vertical vector, the connection `d + iλ/ℏ` of the Liouville form is the ordinary
derivative. -/
theorem exactPrequantumConnection_cotangentLiouvilleSmoothForm_apply_of_mem_strongDualCotangentFiber
    (ℏ : ℝ)
    (s : V × StrongDual ℝ V → ℂ) {x : V × StrongDual ℝ V}
    {v : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x}
    (hv : v ∈ strongDualCotangentFiber) :
    exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ s x v = fderiv ℝ s x v := by
  rw [exactPrequantumConnection_apply,
    cotangentLiouvilleSmoothForm_apply_of_mem_strongDualCotangentFiber hv, mvfderiv_eq_fderiv_apply]
  simp

variable (hV : Surjective (inclusionInDoubleDual ℝ V))
include hV

/-- **Linear observables.** On a reflexive space and for `ℏ ≠ 0`, the prequantum operator of
`a(q) + α(b)` is `iℏ ∂_{(b, -a)} + a(q)`: the Liouville term cancels the momentum term. -/
theorem prequantumOperator_strongDualCotangentSmoothForm_linear_apply
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (a : StrongDual ℝ V) (b : V)
    (s : V × StrongDual ℝ V → ℂ) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ
        (fun y ↦ a y.1 + y.2 b) s x =
      Complex.I * ℏ * fderiv ℝ s x (b, -a) + a x.1 * s x := by
  rw [SmoothTwoForm.prequantumOperator_def,
    hamiltonianVectorField_strongDualCotangentSmoothForm hV,
    exactPrequantumConnection_apply, cotangentLiouvilleSmoothForm_apply, mvfderiv_eq_fderiv_apply]
  -- Cancel the tangent-space equivalence inside the Liouville form before simplifying the
  -- derivative's tangent vector, to keep both applications well typed.
  simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.apply_symm_apply]
  simp only [fromTangentSpace_symm_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add]
  -- The connection contributes `-α(b) s`, cancelling the momentum part of the observable.
  field_simp
  linear_combination (x.2 b : ℂ) * s x * Complex.I_sq

/-- **The position operator.** On a reflexive space, the prequantum operator of the position
coordinate `a(q)` is `iℏ ∂_{(0, -a)} + a(q)`. -/
@[simp]
theorem prequantumOperator_strongDualCotangentSmoothForm_position_apply (ℏ : ℝ) (a : StrongDual ℝ V)
    (s : V × StrongDual ℝ V → ℂ) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ a y.1) s x =
      Complex.I * ℏ * fderiv ℝ s x (0, -a) + a x.1 * s x := by
  rcases eq_or_ne ℏ 0 with rfl | hℏ
  · rw [SmoothTwoForm.prequantumOperator_def,
      exactPrequantumConnection_cotangentLiouvilleSmoothForm_apply_of_mem_strongDualCotangentFiber
        _ s
        (hamiltonianVectorField_strongDualCotangentSmoothForm_position_mem a x)]
    simp
  · simpa using prequantumOperator_strongDualCotangentSmoothForm_linear_apply hV hℏ a 0 s x

/-- **Momentum acts by differentiation.** On a reflexive space and for `ℏ ≠ 0`, the prequantum
operator of the momentum coordinate `α(b)` is `iℏ ∂_{(b, 0)}`: the Liouville term of the
connection cancels the function term. -/
@[simp]
theorem prequantumOperator_strongDualCotangentSmoothForm_momentum_apply {ℏ : ℝ} (hℏ : ℏ ≠ 0) (b : V)
    (s : V × StrongDual ℝ V → ℂ) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b) s x =
      Complex.I * ℏ * fderiv ℝ s x (b, 0) := by
  simpa using prequantumOperator_strongDualCotangentSmoothForm_linear_apply hV hℏ 0 b s x

/-- **The canonical commutation relation.** On a reflexive space, at a point near which a section
`s` of the exact prequantum line of the Liouville form is `C²`, the prequantum operators of the
position coordinate `a(q)` and the momentum coordinate `α(b)` satisfy
`[Q_{a(q)}, Q_{α(b)}] s = -iℏ a(b) s`. -/
theorem prequantumOperator_strongDualCotangentSmoothForm_position_momentum_commutator
    (ℏ : ℝ) (a : StrongDual ℝ V) (b : V)
    {s : V × StrongDual ℝ V → ℂ} {x : V × StrongDual ℝ V} (hs : ContDiffAt ℝ 2 s x) :
    (strongDualCotangentSmoothForm V).prequantumOperator
          (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ a y.1)
          ((strongDualCotangentSmoothForm V).prequantumOperator
            (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b) s)
          x -
        (strongDualCotangentSmoothForm V).prequantumOperator
          (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b)
          ((strongDualCotangentSmoothForm V).prequantumOperator
            (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ a y.1) s)
          x =
      -(Complex.I * ℏ) * (a b * s x) := by
  rcases eq_or_ne ℏ 0 with rfl | hℏ
  · -- For `ℏ = 0` both operators are multiplication operators, which commute.
    simp only [SmoothTwoForm.prequantumOperator_def, Complex.ofReal_zero, mul_zero, zero_mul,
      zero_add]
    ring
  have hs1 : DifferentiableAt ℝ s x := hs.differentiableAt (by norm_num)
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- The derivatives at `x` of the directional derivatives of `s`, and of the position operator.
  have hD (v : V × StrongDual ℝ V) := hds.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hq : HasFDerivAt (fun y : V × StrongDual ℝ V ↦ (a y.1 : ℂ))
      (Complex.ofRealCLM.comp (a.comp (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V)))) x :=
    (Complex.ofRealCLM.comp (a.comp (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V)))).hasFDerivAt
  have hQ : HasFDerivAt (fun y ↦ Complex.I * ℏ * fderiv ℝ s y (0, -a) + a y.1 * s y) _ x :=
    ((hD (0, -a)).const_mul (Complex.I * ℏ)).add (hq.mul hs1.hasFDerivAt)
  rw [funext (prequantumOperator_strongDualCotangentSmoothForm_momentum_apply hV hℏ b s),
    funext (prequantumOperator_strongDualCotangentSmoothForm_position_apply hV ℏ a s),
    prequantumOperator_strongDualCotangentSmoothForm_position_apply hV,
    prequantumOperator_strongDualCotangentSmoothForm_momentum_apply hV hℏ,
    ((hD (b, 0)).const_mul (Complex.I * ℏ)).fderiv,
    hQ.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, smul_apply, ContinuousLinearMap.flip_apply,
    smul_eq_mul, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    Complex.ofRealCLM_apply]
  -- The mixed second derivatives cancel by symmetry, leaving the term `-iℏ a(b) s`.
  rw [hs.isSymmSndFDerivAt (by simp) (b, 0) (0, -a)]
  ring

end TauCeti
