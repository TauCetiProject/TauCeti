/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
public import TauCeti.Analysis.InnerProductSpace.Polar.FunctionOfModulus

/-!
# The Shampoo identity: preconditioning by the Gram operators gives the polar factor

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces, with
canonical polar factor `U`. Write `φ(t) = t^(-1/4)` and `ψ(t) = t^(-1/2) = (√t)⁻¹` for `t > 0`,
both extended by `0` to `t ≤ 0`. Then

`φ(A A†) A φ(A† A) = U`, `ψ(A A†) A = U`, `A ψ(A† A) = U`.

The first identity concerns the Shampoo update with accumulation and damping switched off,
as in Bernstein–Newhouse: preconditioning a single gradient `A` on both sides by the inverse
fourth roots of its own two Gram operators `A A†` and `A† A` (with damping `ε = 0`) gives the
polar factor of `A`. The update of Gupta–Koren–Singer, which uses Gram sums accumulated over
steps and damped by `ε I`, does not give `U` in general. No invertibility is assumed: since the
weights vanish at `0`, the right weight `φ(A† A)` annihilates the kernel of `A`, as `U` does,
and the left weight `φ(A A†)` annihilates the orthogonal complement of the range of `A`, as `U†`
does.

All three are instances of one statement (`LinearMap.cfc_comp_comp_cfc_eq_polarFactor`): if
`f t g t = (√t)⁻¹` for every `t > 0`, then `f(A A†) A g(A† A) = U`. The proof moves `f` across
`A` by the intertwining `f(A A†) A = A f(A† A)` (`LinearMap.comp_cfc_adjoint_comp_self`), writes
the functions of `A† A = |A|²` as functions of the modulus `|A|`, and uses `A = U |A|`. This
leaves `U h(|A|)` with `h(s) = s f(s²) g(s²)`, which is `1` at every nonzero singular value `s`,
while `U` vanishes on the kernel of `|A|`.

The general statement is given both with the finite symmetric calculus
`LinearMap.IsSymmetric.cfc` and with Mathlib's continuous functional calculus `cfc` of the Gram
operators as bounded operators. The Shampoo identity `LinearMap.shampoo_eq_polarFactor` and the
two one-sided forms are stated with Mathlib's `cfc` only.

## Main definitions

* `TauCeti.shampooWeight`: the weight `t ↦ t^(-1/4)` for `t > 0`, extended by `0`.

## Main statements

* `LinearMap.cfc_comp_comp_cfc_eq_polarFactor`,
  `LinearMap.cfc_comp_comp_cfc_eq_toContinuousLinearMap_polarFactor`: `f(A A†) A g(A† A) = U`
  whenever `f t g t = (√t)⁻¹` for `t > 0`.
* `LinearMap.shampoo_eq_polarFactor`: the Shampoo identity `φ(A A†) A φ(A† A) = U`.
* `LinearMap.cfc_inv_sqrt_comp_eq_toContinuousLinearMap_polarFactor`,
  `LinearMap.comp_cfc_inv_sqrt_eq_toContinuousLinearMap_polarFactor`:
  the one-sided forms `ψ(A A†) A = U` and `A ψ(A† A) = U`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Equations (15)–(16) and Appendix A, Equation (35), for invertible `A`.
* V. Gupta, T. Koren and Y. Singer, *Shampoo: preconditioned stochastic tensor optimization*,
  ICML 2018, arXiv:1802.09568, Algorithm 1, as the origin of the Shampoo optimizer (not for
  this identity).
* A prior formalization for invertible square real matrices, in singular value decomposition
  coordinates, is in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Foundation/Muon/Geometry.lean`, BSD-3 licensed).
-/

public section

noncomputable section

open LinearMap

namespace TauCeti

/-- The **Shampoo weight** `t ↦ t^(-1/4)` for `t > 0`, extended by `0` to `t ≤ 0`. Applied to
the two Gram operators of a single gradient, it gives the preconditioners of a Shampoo step
without accumulation or damping. -/
def shampooWeight (t : ℝ) : ℝ :=
  if 0 < t then t ^ (-(1 / 4 : ℝ)) else 0

/-- The Shampoo weight at a positive argument. -/
theorem shampooWeight_of_pos {t : ℝ} (ht : 0 < t) :
    shampooWeight t = t ^ (-(1 / 4 : ℝ)) := by
  simp [shampooWeight, ht]

/-- The Shampoo weight vanishes at nonpositive arguments. -/
theorem shampooWeight_of_nonpos {t : ℝ} (ht : t ≤ 0) : shampooWeight t = 0 := by
  simp [shampooWeight, ht.not_gt]

/-- The square of the Shampoo weight is `t ↦ (√t)⁻¹`, which is `t^(-1/2)` for `t > 0` and `0`
for `t ≤ 0`. -/
theorem shampooWeight_mul_self (t : ℝ) : shampooWeight t * shampooWeight t = (√t)⁻¹ := by
  rcases le_or_gt t 0 with ht | ht
  · simp [shampooWeight_of_nonpos ht, Real.sqrt_eq_zero'.2 ht]
  rw [shampooWeight_of_pos ht, ← Real.rpow_add ht, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
  norm_num

end TauCeti

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Two-sided preconditioning gives the polar factor.** If `f t g t = (√t)⁻¹` for every
`t > 0`, then `f(A A†) A g(A† A) = U` for the canonical polar factor `U` of `A`. No invertibility
is assumed. -/
theorem cfc_comp_comp_cfc_eq_polarFactor (A : E →ₗ[𝕜] F) {f g : ℝ → ℝ}
    (hfg : ∀ t, 0 < t → f t * g t = (√t)⁻¹) :
    (isSymmetric_self_comp_adjoint A).cfc f ∘ₗ A ∘ₗ (isSymmetric_adjoint_comp_self A).cfc g =
      A.polarFactor := by
  -- Move `f` across `A`, and write `(f g)(A† A)` as the function `h(|A|)`, `h(s) = (f g)(s²)`.
  rw [← comp_assoc, ← comp_cfc_adjoint_comp_self, comp_assoc, ← Module.End.mul_eq_comp,
    ← IsSymmetric.cfc_mul, cfc_adjoint_comp_self_eq_cfc_operatorAbs]
  -- With `A = U |A|`, this is `U k(|A|)` for `k(s) = s h(s)`.
  have hk := A.isSymmetric_operatorAbs.cfc_mul (fun s ↦ s) (fun s ↦ (f * g) (s ^ 2))
  rw [IsSymmetric.cfc_id', Module.End.mul_eq_comp] at hk
  calc A ∘ₗ A.isSymmetric_operatorAbs.cfc (fun s ↦ (f * g) (s ^ 2))
      = A.polarFactor ∘ₗ A.isSymmetric_operatorAbs.cfc
          ((fun s ↦ s) * fun s ↦ (f * g) (s ^ 2)) := by
        rw [hk, ← comp_assoc, polarFactor_comp_operatorAbs]
    _ = A.polarFactor ∘ₗ A.isSymmetric_operatorAbs.cfc 1 := ?_
    _ = A.polarFactor := by rw [IsSymmetric.cfc_one, Module.End.one_eq_id, comp_id]
  -- The function `k` is `1` at every nonzero singular value `s`.
  refine A.polarFactor_comp_cfc_congr fun i hi ↦ ?_
  have hs := (A.singularValues_pos_iff_ne_zero i).2 hi
  simp only [Pi.mul_apply, Pi.one_apply]
  rw [hfg _ (by positivity), Real.sqrt_sq hs.le, mul_inv_cancel₀ hi]

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Right preconditioning gives the polar factor:** `A ψ(A† A) = U` for
`ψ(t) = (√t)⁻¹`, which is `t^(-1/2)` for `t > 0` and `0` for `t ≤ 0`. -/
theorem comp_cfc_inv_sqrt_eq_toContinuousLinearMap_polarFactor (A : E →ₗ[𝕜] F) :
    toContinuousLinearMap A ∘L cfc (fun t ↦ (√t)⁻¹) (toContinuousLinearMap (A.adjoint ∘ₗ A)) =
      toContinuousLinearMap A.polarFactor := by
  rw [← (isSymmetric_adjoint_comp_self A).toContinuousLinearMap_cfc,
    ← A.cfc_comp_comp_cfc_eq_polarFactor (f := 1) fun t _ ↦ one_mul _, IsSymmetric.cfc_one,
    Module.End.one_eq_id, id_comp]
  ext x
  simp

variable [CompleteSpace F] [Algebra ℝ (F →L[𝕜] F)] [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)]

/-- **Two-sided preconditioning gives the polar factor**, with the continuous functional
calculus of the Gram operators: if `f t g t = (√t)⁻¹` for every `t > 0`, then
`f(A A†) A g(A† A) = U` as bounded operators. -/
theorem cfc_comp_comp_cfc_eq_toContinuousLinearMap_polarFactor (A : E →ₗ[𝕜] F) {f g : ℝ → ℝ}
    (hfg : ∀ t, 0 < t → f t * g t = (√t)⁻¹) :
    cfc f (toContinuousLinearMap (A ∘ₗ A.adjoint)) ∘L toContinuousLinearMap A ∘L
        cfc g (toContinuousLinearMap (A.adjoint ∘ₗ A)) =
      toContinuousLinearMap A.polarFactor := by
  rw [← (isSymmetric_self_comp_adjoint A).toContinuousLinearMap_cfc,
    ← (isSymmetric_adjoint_comp_self A).toContinuousLinearMap_cfc,
    ← A.cfc_comp_comp_cfc_eq_polarFactor hfg]
  ext x
  simp

/-- **The Shampoo identity.** Preconditioning `A` on both sides by the Shampoo weight
`t ↦ t^(-1/4)` of its own Gram operators (Shampoo without accumulation or damping) gives the
polar factor: `φ(A A†) A φ(A† A) = U`, for every linear map `A`, invertible or not. -/
theorem shampoo_eq_polarFactor (A : E →ₗ[𝕜] F) :
    cfc TauCeti.shampooWeight (toContinuousLinearMap (A ∘ₗ A.adjoint)) ∘L
        toContinuousLinearMap A ∘L
          cfc TauCeti.shampooWeight (toContinuousLinearMap (A.adjoint ∘ₗ A)) =
      toContinuousLinearMap A.polarFactor :=
  A.cfc_comp_comp_cfc_eq_toContinuousLinearMap_polarFactor fun t _ ↦
    TauCeti.shampooWeight_mul_self t

omit [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- **Left preconditioning gives the polar factor:** `ψ(A A†) A = U` for
`ψ(t) = (√t)⁻¹`, which is `t^(-1/2)` for `t > 0` and `0` for `t ≤ 0`. -/
theorem cfc_inv_sqrt_comp_eq_toContinuousLinearMap_polarFactor (A : E →ₗ[𝕜] F) :
    cfc (fun t ↦ (√t)⁻¹) (toContinuousLinearMap (A ∘ₗ A.adjoint)) ∘L toContinuousLinearMap A =
      toContinuousLinearMap A.polarFactor := by
  rw [← (isSymmetric_self_comp_adjoint A).toContinuousLinearMap_cfc,
    ← A.cfc_comp_comp_cfc_eq_polarFactor (g := 1) fun t _ ↦ mul_one _, IsSymmetric.cfc_one,
    Module.End.one_eq_id, comp_id]
  ext x
  simp

end LinearMap
