/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Gradient.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Calculus of symmetric-algebra polynomial evaluations

Let `𝕜` be a nontrivially normed field and `M` a `𝕜`-vector space. Every symmetric tensor
`p : SymmetricAlgebra 𝕜 M` defines a polynomial function `ξ ↦ SymmetricAlgebra.lift ξ p` on the
algebraic dual `Module.Dual 𝕜 M` and, when `E` is a normed `𝕜`-vector space, a function
`η ↦ SymmetricAlgebra.lift η.toLinearMap p` on the continuous dual `StrongDual 𝕜 E`.

This module establishes the ordinary calculus formulas identifying the directional derivative along
an affine line `t ↦ ξ + t • η` and the Fréchet derivative on `StrongDual 𝕜 E` with the algebraic
gradient `gradient ξ p`, without depending on manifold infrastructure. It also shows that
`v ↦ SymmetricAlgebra.lift (Module.Dual.eval 𝕜 E v) p`, the polynomial function on `E` itself
defined by `p : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 E)`, is analytic when `𝕜` is complete and `E` is
finite-dimensional.

## Main results

* `SymmetricAlgebra.hasDerivAt_lift_add_smul`, `SymmetricAlgebra.hasDerivAt_lift_add_smul_zero`,
  `SymmetricAlgebra.deriv_lift_add_smul`, `SymmetricAlgebra.deriv_lift_add_smul_zero`: directional
  derivative of `t ↦ SymmetricAlgebra.lift (ξ + t • η) p` along an affine line in
  `Module.Dual 𝕜 M`.
* `SymmetricAlgebra.hasFDerivAt_lift`: Fréchet derivative at `ξ : StrongDual 𝕜 E` of
  `η ↦ SymmetricAlgebra.lift η.toLinearMap p`, identified via `ContinuousLinearMap.apply` with
  `gradient ξ.toLinearMap p`.
* `SymmetricAlgebra.analyticAt_lift_eval`: the polynomial function on a finite-dimensional space
  `E` over a complete field defined by `p : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 E)` is analytic.

## References

* J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Springer
  (1999), §10.1 (functional derivatives of polynomial functions on the dual of a Lie algebra).
-/

public section

namespace SymmetricAlgebra

section AffineLineDeriv

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [AddCommMonoid M] [Module 𝕜 M]

/-- **Directional derivative along an affine line of linear forms.** The derivative at `t₀` of
`t ↦ SymmetricAlgebra.lift (ξ + t • η) p` is `η` paired with `gradient (ξ + t₀ • η) p`. -/
theorem hasDerivAt_lift_add_smul (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) (t₀ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ lift (ξ + t • η) p)
      (η (gradient (ξ + t₀ • η) p)) t₀ := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [gradient_algebraMap, map_zero]
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using
      hasDerivAt_const t₀ r
  | ι x =>
    rw [gradient_ι]
    simpa only [lift_ι_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, one_mul, id_eq] using ((hasDerivAt_id t₀).mul_const (η x)).const_add (ξ x)
  | add p q hp hq =>
    rw [map_add, map_add]
    simpa only [map_add] using hp.fun_add hq
  | mul p q hp hq =>
    have hmul := hp.fun_mul hq
    simp only [← map_mul] at hmul
    convert hmul using 1
    rw [gradient_mul, map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
      smul_eq_mul]
    ring

/-- At `t = 0`, the directional derivative of `t ↦ SymmetricAlgebra.lift (ξ + t • η) p` is
`η (gradient ξ p)`. -/
theorem hasDerivAt_lift_add_smul_zero (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) :
    HasDerivAt (fun t : 𝕜 ↦ lift (ξ + t • η) p)
      (η (gradient ξ p)) 0 := by
  simpa using hasDerivAt_lift_add_smul p ξ η 0

/-- The derivative at `t₀` of `t ↦ SymmetricAlgebra.lift (ξ + t • η) p` is
`η (gradient (ξ + t₀ • η) p)`. -/
theorem deriv_lift_add_smul (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) (t₀ : 𝕜) :
    deriv (fun t : 𝕜 ↦ lift (ξ + t • η) p) t₀ =
      η (gradient (ξ + t₀ • η) p) :=
  (hasDerivAt_lift_add_smul p ξ η t₀).deriv

/-- The derivative at `0` of `t ↦ SymmetricAlgebra.lift (ξ + t • η) p` is
`η (gradient ξ p)`. -/
theorem deriv_lift_add_smul_zero (p : SymmetricAlgebra 𝕜 M)
    (ξ η : Module.Dual 𝕜 M) :
    deriv (fun t : 𝕜 ↦ lift (ξ + t • η) p) 0 =
      η (gradient ξ p) :=
  (hasDerivAt_lift_add_smul_zero p ξ η).deriv

end AffineLineDeriv

section FDeriv

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Fréchet derivative of polynomial evaluation on `StrongDual 𝕜 E`.** Under the biduality map
`ContinuousLinearMap.apply 𝕜 𝕜`, the Fréchet derivative at `ξ` of
`η ↦ SymmetricAlgebra.lift η.toLinearMap p` is `gradient ξ.toLinearMap p`. -/
theorem hasFDerivAt_lift (p : SymmetricAlgebra 𝕜 E)
    (ξ : StrongDual 𝕜 E) :
    HasFDerivAt (fun η : StrongDual 𝕜 E ↦ lift η.toLinearMap p)
      (ContinuousLinearMap.apply 𝕜 𝕜 (gradient ξ.toLinearMap p)) ξ := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [gradient_algebraMap, map_zero]
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using
      hasFDerivAt_const r ξ
  | ι x =>
    rw [gradient_ι]
    simp_rw [lift_ι_apply, ContinuousLinearMap.coe_coe]
    exact (ContinuousLinearMap.apply 𝕜 𝕜 x : StrongDual 𝕜 E →L[𝕜] 𝕜).hasFDerivAt
  | add p q hp hq =>
    rw [map_add, map_add]
    simpa only [map_add] using hp.fun_add hq
  | mul p q hp hq =>
    rw [gradient_mul, map_add, map_smul, map_smul]
    simpa only [map_mul] using hp.fun_mul hq

end FDeriv

section Analytic

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Polynomial functions are analytic.** On a finite-dimensional space `E` over a complete field,
evaluating a fixed element of `Sym (E*)` at the vectors of `E` is an analytic function. -/
theorem analyticAt_lift_eval (p : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 E)) (v : E) :
    AnalyticAt 𝕜 (fun w ↦ lift (Module.Dual.eval 𝕜 E w) p) v := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simpa only [AlgHom.commutes] using analyticAt_const
  | ι φ =>
    simp only [lift_ι_apply, Module.Dual.eval_apply]
    exact φ.toContinuousLinearMap.analyticAt v
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul p q hp hq => simpa only [map_mul] using hp.fun_mul hq

end Analytic

end SymmetricAlgebra
