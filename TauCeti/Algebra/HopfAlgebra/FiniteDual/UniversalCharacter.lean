/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Algebra
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Characters
public import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The universal character of a finite projective coalgebra

For a cocommutative coalgebra finite projective over a commutative semiring,
the identity of the convolution dual gives a group-like element after extending scalars
to that dual. Its evaluation recovers every functional, so its triviality forces the
bialgebra to consist of scalars. This detects triviality of finite group-scheme kernels.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti.ConvolutionDual

section Coalgebra

variable (k H : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
  [Coalgebra.IsCocomm k H] [Module.Finite k H] [Module.Projective k H]

/-- The scalar extension of a finite projective coalgebra to its convolution dual has a canonical
group-like element, corresponding to the identity character of the dual. -/
noncomputable def universalGroupLike :
    GroupLike (ConvolutionDual k H) (ConvolutionDual k H ⊗[k] H) :=
  let D := ConvolutionDual k H
  let e := baseChangeAlgEquiv k D H
  let m := (AlgHom.liftEquiv k D D D) (AlgHom.id k D)
  (groupLikeEquivAlgHom D (D ⊗[k] H)).symm (m.comp e.symm.toAlgHom)

/-- Evaluation of the universal group-like element on the scalar extension of a functional
recovers that functional as an element of the convolution dual. -/
theorem eval_universalGroupLike (φ : ConvolutionDual k H) :
    (baseChangeAlgEquiv k (ConvolutionDual k H) H (1 ⊗ₜ[k] φ)).ofConv
      (universalGroupLike k H).val = φ := by
  rw [universalGroupLike, groupLikeEquivAlgHom_symm_apply_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, AlgHom.liftEquiv_tmul, one_smul,
    AlgHom.id_apply]

end Coalgebra

variable (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Coalgebra.IsCocomm k H] [Module.Finite k H] [Module.Projective k H]

/-- If the universal character is trivial, the bialgebra consists of scalars. This tests the
dual over its whole coordinate ring, including when that ring is nonreduced. -/
theorem bijective_algebraMap_of_universalGroupLike_eq_one
    (h : (universalGroupLike k H).val = 1) : Function.Bijective (algebraMap k H) := by
  refine ⟨Bialgebra.algebraMap_injective H, fun x ↦ ?_⟩
  refine ⟨Coalgebra.counit (R := k) x, (Module.eval_apply_injective k) ?_⟩
  ext φ
  let ψ : ConvolutionDual k H := toConv φ
  have hψ : ψ = algebraMap k (ConvolutionDual k H) (ψ.ofConv 1) := by
    refine (eval_universalGroupLike k H ψ).symm.trans ?_
    rw [h, Algebra.TensorProduct.one_def,
      baseChangeAlgEquiv_tmul_apply_tmul, one_mul, one_mul]
  have hx := congrArg (fun f : ConvolutionDual k H ↦ f.ofConv x) hψ
  simpa [ψ, Algebra.algebraMap_eq_smul_one, mul_comm] using hx.symm

end TauCeti.ConvolutionDual
