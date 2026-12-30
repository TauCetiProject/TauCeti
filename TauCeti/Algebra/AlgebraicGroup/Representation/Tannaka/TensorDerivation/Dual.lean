/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorDerivation
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Tensor derivations on dual comodules

Let `H` be a Hopf algebra over a commutative semiring `R` and `A` a commutative `R`-algebra that is
a ring. Evaluation is a morphism of comodules from the tensor product of the dual of a finite
projective comodule `M` with `M` to the tensor unit. A tensor derivation `D` of `M ↦ A ⊗[R] M` is
natural, satisfies the Leibniz rule and vanishes on the tensor unit. So on the dual of `M` it is
minus the transpose of its component at `M`, for the evaluation pairing of `A ⊗[R] Module.Dual R M`
with `A ⊗[R] M`.

## Main results

* `TauCeti.Tannaka.baseChangeEvaluation_tensorDerivations_dual`: the formula for a tensor derivation
  on the dual of a finite projective comodule.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open TensorProduct

namespace TauCeti.Tannaka

universe u v

variable {R A : Type u} [CommSemiring R] {H : Type v} [Semiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A]

/-- **On the dual of `M`, a tensor derivation is minus the transpose of its component at `M`.** -/
theorem baseChangeEvaluation_tensorDerivations_dual (D : tensorDerivations R H A)
    (M : FGComoduleCat.{u, v, u} R H) [Module.Projective R M]
    (f : A ⊗[R] (Module.Dual R M)) (x : A ⊗[R] M) :
    Module.Dual.baseChangeEvaluation (D.val (FGComoduleCat.dual R H M) f) x =
      -Module.Dual.baseChangeEvaluation f (D.val M x) := by
  have h := tensorDerivations_apply_baseChange D (FGComoduleCat.dualEvaluation R H M)
    ((AlgebraTensorModule.distribBaseChange R A _ _).symm (f ⊗ₜ x))
  rw [tensorDerivations_apply_tensorUnit, tensorDerivations_apply_distribBaseChange_symm,
    FGComoduleCat.dualEvaluation_toLinearMap, map_add, map_add, LinearMap.zero_apply,
    ← AlgebraTensorModule.tmulBaseChange_apply, ← AlgebraTensorModule.tmulBaseChange_apply] at h
  have h' := (congrArg₂ (· + ·)
    (Module.Dual.baseChange_contractLeft_tmulBaseChange (D.val (FGComoduleCat.dual R H M) f) x)
    (Module.Dual.baseChange_contractLeft_tmulBaseChange f (D.val M x))).symm.trans h.symm
  rw [← TensorProduct.add_tmul] at h'
  exact eq_neg_of_add_eq_zero_left (by simpa using congrArg (TensorProduct.rid R A) h')

end TauCeti.Tannaka
