/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.TensorProduct.Basic

import TauCeti.Algebra.FreeAlgebra

/-!
# Scalar extension of free algebras

Extending coefficients in a free algebra gives a free algebra on the same generators.
The isomorphism is determined by the universal properties of the free algebra and
of the tensor product of algebras.
-/

public section

namespace FreeAlgebra

open scoped TensorProduct

variable (R S : Type*) {X : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Scalar extension of a free algebra, sending each generator to the corresponding generator. -/
noncomputable def baseChangeEquiv : S ⊗[R] FreeAlgebra R X ≃ₐ[S] FreeAlgebra S X :=
  AlgEquiv.ofAlgHom
    (AlgHom.liftEquiv R S _ _ (lift R (ι S)))
    (lift S fun x => 1 ⊗ₜ[R] ι R x)
    (by ext x; simp)
    (by
      apply Algebra.TensorProduct.ext_ring
      ext x
      simp)

/-- Scalar extension acts on a pure tensor by extending coefficients in its free algebra factor. -/
@[simp]
theorem baseChangeEquiv_tmul (s : S) (x : FreeAlgebra R X) :
    baseChangeEquiv R S (s ⊗ₜ[R] x) = s • lift R (ι S) x := by
  simp [baseChangeEquiv]

/-- The inverse scalar extension map takes an element with extended coefficients to its tensor
with one. -/
@[simp]
theorem baseChangeEquiv_symm_lift_ι (x : FreeAlgebra R X) :
    (baseChangeEquiv R S).symm (lift R (ι S) x) = 1 ⊗ₜ[R] x :=
  (baseChangeEquiv R S).symm_apply_eq.mpr (by simp)

/-- The inverse scalar extension map takes a generator to its pure tensor with one. -/
@[simp]
theorem baseChangeEquiv_symm_ι (x : X) :
    (baseChangeEquiv R S).symm (ι S x) = 1 ⊗ₜ[R] ι R x := by
  simpa only [lift_ι_apply] using baseChangeEquiv_symm_lift_ι R S (ι R x)

variable {R} in
/-- Extending coefficients applies the scalar map to the constant term. -/
@[simp]
theorem algebraMapInv_lift_ι (x : FreeAlgebra R X) :
    algebraMapInv (lift R (ι S) x) = algebraMap R S (algebraMapInv x) := by
  have h : ((algebraMapInv : FreeAlgebra S X →ₐ[S] S).restrictScalars R).comp (lift R (ι S)) =
      (Algebra.ofId R S).comp algebraMapInv := by
    ext i
    simp
  exact DFunLike.congr_fun h x

end FreeAlgebra
