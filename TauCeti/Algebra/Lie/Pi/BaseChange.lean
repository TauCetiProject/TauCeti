/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Pi.Basic

/-!
# Extension of scalars of a finite product of Lie algebras

The tensor product isomorphism for finite products respects brackets.
In particular, the complexification of a finite product of real Lie
algebras is the product of their complexifications, as needed for the
infinite places in the factored presentation of automorphic representations.
-/

public noncomputable section

open scoped TensorProduct

namespace LieAlgebra.Pi

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] {ι : Type*}
  (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]

/-- Each coordinate of the tensor product comparison is the scalar
extension of a projection. This holds even for infinite products. -/
theorem piRightHom_apply (x : A ⊗[R] (∀ i, L i)) (i : ι) :
    TensorProduct.piRightHom R A A L x i = (LieHom.proj (R := R) (L := L) i).baseChange A x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rw [TensorProduct.piRightHom_tmul, LieHom.baseChange_tmul, LieHom.proj_apply]
  | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, map_add]

variable [Finite ι]

/-- Extension of scalars commutes with finite products of Lie algebras. -/
def baseChangeEquiv : A ⊗[R] (∀ i, L i) ≃ₗ⁅A⁆ ∀ i, A ⊗[R] L i := by
  classical
  let := Fintype.ofFinite ι
  refine { TensorProduct.piRight R A A L with map_lie' := ?_ }
  intro X Y
  funext i
  change TensorProduct.piRight R A A L ⁅X, Y⁆ i =
    ⁅TensorProduct.piRight R A A L X, TensorProduct.piRight R A A L Y⁆ i
  simp only [bracket_apply, TensorProduct.piRight_apply, piRightHom_apply, LieHom.map_lie]

@[simp]
theorem baseChangeEquiv_tmul (a : A) (x : ∀ i, L i) :
    baseChangeEquiv R A L (a ⊗ₜ[R] x) = fun i ↦ a ⊗ₜ[R] x i := (rfl)

end LieAlgebra.Pi
