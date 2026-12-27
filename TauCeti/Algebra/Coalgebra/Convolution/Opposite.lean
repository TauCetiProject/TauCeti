/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Convolution in the opposite order

Let `C` be a coalgebra and `A` a commutative algebra over `R`. The convolution product of linear
maps `f g : C → A` multiplies the two legs of the comultiplication, `(f * g) c = ∑ f c₁ * g c₂`.
Because `A` is commutative, this is the convolution of `g` and `f`, in the opposite order, along
the opposite comultiplication, `(f * g) c = ∑ g c₂ * f c₁`
(`WithConv.convMul_apply_eq_mul'_map_comm_comul`). So the failure of the convolution algebra to
be commutative is measured by the difference of the comultiplication and its opposite; when `C`
is cocommutative the two agree, which is Mathlib's `LinearMap.convCommSemiring`.
-/

public section

open TensorProduct

namespace WithConv

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [NonUnitalNonAssocCommSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- With values in a commutative algebra, the convolution product `f * g` is the convolution of
`g` and `f`, in the opposite order, along the opposite comultiplication. Only the commutativity
of the multiplication of `A` is used, so `A` need be neither unital nor associative. -/
theorem convMul_apply_eq_mul'_map_comm_comul (f g : WithConv (C →ₗ[R] A)) (c : C) :
    (f * g).ofConv c =
      LinearMap.mul' R A (TensorProduct.map g.ofConv f.ofConv
        (TensorProduct.comm R C C (Coalgebra.comul c))) := by
  rw [TensorProduct.map_comm, LinearMap.mul'_comm, LinearMap.convMul_apply]

end WithConv
