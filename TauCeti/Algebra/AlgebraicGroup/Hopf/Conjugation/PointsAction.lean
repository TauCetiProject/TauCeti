/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic

/-!
# The action of points on functions by conjugation

Let `G = Spec H` be an affine group over a commutative semiring `R`. The conjugation comodule
structure `TauCeti.HopfAlgebra.conjugationComoduleAlgebra` on `H` makes a point `g ∈ G(A)` act on
the functions `A ⊗[R] H` on `G_A`. This file computes the action on points: the value of `g · f` at
`x` is the value of `f` at `g⁻¹ x g`.

## Main results

* `TauCeti.HopfAlgebra.productMap_endOfPoint_conjugationComoduleAlgebra`: the formula
  `(g · f)(x) = f(g⁻¹ x g)`, for points `x` with values in any `A`-algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), §3.5.
-/

public section

open Algebra.TensorProduct (productMap)
open WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

variable {R H A B : Type*} [CommSemiring R] [CommSemiring H] [_root_.HopfAlgebra R H]
  [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

/-- **The conjugation action on functions.** Let `g ∈ G(A)` act on `A ⊗[R] H` through the
conjugation comodule structure of `H`. For an algebra map `φ : A → B`, the value of `g · f` at a
point `x ∈ G(B)` is the value of `f` at `φ(g)⁻¹ x φ(g)`. -/
theorem productMap_endOfPoint_conjugationComoduleAlgebra (g : WithConv (H →ₐ[R] A)) (φ : A →ₐ[R] B)
    (x : WithConv (H →ₐ[R] B)) (f : A ⊗[R] H) :
    letI := (conjugationComoduleAlgebra (R := R) (H := H)).toComodule
    productMap φ x.ofConv (Comodule.endOfPoint H g.ofConv f) =
      productMap φ ((AlgHom.mapValue φ g)⁻¹ * x * AlgHom.mapValue φ g).ofConv f := by
  let := (conjugationComoduleAlgebra (R := R) (H := H)).toComodule
  have hcomm (t : H ⊗[R] H) :
      productMap φ x.ofConv
          (TensorProduct.comm R H A (LinearMap.lTensor H g.ofConv.toLinearMap t)) =
        productMap x.ofConv (AlgHom.mapValue φ g).ofConv t := by
    induction t with
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  induction f with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a h =>
    have hconj := AlgHom.congr_fun
      (productMap_comp_conjugationCoactAlgHom x (AlgHom.mapValue φ g)) h
    rw [AlgHom.comp_apply] at hconj
    rw [Comodule.endOfPoint_tmul, Algebra.smul_def, map_mul, hcomm,
      conjugationComoduleAlgebra_coact_apply, hconj]
    simp

end TauCeti.HopfAlgebra
