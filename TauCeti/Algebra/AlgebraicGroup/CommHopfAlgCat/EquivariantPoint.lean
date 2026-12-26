/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.EquivariantPoint

/-!
# Equivariant points of a finite product of affine groups

Let `Spec H` act on `Spec A`, and let `π i : Spec H → Spec (K i)` be homomorphisms for a finite
family of affine groups. A tuple of equivariant `A`-points of the groups `Spec (K i)` is an
equivariant point of their product, for the homomorphism with the components `π i`.

For example, let every `Spec (K i)` be a semidirect product `Spec H ⋊ Q` and every `π i` the
inclusion of `Spec H`. Then the points `π (c δ) * s (η δ)` of
`TauCeti.crossedCocycleFunctor.mapDomain_mul_extendPoint_mem_equivariantPoints` give, for each
tuple in `Δ^I`, an equivariant point of `(Spec H ⋊ Q)^I`, which acts on the bundles of its
representations.

## Main results

* `TauCeti.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_symm_mem_equivariantPoints`: a tuple
  of equivariant points is equivariant.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Chapter X](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv
open Algebra.TensorProduct (includeRight)
open scoped TensorProduct

universe u v w

namespace TauCeti.CommHopfAlgCat

open _root_.CommHopfAlgCat ComoduleAlgebra

variable {k : Type u} [CommRing k] {ι : Type*} [Finite ι] {H : _root_.CommHopfAlgCat.{max u w} k}
  (K : ι → _root_.CommHopfAlgCat.{max u w} k) (π : ∀ i, K i ⟶ H)
  {A : Type v} [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- Let `x i` be an equivariant `A`-point of `Spec (K i)` for `π i`, for every `i`. Then the point
of the product with the components `x i` is equivariant for the homomorphism into the product with
the components `π i`. -/
theorem iteratedTensorProductPointsMulEquiv_symm_mem_equivariantPoints
    (x : ∀ i, HopfAlgebra.points (R := k) (H := K i) (CommAlgCat.of k A))
    (hx : ∀ i, x i ∈ equivariantPoints ((π i).hom : K i →ₐ[k] H)) :
    (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k A) K).symm x ∈
      equivariantPoints
        ((iteratedTensorProductDesc k K π).hom : iteratedTensorProduct k K →ₐ[k] H) := by
  rw [mem_equivariantPoints]
  apply (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k (A ⊗[k] H)) K).injective
  funext i
  have hπ : iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k (A ⊗[k] H)) K
      (toConv ((includeRight : H →ₐ[k] A ⊗[k] H).comp
        ((iteratedTensorProductDesc k K π).hom : iteratedTensorProduct k K →ₐ[k] H))) i =
      toConv ((includeRight : H →ₐ[k] A ⊗[k] H).comp ((π i).hom : K i →ₐ[k] H)) := by
    simpa only [BialgHom.mapDomain_apply, ofConv_toConv] using
      iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductDesc k
        (CommAlgCat.of k (A ⊗[k] H)) K π (toConv includeRight) i
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, iteratedTensorProductPointsMulEquiv_mapValue,
    iteratedTensorProductPointsMulEquiv_mapValue, hπ, MulEquiv.apply_symm_apply]
  exact mem_equivariantPoints.1 (hx i)

end TauCeti.CommHopfAlgCat
