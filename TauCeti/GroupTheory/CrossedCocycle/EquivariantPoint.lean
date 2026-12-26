/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.EquivariantPoint
public import TauCeti.GroupTheory.CrossedCocycle.Coaction

/-!
# The universal crossed cocycle gives equivariant points

Let `Spec H` be an affine group, let a monoid `Q` act on its functor of points, and let
`η : Δ →* Q` be a homomorphism. Suppose that `Spec A` represents the crossed cocycles of `Δ`, so
that `Spec H` acts on `Spec A` by gauge transformations. Let `π : Spec H → Spec K` be a
homomorphism, and let `s` map `Q` to the points of `Spec K` over the base ring, such that
`s q * π n = π (q • n) * s q`. The main case is a semidirect product `Spec K = Spec H ⋊ Q`.

If `c` is the universal crossed cocycle, then for every `δ : Δ` the `A`-point `π (c δ) * s (η δ)`
of `Spec K` is equivariant. So it acts on the bundle `A ⊗[k] V` of every representation `V` of
`Spec K` by an endomorphism that respects the coaction of `H`, see
`TauCeti.ComoduleAlgebra.tensorCoact_endOfPoint_of_mem_equivariantPoints`.

## Main results

* `TauCeti.crossedCocycleFunctor.mapDomain_mul_extendPoint_mem_equivariantPoints`: the point
  `π (c δ) * s (η δ)` of the universal crossed cocycle is equivariant.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Sections VIII.4 and X.1](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u v w a

namespace TauCeti.crossedCocycleFunctor

variable {k : Type u} [CommRing k] {H K : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  [Semiring K] [_root_.HopfAlgebra k K] {Q : Type v} [Monoid Q]
  (φ : ∀ R : CommAlgCat.{a} k, Q →* MulAut (HopfAlgebra.points (R := k) (H := H) R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q)
    (n : HopfAlgebra.points (R := k) (H := H) R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map f (φ R q n) =
      φ T q ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map f n))
  {Δ : Type w} [Monoid Δ] (η : Δ →* Q) {A : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η) fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)

/-- Let `c` be the universal crossed cocycle, whose point is the identity of `A`. Let
`π : K →ₐc[k] H` and `s` satisfy `s q * π n = π (q • n) * s q` for all points `n` of `Spec H`. Then
the `A`-point `π (c δ) * s (η δ)` of `Spec K` is equivariant for the gauge action on `A`. -/
theorem mapDomain_mul_extendPoint_mem_equivariantPoints (π : K →ₐc[k] H)
    (s : Q → HopfAlgebra.points (R := k) (H := K) (CommAlgCat.of k k))
    (hs : ∀ (R : CommAlgCat.{a} k) (q : Q) (n : HopfAlgebra.points (R := k) (H := H) R),
      HopfAlgebra.extendPoint K R (s q) * BialgHom.mapDomain π n =
        BialgHom.mapDomain π (φ R q n) * HopfAlgebra.extendPoint K R (s q))
    {c : CrossedCocycle ((φ A).comp η)} (hc : (e.homEquiv (Y := A)).symm c = 𝟙 A) (δ : Δ) :
    letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
    BialgHom.mapDomain π (c δ) * HopfAlgebra.extendPoint K A (s (η δ)) ∈
      ComoduleAlgebra.equivariantPoints (π : K →ₐ[k] H) := by
  let := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
  rw [ComoduleAlgebra.mem_equivariantPoints]
  let B : CommAlgCat.{a} k := .of k (A ⊗[k] H)
  let h : HopfAlgebra.points (R := k) (H := H) B := toConv includeRight
  have hcδ : AlgHom.mapValue (ComoduleAlgebra.coactAlgHom k H A) (c δ) =
      h⁻¹ * AlgHom.mapValue (includeLeft (R := k) (S := k) (A := A) (B := H)) (c δ) *
        φ B (η δ) h := by
    have h1 := map_coactAlgHom_of_homEquiv_symm_eq_id _ φ hφ (𝟙 _) η e hc δ
    -- Here `ν` is the identity. In `h1` the maps of points are `pointsFunctor.map`, which is
    -- `AlgHom.mapValue` by definition (`HopfAlgebra.pointsFunctor_map_eq_mapValue`).
    simp only [NatTrans.id_app, GrpCat.hom_id] at h1
    rwa [ComoduleAlgebra.NaturalAction.coactAlgHom_toComoduleAlgebra]
  have hh : toConv (includeRight.comp (π : K →ₐ[k] H)) = BialgHom.mapDomain π h :=
    (BialgHom.mapDomain_apply π h).symm
  rw [hh, map_mul, map_mul, ← BialgHom.mapDomain_mapValue_apply,
    ← BialgHom.mapDomain_mapValue_apply,
    HopfAlgebra.mapValue_extendPoint K (B := B), HopfAlgebra.mapValue_extendPoint K (B := B), hcδ,
    map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_left, mul_assoc, hs B]

end TauCeti.crossedCocycleFunctor
