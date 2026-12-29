/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.EquivariantPoint
public import TauCeti.GroupTheory.CrossedCocycle.EquivariantPoint

/-!
# The universal crossed cocycle as a homomorphism to equivariant points

Let `Spec H` be an affine group, let a monoid `Q` act on its functor of points, and let
`η : Δ →* Q` be a homomorphism. Suppose that `Spec A` represents the crossed cocycles of `Δ`, so
that `Spec H` acts on `Spec A` by gauge transformations. Let `π : Spec H → Spec K` be a
homomorphism and `s` a homomorphism from `Q` to the points of `Spec K` over the base ring, with
`s q * π n = π (q • n) * s q`. If `c` is the universal crossed cocycle, then
`δ ↦ π (c δ) * s (η δ)` is a homomorphism from `Δ` to the equivariant `A`-points of `Spec K`, and
tuples give a homomorphism from `ι → Δ` to the equivariant points of the finite power of `Spec K`.

The equivariant points act on the bundles `A ⊗[k] V` of representations `V` through
`TauCeti.Comodule.pointsRepresentation`. When `H` coacts on `V` through `π`, this action respects
the coaction, see `TauCeti.ComoduleAlgebra.tensorCoact_endOfPoint_of_mem_equivariantPoints`.

## Main definitions

* `TauCeti.crossedCocycleFunctor.equivariantPointsHom`: the homomorphism from `Δ`.
* `TauCeti.crossedCocycleFunctor.equivariantPointsPiHom`: the homomorphism from `ι → Δ`.

## Main results

* `TauCeti.crossedCocycleFunctor.coe_equivariantPointsHom_apply`: the point of `δ`.
* `TauCeti.crossedCocycleFunctor.coe_equivariantPointsPiHom_apply`: the point of a tuple.
* `TauCeti.crossedCocycleFunctor.iteratedTensorProductPointsMulEquiv_equivariantPointsPiHom`: the
  factors of the point of a tuple.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Chapter X, introduction](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory WithConv
open CommHopfAlgCat
open scoped TensorProduct

universe u v w a b

namespace TauCeti.crossedCocycleFunctor

section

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
  (π : K →ₐc[k] H) (s : Q →* HopfAlgebra.points (R := k) (H := K) (CommAlgCat.of k k))
  (hs : ∀ (R : CommAlgCat.{a} k) (q : Q) (n : HopfAlgebra.points (R := k) (H := H) R),
    HopfAlgebra.extendPoint K R (s q) * BialgHom.mapDomain π n =
      BialgHom.mapDomain π (φ R q n) * HopfAlgebra.extendPoint K R (s q))
  {c : CrossedCocycle ((φ A).comp η)} (hc : (e.homEquiv (Y := A)).symm c = 𝟙 A)

/-- Let `c` be the universal crossed cocycle. Let `π : K →ₐc[k] H` and let `s` be a homomorphism
from `Q` with `s q * π n = π (q • n) * s q` for all points `n` of `Spec H`. Then
`δ ↦ π (c δ) * s (η δ)` is a homomorphism from `Δ` to the equivariant `A`-points of `Spec K`. -/
noncomputable def equivariantPointsHom :
    letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
    Δ →* ComoduleAlgebra.equivariantPoints (A := A) (π : K →ₐ[k] H) :=
  letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
  (c.toMonoidHom (BialgHom.mapDomain π) ((HopfAlgebra.extendPoint K A).comp (s.comp η))
    fun δ n ↦ hs A (η δ) n).codRestrict _ fun δ ↦ by
      rw [CrossedCocycle.toMonoidHom_apply]
      exact mapDomain_mul_extendPoint_mem_equivariantPoints φ hφ η e π s hs hc δ

/-- The point of `δ` is `π (c δ) * s (η δ)`. -/
@[simp]
theorem coe_equivariantPointsHom_apply (δ : Δ) :
    letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
    (equivariantPointsHom φ hφ η e π s hs hc δ : WithConv (K →ₐ[k] A)) =
      BialgHom.mapDomain π (c δ) * HopfAlgebra.extendPoint K A (s (η δ)) :=
  c.toMonoidHom_apply _ _ _ δ

end

section

variable {k : Type u} [CommRing k] {H K : Type max u b} [CommRing H] [_root_.HopfAlgebra k H]
  [CommRing K] [_root_.HopfAlgebra k K] {Q : Type v} [Monoid Q]
  (φ : ∀ R : CommAlgCat.{max u b} k, Q →* MulAut (HopfAlgebra.points (R := k) (H := H) R))
  (hφ : ∀ ⦃R T : CommAlgCat.{max u b} k⦄ (f : R ⟶ T) (q : Q)
    (n : HopfAlgebra.points (R := k) (H := H) R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map f (φ R q n) =
      φ T q ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map f n))
  {Δ : Type w} [Monoid Δ] (η : Δ →* Q) {A : CommAlgCat.{max u b} k}
  (e : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η) fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
  (π : K →ₐc[k] H) (s : Q →* HopfAlgebra.points (R := k) (H := K) (CommAlgCat.of k k))
  (hs : ∀ (R : CommAlgCat.{max u b} k) (q : Q) (n : HopfAlgebra.points (R := k) (H := H) R),
    HopfAlgebra.extendPoint K R (s q) * BialgHom.mapDomain π n =
      BialgHom.mapDomain π (φ R q n) * HopfAlgebra.extendPoint K R (s q))
  {c : CrossedCocycle ((φ A).comp η)} (hc : (e.homEquiv (Y := A)).symm c = 𝟙 A)

variable (ι : Type*) [Finite ι]

/-- For a finite type `ι`, the tuple of points `π (c (γ i)) * s (η (γ i))` of the universal crossed
cocycle `c` is an equivariant point of the power of `Spec K`, and depends multiplicatively on the
tuple `γ : ι → Δ`. Here `H` acts on the power through `π` in each factor. -/
noncomputable def equivariantPointsPiHom :
    letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
    (ι → Δ) →* ComoduleAlgebra.equivariantPoints (A := A)
      ((iteratedTensorProductDesc k (fun _ : ι ↦ _root_.CommHopfAlgCat.of k K)
        fun _ ↦ _root_.CommHopfAlgCat.ofHom π).hom :
          iteratedTensorProduct k (fun _ : ι ↦ _root_.CommHopfAlgCat.of k K) →ₐ[k] H) :=
  letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
  (TauCeti.CommHopfAlgCat.iteratedTensorProductEquivariantPointsHom
    (H := _root_.CommHopfAlgCat.of k H)
    (fun _ : ι ↦ _root_.CommHopfAlgCat.of k K) fun _ ↦ _root_.CommHopfAlgCat.ofHom π).comp
      ((equivariantPointsHom φ hφ η e π s hs hc).compLeft ι)

/-- The point of a tuple `γ` is the point of the power of `Spec K` with the components
`π (c (γ i)) * s (η (γ i))`. -/
@[simp]
theorem coe_equivariantPointsPiHom_apply (γ : ι → Δ) :
    letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
    (equivariantPointsPiHom φ hφ η e π s hs hc ι γ :
        WithConv (iteratedTensorProduct k (fun _ : ι ↦ _root_.CommHopfAlgCat.of k K) →ₐ[k] A)) =
      (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k A)
        fun _ : ι ↦ _root_.CommHopfAlgCat.of k K).symm fun i ↦
          BialgHom.mapDomain π (c (γ i)) * HopfAlgebra.extendPoint K A (s (η (γ i))) := by
  let := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
  rw [equivariantPointsPiHom, MonoidHom.comp_apply,
    TauCeti.CommHopfAlgCat.coe_iteratedTensorProductEquivariantPointsHom_apply]
  simp only [MonoidHom.compLeft_apply, Function.comp_apply, coe_equivariantPointsHom_apply]

/-- The factor `i` of the point of a tuple `γ` is the point of `γ i`. -/
theorem iteratedTensorProductPointsMulEquiv_equivariantPointsPiHom (γ : ι → Δ) (i : ι) :
    letI := (gaugeAction _ φ hφ (𝟙 _) η e).toComoduleAlgebra
    iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k A)
        (fun _ : ι ↦ _root_.CommHopfAlgCat.of k K)
        (equivariantPointsPiHom φ hφ η e π s hs hc ι γ :
          WithConv (iteratedTensorProduct k (fun _ : ι ↦ _root_.CommHopfAlgCat.of k K) →ₐ[k] A)) i =
      BialgHom.mapDomain π (c (γ i)) * HopfAlgebra.extendPoint K A (s (η (γ i))) := by
  rw [coe_equivariantPointsPiHom_apply, MulEquiv.apply_symm_apply]

end

end TauCeti.crossedCocycleFunctor
