/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.GroupTheory.Solvable.Basic

/-!
# Geometric solvability of affine groups

For a commutative Hopf algebra `H` over a field `k`, this file records the geometric-points
solvability condition: the convolution group of `AlgebraicClosure k`-valued points of `H` is a
solvable abstract group. Smoothness and finite type are deliberately not built into this property;
consumers must state them separately when interpreting it as the classical notion of a solvable
algebraic group.

The property is invariant under coordinate-Hopf-algebra isomorphisms. It is preserved by closed
subgroups, represented contravariantly by surjective coordinate morphisms, and a product has the
property exactly when both factors do. These are the first subgroup-calculus operations needed for
Lie--Kolchin theory and the construction of the solvable radical.

## Main declarations

* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty`: solvability of the geometric point
  group.
* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed`: over an algebraically
  closed field, solvability of rational points implies geometric solvability.
* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty.isSolvable`: geometric solvability
  implies solvability of rational points.
* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm`: commutative affine
  groups have solvable geometric points.
* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty_of_surjective`: closure under closed
  subgroups.
* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty_tensorProduct_iff`: solvability of a
  product is equivalent to solvability of both factors.
* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty_iteratedTensorProduct_iff`: the same for a
  finite product.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

universe u v w

/-- The object property asserting that the group of algebraic-closure-valued points of a
commutative Hopf algebra is solvable.

This property packages only the geometric-points condition. In applications to classical
algebraic groups, finite type and smoothness are separate hypotheses. -/
def geometricallySolvablePointsCommHopfAlgProperty (k : Type u) [Field k] :
    ObjectProperty (CommHopfAlgCat.{v} k) :=
  fun H ↦ Group.IsSolvable (WithConv (H →ₐ[k] AlgebraicClosure k))

/-- Membership in the geometric-points solvability property means that the convolution group of
points over an algebraic closure is solvable. -/
@[simp]
theorem geometricallySolvablePointsCommHopfAlgProperty_iff
    (k : Type u) [Field k] (H : CommHopfAlgCat.{v} k) :
    geometricallySolvablePointsCommHopfAlgProperty k H ↔
      Group.IsSolvable (WithConv (H →ₐ[k] AlgebraicClosure k)) :=
  Iff.rfl

/-- Over an algebraically closed field, solvability of rational points implies geometric
solvability. No finite-type or smoothness hypothesis is needed. -/
theorem geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] (H : CommHopfAlgCat.{v} k)
    [Group.IsSolvable (WithConv (H →ₐ[k] k))] :
    geometricallySolvablePointsCommHopfAlgProperty k H := by
  rw [geometricallySolvablePointsCommHopfAlgProperty_iff]
  let φ : AlgebraicClosure k →ₐ[k] k := IsAlgClosed.lift
  exact Group.isSolvable_of_isSolvable_injective
    (f := AlgHom.mapValue (R := k) (H := H) φ)
    (AlgHom.mapValue_injective (R := k) (H := H) (φ := φ) φ.injective)

/-- Geometric solvability implies solvability of rational points: the rational point group embeds
into the algebraic-closure-valued point group. -/
theorem geometricallySolvablePointsCommHopfAlgProperty.isSolvable
    {k : Type u} [Field k] {H : CommHopfAlgCat.{v} k}
    (h : geometricallySolvablePointsCommHopfAlgProperty k H) :
    Group.IsSolvable (WithConv (H →ₐ[k] k)) :=
  let _ : Group.IsSolvable (WithConv (H →ₐ[k] AlgebraicClosure k)) := h
  Group.isSolvable_of_isSolvable_injective
    (AlgHom.mapValue_injective (Algebra.ofId k (AlgebraicClosure k)).injective)

/-- A cocommutative coordinate Hopf algebra has solvable geometric points.

Cocommutativity makes the convolution group of points commutative over every commutative value
algebra, so in particular its algebraic-closure-valued point group is solvable. -/
theorem geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm
    (k : Type u) [Field k] (H : CommHopfAlgCat.{v} k)
    [Coalgebra.IsCocomm k H] :
    geometricallySolvablePointsCommHopfAlgProperty k H := by
  rw [geometricallySolvablePointsCommHopfAlgProperty_iff]
  exact Group.isSolvable_of_comm mul_comm

/-- Geometric-points solvability is invariant under isomorphisms of commutative Hopf algebras. -/
instance (k : Type u) [Field k] :
    (geometricallySolvablePointsCommHopfAlgProperty k :
      ObjectProperty (CommHopfAlgCat.{v} k)).IsClosedUnderIsomorphisms where
  of_iso {H K} e hH := by
    rw [geometricallySolvablePointsCommHopfAlgProperty_iff] at hH ⊢
    let e' : H ≃ₐc[k] K := CommHopfAlgCat.ofIso e
    let _ : Group.IsSolvable (WithConv (H →ₐ[k] AlgebraicClosure k)) := hH
    exact Group.isSolvable_of_isSolvable_injective
      (f := (BialgEquiv.mapDomainMulEquiv (A := AlgebraicClosure k) e').toMonoidHom)
      (BialgEquiv.mapDomainMulEquiv (A := AlgebraicClosure k) e').injective

/-- Geometric-points solvability descends along a surjective coordinate Hopf-algebra morphism.

Contravariantly, the target coordinate algebra represents a closed subgroup of the source affine
group. Its geometric point group embeds into the solvable point group of the ambient object. -/
theorem geometricallySolvablePointsCommHopfAlgProperty_of_surjective
    (k : Type u) [Field k] {H K : CommHopfAlgCat.{v} k}
    (f : H ⟶ K) (hf : Function.Surjective f.hom)
    (hH : geometricallySolvablePointsCommHopfAlgProperty k H) :
    geometricallySolvablePointsCommHopfAlgProperty k K := by
  rw [geometricallySolvablePointsCommHopfAlgProperty_iff] at hH ⊢
  let _ : Group.IsSolvable (WithConv (H →ₐ[k] AlgebraicClosure k)) := hH
  exact Group.isSolvable_of_isSolvable_injective
    (f := BialgHom.mapDomain (H₁ := H) (H₂ := K) (A := AlgebraicClosure k) f.hom)
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_injective_of_surjective f hf
      (CommAlgCat.of k (AlgebraicClosure k)))

/-- The closed subgroup cut out by a Hopf ideal has solvable geometric points whenever the
ambient affine group does. -/
theorem geometricallySolvablePointsCommHopfAlgProperty_quotient
    (k : Type u) [Field k] (H : CommHopfAlgCat.{v} k) (I : HopfIdeal k H)
    (hH : geometricallySolvablePointsCommHopfAlgProperty k H) :
    geometricallySolvablePointsCommHopfAlgProperty k (CommHopfAlgCat.quotient H I) := by
  apply geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
    (CommHopfAlgCat.mkQuotient H I) _ hH
  exact Ideal.Quotient.mkₐ_surjective k I.toIdeal

/-- The tensor-product coordinate algebra has solvable geometric points exactly when both
factors do. Contravariantly, this is closure and reflection of solvability by direct products of
affine groups. -/
theorem geometricallySolvablePointsCommHopfAlgProperty_tensorProduct_iff
    (k : Type u) [Field k] (H K : CommHopfAlgCat.{v} k) :
    geometricallySolvablePointsCommHopfAlgProperty k
        (CommHopfAlgCat.of k (H ⊗[k] K)) ↔
      geometricallySolvablePointsCommHopfAlgProperty k H ∧
        geometricallySolvablePointsCommHopfAlgProperty k K := by
  rw [geometricallySolvablePointsCommHopfAlgProperty_iff,
    geometricallySolvablePointsCommHopfAlgProperty_iff,
    geometricallySolvablePointsCommHopfAlgProperty_iff]
  let e := AffineGroup.Product.pointsMulEquiv
    (R := k) (H₁ := (H : Type v)) (H₂ := (K : Type v))
    (A := AlgebraicClosure k)
  let f :
      WithConv (((H : Type v) ⊗[k] (K : Type v)) →ₐ[k] AlgebraicClosure k) →*
        WithConv (H →ₐ[k] AlgebraicClosure k) ×
          WithConv (K →ₐ[k] AlgebraicClosure k) :=
    e.toMonoidHom
  have hf_injective : Function.Injective f := e.injective
  let finv :
      (WithConv (H →ₐ[k] AlgebraicClosure k) ×
          WithConv (K →ₐ[k] AlgebraicClosure k)) →*
        WithConv (((H : Type v) ⊗[k] (K : Type v)) →ₐ[k] AlgebraicClosure k) :=
    e.symm.toMonoidHom
  have hfinv_injective : Function.Injective finv := e.symm.injective
  constructor
  · intro h
    let _ : Group.IsSolvable
        (WithConv (((H : Type v) ⊗[k] (K : Type v)) →ₐ[k] AlgebraicClosure k)) := h
    let hprod : Group.IsSolvable
        (WithConv (H →ₐ[k] AlgebraicClosure k) ×
          WithConv (K →ₐ[k] AlgebraicClosure k)) :=
      Group.isSolvable_of_isSolvable_injective
        (G := WithConv (H →ₐ[k] AlgebraicClosure k) ×
          WithConv (K →ₐ[k] AlgebraicClosure k))
        (G' := WithConv (((H : Type v) ⊗[k] (K : Type v)) →ₐ[k] AlgebraicClosure k))
        (f := finv) hfinv_injective
    exact isSolvable_prod_iff.mp hprod
  · rintro ⟨hH, hK⟩
    let _ : Group.IsSolvable (WithConv (H →ₐ[k] AlgebraicClosure k)) := hH
    let _ : Group.IsSolvable (WithConv (K →ₐ[k] AlgebraicClosure k)) := hK
    exact Group.isSolvable_of_isSolvable_injective
      (G := WithConv (((H : Type v) ⊗[k] (K : Type v)) →ₐ[k] AlgebraicClosure k))
      (G' := WithConv (H →ₐ[k] AlgebraicClosure k) ×
        WithConv (K →ₐ[k] AlgebraicClosure k))
      (f := f) hf_injective

/-- A finite product of affine groups has solvable geometric points exactly when every factor
does. -/
theorem geometricallySolvablePointsCommHopfAlgProperty_iteratedTensorProduct_iff {k : Type u}
    [Field k] {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{max u w} k} :
    geometricallySolvablePointsCommHopfAlgProperty k
        (CommHopfAlgCat.iteratedTensorProduct.{u, w} k H) ↔
      ∀ i, geometricallySolvablePointsCommHopfAlgProperty k (H i) := by
  classical
  let e := CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, u, w} k
    (CommAlgCat.of k (AlgebraicClosure k)) H
  simp only [geometricallySolvablePointsCommHopfAlgProperty_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · exact Group.isSolvable_of_isSolvable_injective
      (f := e.symm.toMonoidHom.comp
        (MonoidHom.mulSingle (fun i ↦ WithConv (H i →ₐ[k] AlgebraicClosure k)) i))
      (e.symm.injective.comp (Pi.mulSingle_injective
        (M := fun i ↦ WithConv (H i →ₐ[k] AlgebraicClosure k)) i))
  · exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

end TauCeti
