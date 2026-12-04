/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# Matrix points of finite symplectic products

The product of a finite family of symplectic groups represents tuples of symplectic matrices
over any coefficient algebra. Restriction along a coordinate inclusion evaluates a tuple at
that factor. A tuple belongs to a closed subgroup precisely when its point kills the defining ideal.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.Symplectic.Product

open FiniteTypeCommHopfAlgCat (iteratedTensorProduct iteratedTensorProductPointsMulEquiv
  iteratedTensorProductPointsMulEquiv_apply includeFactor pointsFunctor)

/-- The actual affine coordinate Hopf algebra of the family of symplectic groups. -/
noncomputable abbrev coordinateHopfAlgebra (R : Type u) [CommRing R] {ι : Type*} [Finite ι]
    (m : ι → ℕ) :=
  (iteratedTensorProduct R fun i =>
    FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m i))).obj

/-- The homomorphism of coordinate algebras representing projection to the specified factor. -/
noncomputable abbrev coordinateInclusion (R : Type u) [CommRing R] {ι : Type*} [Finite ι]
    (m : ι → ℕ)
    (i : ι) : Symplectic.coordinateHopfAlgebra R (m i) ⟶ coordinateHopfAlgebra R m :=
  (includeFactor R (fun j =>
    FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m j))) i).hom

/-- Points of the symplectic product over every commutative coefficient algebra. -/
noncomputable def pointsMulEquiv (R : Type u) [CommRing R] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (A : Type v) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A) ≃*
      (∀ i, GLSymplecticFin (m i) A) :=
  (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A)
    (fun i => FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m i)))).trans
      (MulEquiv.piCongrRight fun i => Symplectic.pointsMulEquiv R (m i))

private theorem pointsMulEquiv_apply_eq (R : Type u) [CommRing R] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (A : Type v) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A)) (i : ι) :
    pointsMulEquiv R m A p i = Symplectic.pointsMulEquiv R (m i) (A := A)
      (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun j =>
        FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m j))) p i) := rfl

/-- Each matrix in the tuple is the symplectic point obtained by restriction to its factor. -/
@[simp] theorem pointsMulEquiv_apply (R : Type u) [CommRing R] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (A : Type v) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A))
    (i : ι) :
    pointsMulEquiv R m A p i = Symplectic.pointsMulEquiv R (m i) (A := A)
      (BialgHom.mapDomain (coordinateInclusion R m i).hom p) := by
  rw [pointsMulEquiv_apply_eq]
  apply congrArg (Symplectic.pointsMulEquiv R (m i) (A := A))
  rw [iteratedTensorProductPointsMulEquiv_apply]
  apply WithConv.ofConv_injective
  ext x
  rw [FiniteTypeCommHopfAlgCat.pointsFunctor_map_app_apply_apply,
    BialgHom.mapDomain_apply_apply, Quiver.Hom.unop_op]

/-- The point associated to a matrix tuple restricts to the point of its specified matrix. -/
@[simp↓] theorem mapDomain_pointsMulEquiv_symm (R : Type u) [CommRing R] {ι : Type*} [Finite ι]
    (m : ι → ℕ) (A : Type v) [CommRing A] [Algebra R A] (g : ∀ i, GLSymplecticFin (m i) A)
    (i : ι) :
    BialgHom.mapDomain (coordinateInclusion R m i).hom ((pointsMulEquiv R m A).symm g) =
      (Symplectic.pointsMulEquiv R (m i) (A := A)).symm (g i) := by
  apply (Symplectic.pointsMulEquiv R (m i) (A := A)).injective
  rw [← pointsMulEquiv_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Mapping coefficient algebras acts on symplectic product points by the corresponding
entrywise matrix maps in every coordinate. -/
theorem pointsMulEquiv_mapValue (R : Type u) [CommRing R] {ι : Type*} [Finite ι] (m : ι → ℕ)
    {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A))
    (i : ι) :
    pointsMulEquiv R m B (AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ p) i =
      GLSymplecticFin.map (m i) A (φ : A →+* B) (pointsMulEquiv R m A p i) := by
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply, BialgHom.mapDomain_mapValue_apply,
    Symplectic.pointsMulEquiv_mapValue]

/-- The subgroup of actual symplectic matrix tuples cut out by a Hopf ideal of the product. -/
noncomputable def matrixSubgroup (k : Type u) [CommRing k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (K : Type v) [CommRing K] [Algebra k K] :
    Subgroup (∀ i, GLSymplecticFin (m i) K) :=
  (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m) I (CommAlgCat.of k K)).map
    (pointsMulEquiv k m K).toMonoidHom

/-- The subgroup of matrices is the image of the point subgroup under the matrix equivalence. -/
theorem matrixSubgroup_def (k : Type u) [CommRing k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (A : Type v) [CommRing A] [Algebra k A] :
    matrixSubgroup k m I A =
      (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m) I (CommAlgCat.of k A)).map
        (pointsMulEquiv k m A).toMonoidHom := by
  rfl

/-- A tuple belongs to the subgroup exactly when its corresponding point kills the defining
ideal. -/
@[simp] theorem mem_matrixSubgroup_iff (k : Type u) [CommRing k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (A : Type v) [CommRing A] [Algebra k A]
    (g : ∀ i, GLSymplecticFin (m i) A) :
    g ∈ matrixSubgroup k m I A ↔ ∀ x ∈ I, ((pointsMulEquiv k m A).symm g).ofConv x = 0 := by
  rw [matrixSubgroup, Subgroup.mem_map_equiv, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]

/-- The projected subgroup is the matrix realization of the pointwise image of the
corresponding morphism from the closed subgroup to its factor. -/
theorem map_eval_matrixSubgroup (k : Type*) [CommRing k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (A : Type*) [CommRing A] [Algebra k A]
    (i : ι) :
    (matrixSubgroup k m I A).map (Pi.evalMonoidHom _ i) =
      (BialgHom.mapDomain (A := A)
        ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k m) I).hom.comp
          (coordinateInclusion k m i).hom)).range.map
          (Symplectic.pointsMulEquiv k (m i) (A := A)).toMonoidHom := by
  let H := coordinateHopfAlgebra k m
  let q := (CommHopfAlgCat.mkQuotient H I).hom
  let π := (coordinateInclusion k m i).hom
  let e := Symplectic.pointsMulEquiv k (m i) (A := A)
  have hπ : (Pi.evalMonoidHom _ i).comp (pointsMulEquiv k m A).toMonoidHom =
      e.toMonoidHom.comp (BialgHom.mapDomain (A := A) π) :=
    MonoidHom.ext fun p ↦ pointsMulEquiv_apply k m A p i
  have hq : (BialgHom.mapDomain (A := A) q).range =
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k A) :=
    SetLike.coe_injective (CommHopfAlgCat.range_mapDomain_mkQuotient H I (A := A))
  unfold matrixSubgroup
  rw [Subgroup.map_map, hπ, BialgHom.mapDomain_comp, MonoidHom.range_comp,
    hq, Subgroup.map_map]

end TauCeti.Symplectic.Product
