/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.Algebra.AlgebraicGroup.ConstantMultiplication.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.Category.LieAlgCat.Basic
public import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra

/-!
# The automorphism group scheme of a finite free Lie algebra

Let `b` be a finite basis of a Lie algebra `L` over a commutative ring `R`.
The group scheme of invertible matrices preserving the bracket has coordinate Hopf algebra
`TauCeti.LieAutomorphism.coordinateHopfAlgebra b`. For every commutative `R`-algebra `A`,
its points are the `A`-linear Lie automorphisms of `A ⊗[R] L`. The representing Hopf algebra
uses the existing equations for a group preserving a bilinear multiplication.

* `TauCeti.LieAutomorphism.preserves_toMatrix_iff` identifies the matrix equations with the
  condition of preserving the bracket after extension of scalars.
* `TauCeti.LieAutomorphism.pointsEquiv` gives the Lie equivalence attached to each point.
  `TauCeti.LieAutomorphism.pointsEquiv_mapPoints` gives naturality under coefficient change.
* `TauCeti.LieAutomorphism.pointsMulEquiv` packages this identification as a group isomorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24, on automorphism group schemes of algebras.
-/

public section

open scoped TensorProduct
open CategoryTheory

universe u v w

namespace TauCeti.LieAutomorphism

noncomputable section

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
variable {n : ℕ} (b : Module.Basis (Fin n) R L)

/-- The matrices of left bracket with the basis vectors. -/
def bracketMatrix (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  LinearMap.toMatrix b b (LieAlgebra.ad R L (b i))

/-- Entry in row `j` and column `k` of the matrix of left bracket by `b i`. -/
@[simp] theorem bracketMatrix_apply (i j k : Fin n) :
    bracketMatrix b i j k = b.repr ⁅b i, b k⁆ j := by
  simp [bracketMatrix, LinearMap.toMatrix_apply]

variable (A : Type w) [CommRing A] [Algebra R A]

/-- Left bracket with a scalar-extended basis vector has the scalar-extended structure matrix. -/
theorem toMatrix_ad_baseChange (i : Fin n) :
    LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
      (LieAlgebra.ad A (A ⊗[R] L) ((b.baseChange A) i)) =
        (bracketMatrix b i).map (algebraMap R A) := by
  ext j k
  simp [LinearMap.toMatrix_apply, Algebra.smul_def]

/-- Preserving the structure matrices is equivalent to preserving the Lie bracket. -/
theorem preserves_toMatrix_iff (f : (A ⊗[R] L) →ₗ[A] (A ⊗[R] L)) :
    ConstantMultiplication.Preserves R n (bracketMatrix b)
        (LinearMap.toMatrix (b.baseChange A) (b.baseChange A) f) ↔
      ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  -- In the commutator ring the multiplication being preserved is the Lie bracket.
  exact ConstantMultiplication.preserves_toMatrix_iff (B := CommutatorRing (A ⊗[R] L))
    (tower := LieAlgebra.isScalarTower A (A ⊗[R] L)) (comm := LieAlgebra.smulCommClass A _)
    R n (bracketMatrix b) (b.baseChange A) (toMatrix_ad_baseChange b A) f

/-- Membership in the bracket stabilizer means that the basis linear automorphism preserves
the Lie bracket on the scalar extension. -/
@[simp↓ high] theorem mem_hopfIdealPointsSubgroup_iff (g : Matrix.GeneralLinearGroup (Fin n) A) :
    g ∈ GeneralLinear.hopfIdealPointsSubgroup n
        (ConstantMultiplication.definingHopfIdeal R n (bracketMatrix b)) A ↔
    ∀ x y, (b.baseChange A).matrixLinearEquiv g ⁅x, y⁆ =
      ⁅(b.baseChange A).matrixLinearEquiv g x,
        (b.baseChange A).matrixLinearEquiv g y⁆ := by
  rw [ConstantMultiplication.mem_hopfIdealPointsSubgroup_iff]
  have h := preserves_toMatrix_iff b A ((b.baseChange A).matrixLinearEquiv g).toLinearMap
  rw [Module.Basis.toMatrix_matrixLinearEquiv] at h
  exact h

private def subgroupEquiv :
    GeneralLinear.hopfIdealPointsSubgroup n
      (ConstantMultiplication.definingHopfIdeal R n (bracketMatrix b)) A ≃
      ((A ⊗[R] L) ≃ₗ⁅A⁆ (A ⊗[R] L)) where
  toFun g := { (b.baseChange A).matrixLinearEquiv g.val with
    map_lie' := (mem_hopfIdealPointsSubgroup_iff b A g.val).mp g.property _ _ }
  invFun e := ⟨(b.baseChange A).matrixLinearEquiv.symm e.toLinearEquiv, by
    rw [mem_hopfIdealPointsSubgroup_iff, MulEquiv.apply_symm_apply]
    exact fun x y => e.map_lie x y⟩
  left_inv g := Subtype.ext ((b.baseChange A).matrixLinearEquiv.symm_apply_apply g.val)
  right_inv e := LieEquiv.ext fun x =>
    DFunLike.congr_fun
      ((b.baseChange A).matrixLinearEquiv.apply_symm_apply e.toLinearEquiv) x

/-- Coordinate Hopf algebra of the subgroup of the general linear group preserving the bracket. -/
abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  ConstantMultiplication.coordinateHopfAlgebra R n (bracketMatrix b)

/-- Points are precisely Lie equivalences of the scalar-extended Lie algebra. -/
def pointsEquiv (S : CommAlgCat.{w} R) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S ≃
      ((S ⊗[R] L) ≃ₗ⁅S⁆ (S ⊗[R] L)) :=
  (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n _ S).toEquiv.trans (subgroupEquiv b S)

/-- The matrix of the associated Lie automorphism is the ambient general-linear point. -/
@[simp] theorem toMatrix_pointsEquiv (S : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) :
    LinearMap.toMatrix (b.baseChange S) (b.baseChange S)
        (pointsEquiv b S q).toLinearEquiv.toLinearMap =
      (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n _ S q).val.val :=
  (b.baseChange S).toMatrix_matrixLinearEquiv _

/-- The ambient matrix of the point corresponding to a Lie automorphism is its basis matrix. -/
@[simp↓] theorem hopfIdealPointsSubgroupMulEquiv_pointsEquiv_symm (S : CommAlgCat.{w} R)
    (e : (S ⊗[R] L) ≃ₗ⁅S⁆ (S ⊗[R] L)) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n _ S ((pointsEquiv b S).symm e)).val.val =
      LinearMap.toMatrix (b.baseChange S) (b.baseChange S) e.toLinearEquiv.toLinearMap := by
  rw [← toMatrix_pointsEquiv, Equiv.apply_symm_apply]

/-- Evaluation of the point automorphism uses its ambient matrix in the scalar-extended basis. -/
theorem pointsEquiv_apply (S : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) (x : S ⊗[R] L) :
    pointsEquiv b S q x =
      (b.baseChange S).matrixLinearEquiv
        (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n _ S q).val x := by
  rfl

/-- Multiplication of points corresponds to composition of Lie automorphisms. -/
theorem pointsEquiv_mul_apply (S : CommAlgCat.{w} R)
    (q p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) (x : S ⊗[R] L) :
    pointsEquiv b S (q * p) x = pointsEquiv b S q (pointsEquiv b S p x) := by
  rw [pointsEquiv_apply b S (q * p) x, pointsEquiv_apply b S q _, pointsEquiv_apply b S p x]
  rw [map_mul, Subgroup.coe_mul, map_mul, mul_apply_eq_comp]

/-- Multiplication of points composes their associated Lie automorphisms. -/
@[simp↓] theorem pointsEquiv_mul (S : CommAlgCat.{w} R)
    (q p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) :
    pointsEquiv b S (q * p) = (pointsEquiv b S p).trans (pointsEquiv b S q) :=
  LieEquiv.ext (pointsEquiv_mul_apply b S q p)

private theorem toMatrix_pointsEquiv_mapPoints {S T : CommAlgCat.{w} R} (φ : S ⟶ T)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) :
    LinearMap.toMatrix (b.baseChange T) (b.baseChange T)
      (pointsEquiv b T (HopfAlgebra.mapPoints φ q)).toLinearEquiv.toLinearMap =
      (LinearMap.toMatrix (b.baseChange S) (b.baseChange S)
        (pointsEquiv b S q).toLinearEquiv.toLinearMap).map φ.hom := by
  rw [toMatrix_pointsEquiv, toMatrix_pointsEquiv,
    GeneralLinear.hopfIdealPointsSubgroupMulEquiv_mapPoints,
    GeneralLinear.coe_mapHopfIdealPointsSubgroup]
  ext i j
  exact Matrix.GeneralLinearGroup.map_apply _ i j _

/-- Coefficient change intertwines the two Lie automorphisms on every tensor. -/
theorem pointsEquiv_mapPoints {S T : CommAlgCat.{w} R} (φ : S ⟶ T)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) (x : S ⊗[R] L) :
    pointsEquiv b T (HopfAlgebra.mapPoints φ q)
        (LieAlgebra.ExtendScalars.map φ.hom (LieHom.id : L →ₗ⁅R⁆ L) x) =
      LieAlgebra.ExtendScalars.map φ.hom (LieHom.id : L →ₗ⁅R⁆ L) (pointsEquiv b S q x) := by
  apply (b.baseChange T).repr.injective
  ext i
  have h₁ := congrFun (LinearMap.toMatrix_mulVec_repr (b.baseChange S) (b.baseChange S)
    (pointsEquiv b S q).toLinearEquiv.toLinearMap x) i
  have h₂ := congrFun (LinearMap.toMatrix_mulVec_repr (b.baseChange T) (b.baseChange T)
    (pointsEquiv b T (HopfAlgebra.mapPoints φ q)).toLinearEquiv.toLinearMap
      (LieAlgebra.ExtendScalars.map φ.hom (LieHom.id : L →ₗ⁅R⁆ L) x)) i
  rw [toMatrix_pointsEquiv_mapPoints] at h₂
  simp only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv] at h₁ h₂
  have coord (z : S ⊗[R] L) (j : Fin n) :
      (b.baseChange T).repr (LieAlgebra.ExtendScalars.map φ.hom (LieHom.id : L →ₗ⁅R⁆ L) z) j =
        φ ((b.baseChange S).repr z j) := by
    rw [LieAlgebra.ExtendScalars.map_apply]
    exact (b.map_baseChange_repr φ.hom.toLinearMap z j).symm
  rw [coord, ← h₁, ← h₂]
  refine Eq.trans ?_ (φ.hom.toRingHom.map_mulVec _ _ i).symm
  exact congrArg (fun v ↦ Matrix.mulVec _ v i) (funext (coord x))

/-- A group isomorphism to automorphisms of the Lie algebra object. -/
def pointsMulEquiv (S : CommAlgCat.{w} R) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S ≃*
      CategoryTheory.Aut (LieAlgCat.of S (S ⊗[R] L)) where
  toFun q := .of (pointsEquiv b S q).toLieAlgCatIso
  invFun e := (pointsEquiv b S).symm e.asIso.toLieEquiv
  left_inv q := by simp
  right_inv e := by
    apply CategoryTheory.Aut.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact CategoryTheory.Iso.toLieEquiv_toLieAlgCatIso e.asIso
  map_mul' q p := by
    apply CategoryTheory.Aut.ext
    rw [pointsEquiv_mul, Aut.mul_asIso]
    exact LieEquiv.toLieAlgCatIso_trans _ _

/-- The categorical isomorphism of a point is the one induced by its Lie equivalence. -/
@[simp] theorem pointsMulEquiv_apply_asIso (S : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) :
    (pointsMulEquiv b S q).asIso = (pointsEquiv b S q).toLieAlgCatIso := by
  rfl

/-- Forgetting the categorical packaging recovers the Lie equivalence on points. -/
@[simp]
theorem pointsMulEquiv_toLieEquiv (S : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) :
    (pointsMulEquiv b S q).asIso.toLieEquiv = pointsEquiv b S q := by
  rw [pointsMulEquiv_apply_asIso, LieEquiv.toLieAlgCatIso_toLieEquiv]

/-- The inverse multiplicative equivalence forgets the categorical packaging. -/
@[simp↓] theorem pointsMulEquiv_symm_apply (S : CommAlgCat.{w} R)
    (e : CategoryTheory.Aut (LieAlgCat.of S (S ⊗[R] L))) :
    (pointsMulEquiv b S).symm e = (pointsEquiv b S).symm e.asIso.toLieEquiv := by
  rfl

/-- The identity point acts as the identity Lie equivalence. -/
@[simp↓] theorem pointsEquiv_one (S : CommAlgCat.{w} R) :
    pointsEquiv b S 1 = LieEquiv.refl := by
  rw [← pointsMulEquiv_toLieEquiv, map_one, Aut.one_asIso]
  exact LieEquiv.ext (fun x ↦ Iso.toLieEquiv_apply _ x)

/-- The inverse point acts by the inverse Lie equivalence. -/
@[simp↓] theorem pointsEquiv_inv (S : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) S) :
    pointsEquiv b S q⁻¹ = (pointsEquiv b S q).symm := by
  rw [← pointsMulEquiv_toLieEquiv b S q⁻¹, map_inv, Aut.inv_asIso,
    ← pointsMulEquiv_toLieEquiv b S q]
  apply LieEquiv.ext
  intro x
  exact (Iso.toLieEquiv_apply _ x).trans (Iso.toLieEquiv_symm_apply _ x).symm

end

end TauCeti.LieAutomorphism
