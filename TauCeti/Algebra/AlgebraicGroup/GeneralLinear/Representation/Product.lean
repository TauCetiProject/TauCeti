/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
public import TauCeti.Algebra.Lie.Pi.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.IteratedTensorProduct
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Representation
import TauCeti.Algebra.AlgebraicGroup.Tangent.IteratedTensorProduct
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance

/-!
# Algebraic representations of `∏ᵢ GLₙᵢ` on tuples of matrices

Let `n i`, for `i : ι`, be a finite family of natural numbers. An algebraic representation `ρ` of
the product `∏ᵢ GLₙᵢ` over a commutative ring `R` is a comodule `M` over the coordinate Hopf algebra
of the product, the tensor product of the coordinate Hopf algebras of the factors. This file reads
it on matrices: a tuple `g` of invertible matrices acts on `M` by `ρ(g)`, and a tuple `X` of
matrices acts by the differential `dρ(X)`. The two actions satisfy

* `ρ(g) dρ(X) ρ(g)⁻¹ = dρ(g X g⁻¹)`;
* `dρ(X)` is nilpotent when every `X i` is nilpotent and `M` is finitely generated, with no
  hypothesis on the characteristic;
* `ρ(exp(tX)) = exp(t dρ(X))` over a `ℚ`-algebra, when every `X i` and `dρ(X)` are nilpotent;
* over a perfect field, `ρ(g)` is semisimple when every `g i` is.

A representation of one factor `GLₙᵢ` is a representation of the product through the projection.
This is the case of a product of the theory of
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation`.

The coordinate algebra of `∏ᵢ GLₙᵢ` is also presented as a localized polynomial ring, by
`TauCeti.GeneralLinear.Product.CoordinateRing`. The tensor product is used here because it carries
the Hopf algebra structure.

## Main definitions

* `TauCeti.GeneralLinear.coordinateHopfAlgebraPi`: the coordinate Hopf algebra of `∏ᵢ GLₙᵢ`.
* `TauCeti.GeneralLinear.matrixTuplePoint`: the point of `∏ᵢ GLₙᵢ` given by invertible matrices.
* `TauCeti.GeneralLinear.standardFactorComodule`: the standard representation of a factor.
* `TauCeti.GeneralLinear.matrixActionPi`: the action `g ↦ ρ(g)` of tuples of invertible matrices.
* `TauCeti.GeneralLinear.matrixDifferentialPi`: the action `X ↦ dρ(X)` of tuples of matrices.

## Main results

* `TauCeti.GeneralLinear.matrixActionPi_mul_matrixDifferentialPi_mul`: compatibility with
  conjugation.
* `TauCeti.GeneralLinear.isNilpotent_matrixDifferentialPi`: `dρ` preserves nilpotence.
* `TauCeti.GeneralLinear.matrixActionPi_expSMulHom`: `ρ(exp(tX)) = exp(t dρ(X))`.
* `TauCeti.GeneralLinear.isSemisimple_matrixActionPi`: `ρ` preserves semisimplicity.
* `TauCeti.GeneralLinear.matrixActionPi_corestrict_includeFactor`,
  `.matrixDifferentialPi_corestrict_includeFactor`: representations of one factor.
* `TauCeti.GeneralLinear.matrixActionPi_corestrict_desc`, `.matrixDifferentialPi_corestrict_desc`:
  the actions of a composite `∏ᵢ GLₙᵢ → ∏ⱼ GLₘⱼ → GL(M')`.
* `TauCeti.GeneralLinear.matrixActionPi_prod`, `.matrixActionPi_tensor`, `.matrixActionPi_dual` and
  the corresponding statements for `matrixDifferentialPi`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
-/

public section

noncomputable section

namespace TauCeti.GeneralLinear

open _root_.CommHopfAlgCat CategoryTheory Comodule WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {n : ι → ℕ}

variable (R n) in
/-- The coordinate Hopf algebra of the product `∏ᵢ GLₙᵢ` of a finite family of general linear
groups: the tensor product of the coordinate Hopf algebras of the factors. -/
abbrev coordinateHopfAlgebraPi : CommHopfAlgCat.{u} R :=
  iteratedTensorProduct.{u, u} R fun i ↦ coordinateHopfAlgebra R (n i)

variable (R n) in
/-- The coordinate map of the projection `∏ᵢ GLₙᵢ → GLₙᵢ` to the factor `i`. -/
abbrev includeGLFactor (i : ι) : coordinateHopfAlgebra R (n i) ⟶ coordinateHopfAlgebraPi R n :=
  includeFactor.{u, u} R (fun i ↦ coordinateHopfAlgebra R (n i)) i

/-! ### Tuples of matrices as points and as tangent vectors -/

section Points

/-- The point of `∏ᵢ GLₙᵢ` given by a tuple of invertible matrices. -/
def matrixTuplePoint :
    (∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) ≃*
      WithConv (coordinateHopfAlgebraPi R n →ₐ[R] R) :=
  (MulEquiv.piCongrRight fun i ↦ (pointsMulEquiv (R := R) (A := R) (n i)).symm).trans
    (iteratedTensorProductPointsMulEquiv.{u, u, u} R (CommAlgCat.of R R)
      fun i ↦ coordinateHopfAlgebra R (n i)).symm

/-- The image of the point of a tuple in the factor `GLₙᵢ` is the point of the matrix at `i`. -/
@[simp↓]
theorem mapDomain_includeFactor_matrixTuplePoint
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) (i : ι) :
    BialgHom.mapDomain (includeGLFactor R n i).hom
      (matrixTuplePoint g) = generalLinearToPoint (n i) (g i) :=
  (mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R R) _ _ i).trans
    (pointsMulEquiv_symm_apply _ _)

/-- A point of `∏ᵢ GLₙᵢ` is the point of a tuple `g` as soon as its image in each factor is the
point of `g i`. -/
theorem eq_matrixTuplePoint {p : WithConv (coordinateHopfAlgebraPi R n →ₐ[R] R)}
    {g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R}
    (h : ∀ i, BialgHom.mapDomain (includeGLFactor R n i).hom p =
      generalLinearToPoint (n i) (g i)) : p = matrixTuplePoint g := by
  refine WithConv.ofConv_injective (iteratedTensorProduct_algHom_ext fun i x ↦ ?_)
  have hx := congrArg (fun p ↦ p.ofConv x)
    ((h i).trans (mapDomain_includeFactor_matrixTuplePoint g i).symm)
  rwa [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply] at hx

/-- The tangent vector to `∏ᵢ GLₙᵢ` at the identity given by a tuple of matrices, as an isomorphism
of Lie algebras. -/
def matrixTupleTangent :
    (∀ i, Matrix (Fin (n i)) (Fin (n i)) R) ≃ₗ⁅R⁆
      Derivation R (coordinateHopfAlgebraPi R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebraPi R n) R) :=
  LieEquiv.trans
    { LinearEquiv.piCongrRight fun i ↦
        (tangentLieEquivMatrix (R := R) (B := R) (n i)).symm.toLinearEquiv with
      map_lie' := funext fun i ↦
        LieEquiv.map_lie (tangentLieEquivMatrix (R := R) (B := R) (n i)).symm _ _ }
    (derivationPiLieEquiv.{u, u} R (fun i ↦ coordinateHopfAlgebra R (n i)) R).symm

/-- The image of the tangent vector of a tuple in the Lie algebra of the factor `GLₙᵢ` is the
tangent vector of the matrix at `i`. -/
@[simp]
theorem derivationComp_includeFactor_matrixTupleTangent
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (i : ι) :
    derivationComp (includeGLFactor R n i).hom
      (matrixTupleTangent X) = (tangentLieEquivMatrix (R := R) (B := R) (n i)).symm (X i) :=
  derivationComp_includeFactor_derivationPiLieEquiv_symm R _ R _ i

/-- The components of the tangent vector of a tuple have the given matrices. -/
theorem tangentMatrix_derivationComp_includeFactor_matrixTupleTangent
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (i : ι) :
    tangentMatrix (n i) (derivationComp
      (includeGLFactor R n i).hom (matrixTupleTangent X)) =
        X i := by
  rw [derivationComp_includeFactor_matrixTupleTangent, ← tangentLieEquivMatrix_apply,
    LieEquiv.apply_symm_apply]

/-- A tangent vector to `∏ᵢ GLₙᵢ` is the one of a tuple `X` as soon as its components have the
matrices `X i`. -/
theorem eq_matrixTupleTangent
    {d : Derivation R (coordinateHopfAlgebraPi R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebraPi R n) R)}
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R}
    (h : ∀ i, tangentMatrix (n i) (derivationComp
      (includeGLFactor R n i).hom d) = X i) :
    d = matrixTupleTangent X :=
  derivation_ext_of_includeFactor fun i ↦ by
    rw [derivationComp_includeFactor_matrixTupleTangent, ← h i, ← tangentLieEquivMatrix_apply,
      LieEquiv.symm_apply_apply]

/-- Conjugation by the point of a tuple `g` is componentwise conjugation by the matrices `g i`. -/
private theorem adDerivation_matrixTupleTangent (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R)
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    Derivation.adDerivation R ((Bialgebra.CounitAlgebra.pointsMulEquiv R
        (coordinateHopfAlgebraPi R n) R).symm (matrixTuplePoint g)) (matrixTupleTangent X) =
      matrixTupleTangent fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) R) * X i *
        (((g i)⁻¹ : Matrix.GeneralLinearGroup (Fin (n i)) R) :
          Matrix (Fin (n i)) (Fin (n i)) R) := by
  refine eq_matrixTupleTangent fun i ↦ ?_
  have hg : counitPointsMulEquiv (n i) (BialgHom.mapDomain
      (A := Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R (n i)) R)
      (includeGLFactor R n i).hom
      ((Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebraPi R n) R).symm
        (matrixTuplePoint g))) = g i := by
    ext j k
    rw [counitPointsMulEquiv_eq_pointsMulEquiv,
      ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
      Bialgebra.CounitAlgebra.pointsMulEquiv_mapDomain, MulEquiv.apply_symm_apply,
      mapDomain_includeFactor_matrixTuplePoint, ← pointsMulEquiv_symm_apply,
      MulEquiv.apply_symm_apply]
  rw [derivationComp_adDerivation, tangentMatrix_adDerivation, hg,
    tangentMatrix_derivationComp_includeFactor_matrixTupleTangent]

/-- The invariant vector field of a tuple of nilpotent matrices is locally nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_matrixTupleTangent_eq_zero
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (hX : ∀ i, IsNilpotent (X i))
    (x : coordinateHopfAlgebraPi R n) :
    ∃ m, (Bialgebra.leftInvariantDerivation (matrixTupleTangent X))^[m] x = 0 :=
  exists_iterate_leftInvariantDerivation_eq_zero_iff_forall.2 (fun i ↦
    exists_iterate_leftInvariantDerivation_eq_zero (n i) _ (by
      rw [tangentMatrix_derivationComp_includeFactor_matrixTupleTangent]
      exact hX i)) x

/-- **The exponential of a tuple of nilpotent matrices is componentwise.** -/
theorem expPointAt_matrixTupleTangent [Algebra ℚ R] [Algebra ℚ (coordinateHopfAlgebraPi R n)]
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (hX : ∀ i, IsNilpotent (X i)) (t : R) :
    Bialgebra.expPointAt (matrixTupleTangent X)
        (exists_iterate_leftInvariantDerivation_matrixTupleTangent_eq_zero hX) t =
      matrixTuplePoint fun i ↦ expSMulHom R (hX i) (Multiplicative.ofAdd t) := by
  refine eq_matrixTuplePoint fun i ↦ ?_
  let : Algebra ℚ (coordinateHopfAlgebra R (n i)) := Algebra.compHom _ (algebraMap ℚ R)
  have hXi := tangentMatrix_derivationComp_includeFactor_matrixTupleTangent X i
  have hN : IsNilpotent (tangentMatrix (n i) (derivationComp
      (includeGLFactor R n i).hom (matrixTupleTangent X))) :=
    hXi ▸ hX i
  rw [BialgHom.mapDomain_expPointAt _ _ _
    (exists_iterate_leftInvariantDerivation_eq_zero (n i) _ hN)]
  apply (pointsMulEquiv (R := R) (n i)).injective
  rw [pointsMulEquiv_expPointAt (n i) _ _ hN t, ← pointsMulEquiv_symm_apply,
    MulEquiv.apply_symm_apply]
  refine Units.ext ?_
  rw [coe_expSMulHom, coe_expSMulHom, Algebra.algebraMap_self, RingHom.mapMatrix_id,
    RingHom.id_apply, hXi]

end Points

section Action

variable (M : Type*) [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebraPi R n) M]

/-- The action `g ↦ ρ(g)` of tuples of invertible matrices on an algebraic representation of
`∏ᵢ GLₙᵢ`. -/
def matrixActionPi : (∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) →* Module.End R M :=
  (basePointsRepresentation (H := coordinateHopfAlgebraPi R n) M).comp
    matrixTuplePoint.toMonoidHom

/-- A tuple of invertible matrices acts as the point of `∏ᵢ GLₙᵢ` that it names. -/
theorem matrixActionPi_apply (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) :
    matrixActionPi M g =
      basePointsRepresentation (H := coordinateHopfAlgebraPi R n) M (matrixTuplePoint g) :=
  (rfl)

/-- The differential `X ↦ dρ(X)` of an algebraic representation of `∏ᵢ GLₙᵢ`, as a homomorphism of
Lie algebras from tuples of matrices to endomorphisms. -/
def matrixDifferentialPi : (∀ i, Matrix (Fin (n i)) (Fin (n i)) R) →ₗ⁅R⁆ Module.End R M :=
  (differential (R := R) (H := coordinateHopfAlgebraPi R n) (M := M)).comp
    matrixTupleTangent.toLieHom

/-- A tuple of matrices acts as the tangent vector to `∏ᵢ GLₙᵢ` at the identity that it names. -/
theorem matrixDifferentialPi_apply (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    matrixDifferentialPi M X =
      differential (R := R) (H := coordinateHopfAlgebraPi R n) (M := M) (matrixTupleTangent X) :=
  (rfl)

/-- **The differential is equivariant for conjugation**: `ρ(g) dρ(X) ρ(g)⁻¹ = dρ(g X g⁻¹)`. -/
theorem matrixActionPi_mul_matrixDifferentialPi_mul
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R)
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    matrixActionPi M g * matrixDifferentialPi M X * matrixActionPi M g⁻¹ =
      matrixDifferentialPi M fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) R) * X i *
        (((g i)⁻¹ : Matrix.GeneralLinearGroup (Fin (n i)) R) :
          Matrix (Fin (n i)) (Fin (n i)) R) := by
  rw [matrixActionPi_apply, matrixActionPi_apply, matrixDifferentialPi_apply,
    map_inv matrixTuplePoint, basePointsRepresentation_mul_differential_mul,
    adDerivation_matrixTupleTangent, matrixDifferentialPi_apply]

/-- **Intertwining relations pass to a representation**: if `g i * X i = Y i * g i` for every `i`,
then `ρ(g) dρ(X) = dρ(Y) ρ(g)`. -/
theorem matrixActionPi_mul_matrixDifferentialPi_of_mul_eq
    {g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R}
    {X Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R}
    (h : ∀ i, (g i : Matrix (Fin (n i)) (Fin (n i)) R) * X i = Y i * g i) :
    matrixActionPi M g * matrixDifferentialPi M X =
      matrixDifferentialPi M Y * matrixActionPi M g := by
  have key := matrixActionPi_mul_matrixDifferentialPi_mul M g X
  have hY : (fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) R) * X i *
      (((g i)⁻¹ : Matrix.GeneralLinearGroup (Fin (n i)) R) :
        Matrix (Fin (n i)) (Fin (n i)) R)) = Y :=
    funext fun i ↦ by rw [h i, Units.mul_inv_cancel_right]
  rw [hY] at key
  rw [← key, mul_assoc _ _ (matrixActionPi M g), ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- **The differential of a finitely generated algebraic representation preserves nilpotence**, with
no hypothesis on the characteristic. -/
theorem isNilpotent_matrixDifferentialPi [Module.Finite R M]
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (hX : ∀ i, IsNilpotent (X i)) :
    IsNilpotent (matrixDifferentialPi M X) := by
  rw [matrixDifferentialPi_apply]
  exact isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
    (exists_iterate_leftInvariantDerivation_matrixTupleTangent_eq_zero hX)

/-- **An algebraic representation carries exponentials to exponentials**:
`ρ(exp(tX₁), …, exp(tXₖ)) = exp(t dρ(X₁, …, Xₖ))` over a `ℚ`-algebra, for nilpotent matrices such
that `dρ(X)` is nilpotent. The second condition is automatic when `ρ` is finitely generated, by
`isNilpotent_matrixDifferentialPi`. -/
theorem matrixActionPi_expSMulHom [Algebra ℚ R] [Module ℚ M]
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (hX : ∀ i, IsNilpotent (X i))
    (hdX : IsNilpotent (matrixDifferentialPi M X)) (t : R) :
    matrixActionPi M (fun i ↦ expSMulHom R (hX i) (Multiplicative.ofAdd t)) =
      IsNilpotent.exp (t • matrixDifferentialPi M X) := by
  -- `basePointsRepresentation_expPointAt_of_isNilpotent` needs rational scalars on the coordinate
  -- algebra, which inherits them from `R`.
  let : Algebra ℚ (coordinateHopfAlgebraPi R n) := Algebra.compHom _ (algebraMap ℚ R)
  rw [matrixDifferentialPi_apply] at hdX ⊢
  rw [← basePointsRepresentation_expPointAt_of_isNilpotent _
      (exists_iterate_leftInvariantDerivation_matrixTupleTangent_eq_zero hX) hdX t,
    matrixActionPi_apply, expPointAt_matrixTupleTangent]

end Action

section Hom

variable {M M' : Type*} [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebraPi R n) M]
  [AddCommGroup M'] [Module R M'] [Comodule R (coordinateHopfAlgebraPi R n) M']

/-- Morphisms of representations intertwine the actions of tuples of invertible matrices. -/
@[simp]
theorem _root_.TauCeti.Comodule.Hom.map_matrixActionPi
    (f : Hom R (coordinateHopfAlgebraPi R n) M M')
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) (m : M) :
    f (matrixActionPi M g m) = matrixActionPi M' g (f m) := by
  rw [matrixActionPi_apply, matrixActionPi_apply, f.map_basePointsRepresentation]

/-- Morphisms of representations intertwine the differentials. -/
@[simp↓]
theorem _root_.TauCeti.Comodule.Hom.map_matrixDifferentialPi
    (f : Hom R (coordinateHopfAlgebraPi R n) M M') (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R)
    (m : M) : f (matrixDifferentialPi M X m) = matrixDifferentialPi M' X (f m) := by
  rw [matrixDifferentialPi_apply, matrixDifferentialPi_apply, f.map_differential]

end Hom

/-! ### Direct sums, tensor products and duals -/

section Operations

open scoped TensorProduct

variable {M M' : Type*} [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebraPi R n) M]
  [AddCommGroup M'] [Module R M'] [Comodule R (coordinateHopfAlgebraPi R n) M']

/-- A tuple of invertible matrices acts componentwise on a direct sum. -/
theorem matrixActionPi_prod (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) (M × M') := Comodule.Prod
    matrixActionPi (M × M') g = (matrixActionPi M g).prodMap (matrixActionPi M' g) := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) (M × M') := Comodule.Prod
  rw [matrixActionPi_apply, matrixActionPi_apply, matrixActionPi_apply,
    basePointsRepresentation_prod]

/-- A tuple of matrices acts componentwise on a direct sum. -/
theorem matrixDifferentialPi_prod (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) (M × M') := Comodule.Prod
    matrixDifferentialPi (M × M') X =
      (matrixDifferentialPi M X).prodMap (matrixDifferentialPi M' X) := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) (M × M') := Comodule.Prod
  refine LinearMap.ext fun x ↦ ?_
  rw [matrixDifferentialPi_apply, matrixDifferentialPi_apply, matrixDifferentialPi_apply,
    differential_prod, LinearMap.prodMap_apply]

/-- A tuple of invertible matrices acts diagonally on a tensor product. -/
theorem matrixActionPi_tensor (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) (M ⊗[R] M') := tensor _ _ _ _
    matrixActionPi (M ⊗[R] M') g =
      TensorProduct.map (matrixActionPi M g) (matrixActionPi M' g) := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) (M ⊗[R] M') := tensor _ _ _ _
  refine TensorProduct.ext' fun x y ↦ ?_
  rw [matrixActionPi_apply, basePointsRepresentation_tensor_tmul, TensorProduct.map_tmul,
    matrixActionPi_apply, matrixActionPi_apply]

/-- A tuple `X` of matrices acts on a tensor product by `dρ(X) ⊗ 1 + 1 ⊗ dρ'(X)`. -/
theorem matrixDifferentialPi_tensor (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) (M ⊗[R] M') := tensor _ _ _ _
    matrixDifferentialPi (M ⊗[R] M') X =
      (matrixDifferentialPi M X).rTensor M' + (matrixDifferentialPi M' X).lTensor M := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) (M ⊗[R] M') := tensor _ _ _ _
  rw [matrixDifferentialPi_apply, matrixDifferentialPi_apply, matrixDifferentialPi_apply,
    differential_tensor]

variable [Module.Finite R M] [Module.Projective R M]

/-- A tuple of invertible matrices acts on the dual by the transpose of the action of its
inverse. -/
theorem matrixActionPi_dual (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) (Module.Dual R M) := dual _ _ _
    matrixActionPi (Module.Dual R M) g = (matrixActionPi M g⁻¹).dualMap := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) (Module.Dual R M) := dual _ _ _
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  rw [matrixActionPi_apply, basePointsRepresentation_dual_apply, LinearMap.dualMap_apply,
    matrixActionPi_apply, map_inv matrixTuplePoint]

/-- A tuple of matrices acts on the dual by the negative of its transposed action. -/
theorem matrixDifferentialPi_dual (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) (Module.Dual R M) := dual _ _ _
    matrixDifferentialPi (Module.Dual R M) X = -(matrixDifferentialPi M X).dualMap := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) (Module.Dual R M) := dual _ _ _
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  rw [matrixDifferentialPi_apply, matrixDifferentialPi_apply, differential_dual_apply,
    LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]

end Operations

/-! ### Representations of a factor and composites -/

section Factor

variable (M : Type*) [AddCommGroup M] [Module R M] (i : ι)
  [Comodule R (coordinateHopfAlgebra R (n i)) M]

/-- A tuple `g` acts on a representation of the factor `GLₙᵢ` by the matrix `g i`. -/
theorem matrixActionPi_corestrict_includeFactor
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) M :=
      Corestrict (includeGLFactor R n i).hom.toCoalgHom
    matrixActionPi (n := n) M g = matrixAction M (g i) := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) M :=
    Corestrict (includeGLFactor R n i).hom.toCoalgHom
  rw [matrixActionPi_apply, matrixAction_apply, basePointsRepresentation_corestrict,
    mapDomain_includeFactor_matrixTuplePoint]

/-- A tuple `X` acts on a representation of the factor `GLₙᵢ` by the differential at `X i`. -/
theorem matrixDifferentialPi_corestrict_includeFactor
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) M :=
      Corestrict (includeGLFactor R n i).hom.toCoalgHom
    matrixDifferentialPi (n := n) M X = matrixDifferential M (X i) := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) M :=
    Corestrict (includeGLFactor R n i).hom.toCoalgHom
  refine LinearMap.ext fun v ↦ ?_
  rw [matrixDifferentialPi_apply, matrixDifferential_apply,
    ← derivationComp_includeFactor_matrixTupleTangent X i]
  exact differential_corestrict M _ _ v

end Factor

section Standard

variable (R n) in
/-- The standard representation of the factor `GLₙᵢ`, as a representation of `∏ᵢ GLₙᵢ`: the tuple
`g` acts on column vectors by the matrix `g i`. -/
@[implicit_reducible]
def standardFactorComodule (i : ι) : Comodule R (coordinateHopfAlgebraPi R n) (Fin (n i) → R) :=
  letI : Comodule R (coordinateHopfAlgebra R (n i)) (Fin (n i) → R) := standardComodule R (n i)
  Corestrict (includeGLFactor R n i).hom.toCoalgHom

attribute [local instance] standardFactorComodule

/-- On the standard representation of the factor `i` a tuple `g` acts by multiplication by `g i`. -/
@[simp]
theorem matrixActionPi_standardFactorComodule (i : ι)
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) :
    matrixActionPi (n := n) (Fin (n i) → R) g =
      (g i : Matrix (Fin (n i)) (Fin (n i)) R).mulVecLin :=
  letI : Comodule R (coordinateHopfAlgebra R (n i)) (Fin (n i) → R) := standardComodule R (n i)
  (matrixActionPi_corestrict_includeFactor _ i g).trans (matrixAction_standardComodule (g i))

/-- On the standard representation of the factor `i` a tuple `X` acts by multiplication by `X i`. -/
@[simp]
theorem matrixDifferentialPi_standardFactorComodule (i : ι)
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    matrixDifferentialPi (n := n) (Fin (n i) → R) X = (X i).mulVecLin :=
  letI : Comodule R (coordinateHopfAlgebra R (n i)) (Fin (n i) → R) := standardComodule R (n i)
  (matrixDifferentialPi_corestrict_includeFactor _ i X).trans
    (matrixDifferential_standardComodule (X i))

end Standard

section Composition

variable {κ : Type*} [Finite κ] {M : κ → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
  [∀ j, Comodule R (coordinateHopfAlgebraPi R n) (M j)] {m : κ → ℕ}
  (c : ∀ j, Module.Basis (Fin (m j)) R (M j)) (M' : Type*) [AddCommGroup M'] [Module R M']
  [Comodule R (coordinateHopfAlgebraPi R m) M']

variable (n) in
/-- The coordinate map of the homomorphism `∏ᵢ GLₙᵢ → ∏ⱼ GL(Mⱼ) ≅ ∏ⱼ GLₘⱼ` given by a finite family
of algebraic representations `M j` of `∏ᵢ GLₙᵢ` with bases `c j`. -/
def coordinateHopfAlgebraPiDesc : coordinateHopfAlgebraPi R m ⟶ coordinateHopfAlgebraPi R n :=
  iteratedTensorProductDesc.{u, u} R (fun j ↦ coordinateHopfAlgebra R (m j)) fun j ↦
    ofHom (coordinateBialgHom (H := coordinateHopfAlgebraPi R n) (c j))

/-- The component at `j` of the homomorphism given by a family of representations is the
representation `M j` in the basis `c j`. -/
@[reassoc (attr := simp)]
theorem includeFactor_coordinateHopfAlgebraPiDesc (j : κ) :
    includeGLFactor R m j ≫ coordinateHopfAlgebraPiDesc n c =
      ofHom (coordinateBialgHom (H := coordinateHopfAlgebraPi R n) (c j)) :=
  includeFactor_iteratedTensorProductDesc _ _ _ _

/-- The composite of the homomorphism `∏ᵢ GLₙᵢ → ∏ⱼ GL(Mⱼ) ≅ ∏ⱼ GLₘⱼ` with an algebraic
representation of `∏ⱼ GLₘⱼ` acts on tuples of invertible matrices by the composite of the
actions. -/
theorem matrixActionPi_corestrict_desc (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) M' :=
      Corestrict (coordinateHopfAlgebraPiDesc n c).hom.toCoalgHom
    matrixActionPi (n := n) M' g =
      matrixActionPi (n := m) M' fun j ↦
        Units.map (LinearMap.toMatrixAlgEquiv (c j) : Module.End R (M j) →* _)
          ((matrixActionPi (M j)).toHomUnits g) := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) M' :=
    Corestrict (coordinateHopfAlgebraPiDesc n c).hom.toCoalgHom
  rw [matrixActionPi_apply, matrixActionPi_apply, basePointsRepresentation_corestrict]
  refine congrArg _ (eq_matrixTuplePoint fun j ↦ ?_)
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp]
  refine (congrArg (fun f : coordinateHopfAlgebra R (m j) ⟶ coordinateHopfAlgebraPi R n ↦
    BialgHom.mapDomain f.hom (matrixTuplePoint g))
      (includeFactor_coordinateHopfAlgebraPiDesc c j)).trans
    ((mapDomain_coordinateBialgHom (c j) _).trans
      (congrArg (generalLinearToPoint (m j)) (congrArg _ (Units.ext ?_))))
  rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, matrixActionPi_apply]

/-- The composite of the homomorphism `∏ᵢ GLₙᵢ → ∏ⱼ GL(Mⱼ) ≅ ∏ⱼ GLₘⱼ` with an algebraic
representation of `∏ⱼ GLₘⱼ` has the composite of the differentials as its differential. -/
theorem matrixDifferentialPi_corestrict_desc (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    letI : Comodule R (coordinateHopfAlgebraPi R n) M' :=
      Corestrict (coordinateHopfAlgebraPiDesc n c).hom.toCoalgHom
    matrixDifferentialPi (n := n) M' X =
      matrixDifferentialPi (n := m) M' fun j ↦
        LinearMap.toMatrix (c j) (c j) (matrixDifferentialPi (M j) X) := by
  let _ : Comodule R (coordinateHopfAlgebraPi R n) M' :=
    Corestrict (coordinateHopfAlgebraPiDesc n c).hom.toCoalgHom
  refine LinearMap.ext fun v ↦ ?_
  rw [matrixDifferentialPi_apply, matrixDifferentialPi_apply]
  refine (differential_corestrict M' (coordinateHopfAlgebraPiDesc n c).hom _ v).trans ?_
  refine congrFun (congrArg DFunLike.coe (congrArg _ (eq_matrixTupleTangent fun j ↦ ?_))) v
  rw [← LinearMap.comp_apply, ← derivationComp_comp]
  exact (congrArg (fun f : coordinateHopfAlgebra R (m j) ⟶ coordinateHopfAlgebraPi R n ↦
    tangentMatrix (m j) (derivationComp f.hom (matrixTupleTangent X)))
      (includeFactor_coordinateHopfAlgebraPiDesc c j)).trans
    (Derivation.tangentMatrix_comp_coordinateBialgHom _ (c j))

end Composition

section Semisimple

/-- **An algebraic representation carries tuples of semisimple matrices to semisimple operators**,
over a perfect field. -/
theorem isSemisimple_matrixActionPi {k : Type u} [Field k] [PerfectField k]
    (M : Type*) [AddCommGroup M] [Module k M] [Comodule k (coordinateHopfAlgebraPi k n) M]
    {g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k}
    (hg : ∀ i, Module.End.IsSemisimple
      (Matrix.toLin' (g i : Matrix (Fin (n i)) (Fin (n i)) k))) :
    (matrixActionPi M g).IsSemisimple := by
  rw [matrixActionPi_apply]
  refine HopfAlgebra.IsSemisimplePoint.isSemisimple_basePointsRepresentation
    (HopfAlgebra.isSemisimplePoint_iteratedTensorProduct_iff.2 fun i ↦ ?_)
  rw [mapDomain_includeFactor_matrixTuplePoint, isSemisimplePoint_iff_isSemisimple_toLin',
    pointToGeneralLinear_generalLinearToPoint]
  exact hg i

end Semisimple

end TauCeti.GeneralLinear
