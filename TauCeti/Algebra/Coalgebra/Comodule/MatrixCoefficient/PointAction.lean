/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Point actions and coefficient matrices

Let `M` be a finite free comodule over a coalgebra `C`. In a basis `b`, the matrix of the
endomorphism induced by an algebra-valued point `g : C →ₐ[R] A` is obtained by applying `g`
entrywise to the coefficient matrix of `M`. Thus the coefficient matrix records all point actions
simultaneously.

When `C` is a reduced finite-type commutative algebra over a field, its points valued in an
algebraically closed extension separate elements. It follows that the coefficient matrix is upper
triangular, or upper unitriangular, exactly when every point-action matrix has the corresponding
property. The reverse implications are the important ones: they lift a common invariant flag
found on geometric points to an actual flag by subcomodules.

## Main declarations

* `TauCeti.Comodule.toMatrix_endOfPoint`: the matrix of a point action is the evaluated
  coefficient matrix.
* `TauCeti.Comodule.toMatrix_basePointsRepresentation` and
  `TauCeti.Comodule.trace_basePointsRepresentation_mul`: the matrix of the action of a base-valued
  point, and the trace pairing of two such actions.
* `TauCeti.Comodule.exists_forall_apply_eq_basePointsRepresentation`: linear functionals of these
  actions are functions on the group.
* `TauCeti.Comodule.piScalarRight_comp_endOfPoint`: on the column space, a point acts by
  multiplication with the evaluated coefficient matrix.
* `TauCeti.Comodule.isNilpotent_endOfPoint_sub_one_of_isUpperUnitriangular`: a point carrying a
  coefficient matrix to an upper-unitriangular matrix acts unipotently.
* `TauCeti.Comodule.charpoly_endOfPoint_comp`: characteristic polynomials of point actions
  commute with scalar extension.
* `TauCeti.Comodule.mem_aroots_charpoly_endOfPoint_iff`: the roots of the characteristic
  polynomial of a rational point are the eigenvalues of the point after scalar extension.
* `TauCeti.Comodule.coefficientMatrix_isUpperTriangular_iff_forall_toMatrix_endOfPoint`:
  pointwise detection of upper triangularity.
* `TauCeti.Comodule.coefficientMatrix_isUpperUnitriangular_iff_forall_toMatrix_endOfPoint`:
  pointwise detection of upper unitriangularity.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.

This is the point-separation bridge for the Lie–Kolchin theorem. Lie–Kolchin produces a basis in
which every geometric point acts triangularly; for a unipotent group the diagonal characters are
trivial, and the results here turn that pointwise statement into the upper-unitriangular comodule
flag used to embed the group in `Uₙ`.
-/

public section

open Module

namespace TauCeti.Comodule

universe u v w x y

noncomputable section

section Matrix

variable {R : Type u} {C : Type v} {M : Type w} {A : Type x} {i : Type y}
variable [CommSemiring R] [Semiring C] [Algebra R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [CommSemiring A] [Algebra R A]
variable [Fintype i] [DecidableEq i]

/-- The matrix of the endomorphism induced by an algebra-valued point is obtained by applying
that point entrywise to the comodule's coefficient matrix. The bases on the scalar extension are
the base changes of the chosen basis of the comodule. -/
@[simp]
theorem toMatrix_endOfPoint (b : Basis i R M) (g : C →ₐ[R] A) :
    LinearMap.toMatrix (b.baseChange A) (b.baseChange A) (endOfPoint M g) =
      (coefficientMatrix (C := C) b).map g := by
  ext p q
  rw [LinearMap.toMatrix_apply, Basis.baseChange_apply, Matrix.map_apply,
    endOfPoint_tmul, coact_basis_eq_sum_coefficientMatrix]
  simp [Finsupp.single_apply]

section Determinant

variable {H B : Type*} [CommRing H] [CommRing B] [Algebra R B] [Algebra R H]
  [Coalgebra R H] [Comodule R H M]

/-- Evaluating the determinant of the coefficient matrix at a point amounts to taking
the determinant of the action of the point. -/
theorem map_det_coefficientMatrix (b : Basis i R M) (g : H →ₐ[R] B) :
    g (coefficientMatrix (C := H) b).det = LinearMap.det (endOfPoint M g) := by
  rw [← LinearMap.det_toMatrix (b.baseChange B), toMatrix_endOfPoint,
    ← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply]

/-- In any finite basis the coefficient matrix has the same determinant as the action
of the universal point `AlgHom.id R H` on `H ⊗[R] M`. In particular the determinant is
independent of the basis. -/
theorem det_coefficientMatrix (b : Basis i R M) :
    (coefficientMatrix (C := H) b).det = LinearMap.det (endOfPoint M (AlgHom.id R H)) := by
  rw [← map_det_coefficientMatrix b, AlgHom.id_apply]

end Determinant

/-- Under the canonical identification `A ⊗[R] (i → R) ≃ (i → A)`, an algebra-valued point acts
on a comodule structure on the column space `i → R` by multiplication with the evaluated
coefficient matrix of the standard basis. -/
theorem piScalarRight_comp_endOfPoint [Comodule R C (i → R)] (g : C →ₐ[R] A) :
    (TensorProduct.piScalarRight R A A i).toLinearMap ∘ₗ endOfPoint (i → R) g =
      Matrix.mulVecLin ((coefficientMatrix (C := C) (Pi.basisFun R i)).map g) ∘ₗ
        (TensorProduct.piScalarRight R A A i).toLinearMap := by
  rw [← Matrix.toLin_toMatrix ((Pi.basisFun R i).baseChange A) ((Pi.basisFun R i).baseChange A)
    (endOfPoint (i → R) g), toMatrix_endOfPoint]
  apply ((Pi.basisFun R i).baseChange A).ext
  intro j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin_self]
  ext k
  simp [Matrix.mulVec, dotProduct, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Pi.single_apply]

end Matrix

section BasePoints

variable {R : Type u} {H : Type v} {M : Type w} {ι : Type*} [CommSemiring R] [Semiring H]
  [HopfAlgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M] [Fintype ι]
  (b : Basis ι R M)

/-- The matrix of the action of a base-valued point is the value of the coefficient matrix at that
point. -/
@[simp]
theorem toMatrix_basePointsRepresentation [DecidableEq ι] (g : WithConv (H →ₐ[R] R)) :
    LinearMap.toMatrix b b (basePointsRepresentation (H := H) M g) =
      (coefficientMatrix (C := H) b).map g.ofConv := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, coefficientMatrix_apply, apply_matrixCoefficient,
    Basis.coord_apply]

/-- The trace pairing of the actions of two base-valued points, in terms of the coefficient
matrix. -/
theorem trace_basePointsRepresentation_mul (g h : WithConv (H →ₐ[R] R)) :
    LinearMap.trace R M (basePointsRepresentation (H := H) M g *
        basePointsRepresentation (H := H) M h) =
      ((coefficientMatrix (C := H) b).map g.ofConv *
        (coefficientMatrix (C := H) b).map h.ofConv).trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.toMatrix_mul,
    toMatrix_basePointsRepresentation, toMatrix_basePointsRepresentation]

/-- On a finite free comodule, every linear functional of the operators of the base-valued points is
evaluation at a function on the group. -/
theorem exists_forall_apply_eq_basePointsRepresentation [Module.Free R M] [Module.Finite R M]
    (φ : End R M →ₗ[R] R) :
    ∃ c : H, ∀ x : WithConv (H →ₐ[R] R),
      x.ofConv c = φ (basePointsRepresentation (H := H) M x) := by
  classical
  let b := Module.Free.chooseBasis R M
  let Y := coefficientMatrix (C := H) b
  refine ⟨∑ i, ∑ j, φ ((LinearMap.toMatrix b b).symm (Matrix.single i j 1)) • Y i j, fun x ↦ ?_⟩
  have : basePointsRepresentation (H := H) M x = ∑ i, ∑ j, x.ofConv (Y i j) •
      (LinearMap.toMatrix b b).symm (Matrix.single i j 1) := by
    refine (LinearMap.toMatrix b b).injective ?_
    rw [toMatrix_basePointsRepresentation, Matrix.matrix_eq_sum_single (Matrix.map _ _)]
    simp [Y, Matrix.smul_single]
  rw [this]
  simp [mul_comm]

end BasePoints

section Unitriangular

variable {R : Type u} {C : Type v} {M : Type w} {A : Type x} {i : Type y}
variable [CommRing R] [Semiring C] [Algebra R C] [Coalgebra R C]
variable [AddCommGroup M] [Module R M] [Comodule R C M]
variable [CommRing A] [Algebra R A]
variable [Finite i] [LinearOrder i]

/-- A point acts unipotently on a finite free comodule when it carries the coefficient matrix of
some basis to an upper-unitriangular matrix. -/
theorem isNilpotent_endOfPoint_sub_one_of_isUpperUnitriangular (b : Basis i R M)
    (g : C →ₐ[R] A) (h : ((coefficientMatrix (C := C) b).map g).IsUpperUnitriangular) :
    IsNilpotent (endOfPoint M g - 1) := by
  have := Fintype.ofFinite i
  rw [← LinearMap.isNilpotent_toMatrix_iff (b.baseChange A),
    _root_.map_sub (LinearMap.toMatrix (b.baseChange A) (b.baseChange A)),
    LinearMap.toMatrix_one, toMatrix_endOfPoint]
  exact h.isNilpotent_sub_one

end Unitriangular

section Charpoly

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R] [Semiring C] [Algebra R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Composing a point with a morphism of value algebras maps the characteristic polynomial of
its action along that morphism. -/
@[simp]
theorem charpoly_endOfPoint_comp [Module.Free R M] [Module.Finite R M]
    {B D : Type*} [CommRing B] [Algebra R B]
    [CommRing D] [Algebra R D] (g : C →ₐ[R] B) (f : B →ₐ[R] D) :
    (endOfPoint M (f.comp g)).charpoly = (endOfPoint M g).charpoly.map f := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [← LinearMap.charpoly_toMatrix (endOfPoint M (f.comp g)) (b.baseChange D),
    ← LinearMap.charpoly_toMatrix (endOfPoint M g) (b.baseChange B),
    toMatrix_endOfPoint, toMatrix_endOfPoint, ← Matrix.charpoly_map, Matrix.map_map]
  apply congrArg Matrix.charpoly
  ext p q
  simp [Matrix.map_apply]

/-- For a `k`-point `γ`, the roots in a field `Ω` of the characteristic polynomial of `γ` on a
finite-dimensional comodule are the eigenvalues of the induced `Ω`-point. -/
theorem mem_aroots_charpoly_endOfPoint_iff {k H Ω M : Type*} [Field k] [Semiring H] [Algebra k H]
    [Coalgebra k H] [Field Ω] [Algebra k Ω] [AddCommGroup M] [Module k M] [Comodule k H M]
    [Module.Finite k M] (γ : H →ₐ[k] k) (μ : Ω) :
    μ ∈ (endOfPoint M γ).charpoly.aroots Ω ↔
      Module.End.HasEigenvalue (endOfPoint M ((Algebra.ofId k Ω).comp γ)) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_endOfPoint_comp,
    Polynomial.mem_aroots, Polynomial.IsRoot.def, Algebra.toRingHom_ofId,
    Polynomial.eval_map_algebraMap]
  exact and_iff_right (endOfPoint M γ).charpoly_monic.ne_zero

end Charpoly

section PointSeparation

variable {k : Type u} {C : Type v} {M : Type w} {K : Type x} {i : Type y}
variable [Field k] [CommRing C] [Algebra k C] [Coalgebra k C]
variable [Algebra.FiniteType k C] [IsReduced C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]
variable [Field K] [Algebra k K] [IsAlgClosed K]
variable [Fintype i] [LinearOrder i]

/-- Over a reduced finite-type coordinate algebra, a coefficient matrix is upper triangular if
and only if every algebraically closed point-action matrix is upper triangular. -/
theorem coefficientMatrix_isUpperTriangular_iff_forall_toMatrix_endOfPoint
    (b : Basis i k M) :
    (coefficientMatrix (C := C) b).IsUpperTriangular ↔
      ∀ g : C →ₐ[k] K,
        (LinearMap.toMatrix (b.baseChange K) (b.baseChange K)
          (endOfPoint M g)).IsUpperTriangular := by
  constructor
  · intro h g
    rw [toMatrix_endOfPoint]
    exact h.map g
  · intro h p q hqp
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := K)
    intro g
    have hg := h g hqp
    rw [toMatrix_endOfPoint, Matrix.map_apply] at hg
    simpa using hg

/-- Over a reduced finite-type coordinate algebra, a coefficient matrix is upper unitriangular
if and only if every algebraically closed point-action matrix is upper unitriangular. -/
theorem coefficientMatrix_isUpperUnitriangular_iff_forall_toMatrix_endOfPoint
    (b : Basis i k M) :
    (coefficientMatrix (C := C) b).IsUpperUnitriangular ↔
      ∀ g : C →ₐ[k] K,
        (LinearMap.toMatrix (b.baseChange K) (b.baseChange K)
          (endOfPoint M g)).IsUpperUnitriangular := by
  constructor
  · intro h g
    rw [toMatrix_endOfPoint]
    exact h.map g
  · intro h
    rw [Matrix.isUpperUnitriangular_def]
    constructor
    · exact (coefficientMatrix_isUpperTriangular_iff_forall_toMatrix_endOfPoint b).2
        fun g ↦ (h g).isUpperTriangular
    · intro p
      apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := K)
      intro g
      have hg := (h g).apply_diag p
      rw [toMatrix_endOfPoint, Matrix.map_apply] at hg
      simpa using hg

end PointSeparation

end

end TauCeti.Comodule
