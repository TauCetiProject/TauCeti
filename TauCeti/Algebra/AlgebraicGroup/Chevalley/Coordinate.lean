/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix

/-!
# The coordinate algebra and universal matrix of a Chevalley datum

The integral coordinate Hopf algebra is the quotient defining the datum's toral closure.
Its universal matrix evaluates to the matrix of a point under the existing
`GeneralLinear.IntegralPointsPresentation.mulEquiv`. In particular, polynomial conditions on
matrix entries can be imposed directly on the coordinate algebra, without replacing the
scheme by its field-valued points.

Let `O` be the coordinate algebra. The identity of `O` corresponds to the *universal point*
`ChevalleyDatum.universalPoint` with values in `O`, whose matrix is the universal matrix. Every
point `g` over a commutative ring `A` is its image under a unique ring homomorphism `O → A`,
evaluation at `g` (`ChevalleyDatum.evalRingHom`): see
`ChevalleyDatum.map_evalRingHom_universalPoint` and
`ChevalleyDatum.coordinateHopfAlgebra_ringHom_ext`.

The construction uses the quotient presentation of the Kostant toral closure and the
matrix-point equivalence in
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation`.
The Hopf-operation formulas use `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix`.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The integral coordinate Hopf algebra of the group scheme of a Chevalley datum. -/
abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat ℤ :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
    (UniversalEnvelopingAlgebra.kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight)

/-- The coordinate algebra of the group scheme of a Chevalley datum is of finite type over `ℤ`. -/
instance finiteType_coordinateHopfAlgebra : Algebra.FiniteType ℤ D.coordinateHopfAlgebra :=
  inferInstanceAs (Algebra.FiniteType ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim ⧸ _))

/-- The scheme underlying the group scheme is the spectrum of its integral coordinate algebra. -/
theorem groupScheme_X_left :
    D.groupScheme.X.left = Spec (CommRingCat.of D.coordinateHopfAlgebra) :=
  hopfSpec_obj_X_left _ _

/-- The universal matrix of the datum, obtained from the universal general-linear matrix
by the defining quotient map. -/
def coordinateMatrix : Matrix (Fin D.dim) (Fin D.dim) D.coordinateHopfAlgebra :=
  (GeneralLinear.genericMatrix ℤ D.dim).map
    (Ideal.Quotient.mkₐ ℤ _)

/-- The universal matrix is the image of the general-linear generic matrix in the quotient. -/
theorem coordinateMatrix_def :
    D.coordinateMatrix = (GeneralLinear.genericMatrix ℤ D.dim).map (Ideal.Quotient.mkₐ ℤ _) :=
  (rfl)

/-- The universal Chevalley matrix has invertible determinant. -/
theorem isUnit_det_coordinateMatrix : IsUnit D.coordinateMatrix.det := by
  rw [coordinateMatrix_def, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact (GeneralLinear.isUnit_det_genericMatrix ℤ D.dim).map (Ideal.Quotient.mkₐ ℤ _)

/-- Algebra maps out of the Chevalley coordinate algebra agree if their matrices agree. -/
theorem coordinateHopfAlgebra_algHom_ext {S : Type*} [Semiring S] [Algebra ℤ S]
    {f g : D.coordinateHopfAlgebra →ₐ[ℤ] S}
    (h : D.coordinateMatrix.map f = D.coordinateMatrix.map g) : f = g := by
  apply Ideal.Quotient.algHom_ext ℤ
  apply GeneralLinear.coordinateHopfAlgebra_algHom_ext
  intro i j
  simpa only [coordinateMatrix_def, Matrix.map_apply, GeneralLinear.genericMatrix_apply,
    AlgHom.comp_apply] using congrFun (congrFun h i) j

/-- The counit sends the universal Chevalley matrix to the identity. -/
@[simp↓]
theorem map_counit_coordinateMatrix :
    D.coordinateMatrix.map (Bialgebra.counitAlgHom ℤ D.coordinateHopfAlgebra) = 1 := by
  rw [coordinateMatrix_def, Matrix.map_map, ← Bialgebra.Quotient.mkBialgHom_toAlgHom]
  exact GeneralLinear.map_counit_map_genericMatrix _

/-- Comultiplication on the universal Chevalley matrix is matrix multiplication of its two
copies in the tensor square. -/
@[simp↓]
theorem map_comul_coordinateMatrix :
    D.coordinateMatrix.map (Bialgebra.comulAlgHom ℤ D.coordinateHopfAlgebra) =
      D.coordinateMatrix.map (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ)) *
        D.coordinateMatrix.map (Algebra.TensorProduct.includeRight (R := ℤ)) := by
  rw [coordinateMatrix_def, Matrix.map_map, ← Bialgebra.Quotient.mkBialgHom_toAlgHom]
  exact GeneralLinear.map_comul_map_genericMatrix _

/-- The antipode sends the universal Chevalley matrix to its inverse. -/
@[simp↓]
theorem map_antipode_coordinateMatrix :
    D.coordinateMatrix.map (HopfAlgebra.antipodeAlgHom (R := ℤ) (A := D.coordinateHopfAlgebra)) =
      D.coordinateMatrix⁻¹ := by
  rw [coordinateMatrix_def, ← GeneralLinear.map_inv_genericMatrix,
    ← GeneralLinear.map_antipode_genericMatrix, ← Bialgebra.Quotient.mkBialgHom_toAlgHom]
  ext i j
  simp only [Matrix.map_apply, HopfAlgebra.antipodeAlgHom_apply, BialgHom.coe_toAlgHom,
    BialgHomClass.map_antipode]

/-- Evaluation of the universal matrix gives the matrix of the corresponding point. -/
theorem map_coordinateMatrix {A : Type*} [CommRing A] [Algebra ℤ A]
    (f : D.coordinateHopfAlgebra →ₐ[ℤ] A) :
    D.coordinateMatrix.map f =
      (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (toConv f)).val :
        Matrix (Fin D.dim) (Fin D.dim) A) := by
  rw [GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply]
  ext i j
  simp only [coordinateMatrix, Matrix.map_apply, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.pointToGeneralLinear_apply, GeneralLinear.genericMatrix_apply]
  exact (CommHopfAlgCat.quotientPointsHom_apply_apply _ _ (CommAlgCat.of ℤ A)
    (toConv f) _).symm

/-- Evaluation of the universal matrix at the algebra map of a matrix point recovers the matrix. -/
theorem map_ofConv_symm_coordinateMatrix {A : Type*} [CommRing A] [Algebra ℤ A] (g : D.points A) :
    D.coordinateMatrix.map
        (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv =
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) := by
  rw [D.map_coordinateMatrix, toConv_ofConv, MulEquiv.apply_symm_apply]

/-- The universal point of the group scheme of a Chevalley datum, with values in its coordinate
algebra: the point corresponding to the identity homomorphism. -/
def universalPoint : D.points D.coordinateHopfAlgebra :=
  (D.pointsPresentation _).mulEquiv (A := CommAlgCat.of ℤ D.coordinateHopfAlgebra)
    (toConv (AlgHom.id ℤ _))

/-- The matrix of the universal point is the universal matrix. -/
@[simp]
theorem coe_universalPoint :
    ((D.universalPoint : Matrix.GeneralLinearGroup (Fin D.dim) D.coordinateHopfAlgebra) :
      Matrix (Fin D.dim) (Fin D.dim) D.coordinateHopfAlgebra) = D.coordinateMatrix := by
  rw [universalPoint, ← D.map_coordinateMatrix, AlgHom.coe_id, Matrix.map_id]

/-- Specializing the universal point along `f` gives the point corresponding to `f`. -/
theorem map_universalPoint {A : Type*} [CommRing A] [Algebra ℤ A]
    (f : D.coordinateHopfAlgebra →ₐ[ℤ] A) :
    (D.pointsPresentation _).map (D.pointsPresentation A) f.toRingHom D.universalPoint =
      (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (toConv f) := by
  refine Subtype.ext <| Units.ext ?_
  rw [← D.map_coordinateMatrix, GeneralLinear.IntegralPointsPresentation.coe_map,
    Matrix.GeneralLinearGroup.val_map_apply, coe_universalPoint, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

/-- The ring homomorphism out of the coordinate algebra corresponding to a point: evaluation of
regular functions at the point. -/
def evalRingHom {A : Type*} [CommRing A] (g : D.points A) : D.coordinateHopfAlgebra →+* A :=
  (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom

/-- Every point is the specialization of the universal point along evaluation at the point. -/
@[simp↓]
theorem map_evalRingHom_universalPoint {A : Type*} [CommRing A] (g : D.points A) :
    (D.pointsPresentation _).map (D.pointsPresentation A) (D.evalRingHom g) D.universalPoint =
      g := by
  rw [evalRingHom, map_universalPoint, toConv_ofConv, MulEquiv.apply_symm_apply]

/-- Homomorphisms out of the coordinate algebra agree if they agree on the universal point. -/
theorem coordinateHopfAlgebra_ringHom_ext {A : Type*} [CommRing A]
    {f g : D.coordinateHopfAlgebra →+* A}
    (h : (D.pointsPresentation _).map (D.pointsPresentation A) f D.universalPoint =
      (D.pointsPresentation _).map (D.pointsPresentation A) g D.universalPoint) : f = g := by
  have hmap (φ : D.coordinateHopfAlgebra →+* A) :
      (D.pointsPresentation _).map (D.pointsPresentation A) φ D.universalPoint =
        (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (toConv φ.toIntAlgHom') := by
    rw [← map_universalPoint, AlgHom.toRingHom_eq_coe, RingHom.toIntAlgHom'_toRingHom]
  rw [hmap, hmap] at h
  have h' : f.toIntAlgHom' = g.toIntAlgHom' :=
    toConv_injective (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).injective h)
  rw [← f.toIntAlgHom'_toRingHom, h', RingHom.toIntAlgHom'_toRingHom]

/-- Evaluation at the universal point is the identity. -/
@[simp↓]
theorem evalRingHom_universalPoint : D.evalRingHom D.universalPoint = RingHom.id _ := by
  apply D.coordinateHopfAlgebra_ringHom_ext
  rw [map_evalRingHom_universalPoint, GeneralLinear.IntegralPointsPresentation.map_id,
    MonoidHom.id_apply]

/-- Evaluating the universal matrix at a point gives the matrix of the point. -/
@[simp↓]
theorem map_evalRingHom_coordinateMatrix {A : Type*} [CommRing A] (g : D.points A) :
    D.coordinateMatrix.map (D.evalRingHom g) =
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) := by
  conv_rhs => rw [← D.map_evalRingHom_universalPoint g]
  rw [GeneralLinear.IntegralPointsPresentation.coe_map, Matrix.GeneralLinearGroup.val_map_apply,
    coe_universalPoint]

/-- Evaluation at a point is the homomorphism corresponding to it under the representing
equivalence, for any `ℤ`-algebra structure on the value ring. -/
theorem evalRingHom_eq_mulEquiv_symm {A : Type*} [CommRing A] [Algebra ℤ A] (g : D.points A) :
    D.evalRingHom g =
      (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom := by
  apply D.coordinateHopfAlgebra_ringHom_ext
  rw [map_evalRingHom_universalPoint, map_universalPoint, toConv_ofConv, MulEquiv.apply_symm_apply]

/-- Evaluation at a specialized point is evaluation at the point followed by the specialization. -/
@[simp↓]
theorem evalRingHom_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : D.points A) :
    D.evalRingHom ((D.pointsPresentation A).map (D.pointsPresentation B) f g) =
      f.comp (D.evalRingHom g) := by
  apply D.coordinateHopfAlgebra_ringHom_ext
  rw [map_evalRingHom_universalPoint,
    GeneralLinear.IntegralPointsPresentation.map_comp _ (D.pointsPresentation A),
    MonoidHom.comp_apply, map_evalRingHom_universalPoint]

end

end TauCeti.DynkinType.ChevalleyDatum
