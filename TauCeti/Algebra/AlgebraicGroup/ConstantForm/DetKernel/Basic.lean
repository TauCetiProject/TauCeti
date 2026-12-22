/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Congruence.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Basic

/-!
# Determinant-one groups of constant forms

For a matrix `C` over a commutative ring, impose the determinant-one condition on
`ConstantForm.groupScheme`. As for `SpecialOrthogonal.definingHopfIdeal`, the defining Hopf
ideal is a join inside the coordinates of the general linear group. Over every value algebra
the equations are `M C Mᵀ = C` and `det M = 1`. For a nonsingular symmetric form over a field
of characteristic different from two this gives its special orthogonal group.

Scalar extension and congruence act on this presentation through the ambient general
linear group. In particular a congruence taking `C` to the identity identifies the
determinant-one group with the standard special orthogonal group over the same base.
The quotient comparisons follow `ConstantForm` and `AntidiagonalSpecialOrthogonal`.
The closed immersion uses the same factorization as the upper triangular subgroup of
`AntidiagonalSpecialOrthogonal`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.ConstantForm

universe u v

section Definition

variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)

/-- The ideal imposing preservation of `C` and determinant one in the coordinates of `GLₙ`. -/
noncomputable def detKernelHopfIdeal : HopfIdeal R (GeneralLinear.coordinateHopfAlgebra R n) :=
  definingHopfIdeal R n C ⊔ SpecialLinear.definingHopfIdeal R n

/-- The two families of defining equations of the determinant kernel. -/
theorem detKernelHopfIdeal_def :
    detKernelHopfIdeal R n C = definingHopfIdeal R n C ⊔ SpecialLinear.definingHopfIdeal R n :=
  (rfl)

/-- The identity form recovers the standard special orthogonal ideal. -/
@[simp]
theorem detKernelHopfIdeal_one :
    detKernelHopfIdeal R n 1 = SpecialOrthogonal.definingHopfIdeal R n := by
  rw [detKernelHopfIdeal_def, SpecialOrthogonal.definingHopfIdeal_def, Orthogonal.definingHopfIdeal]

/-- The coordinate Hopf algebra of the determinant-one group of `C`. -/
noncomputable abbrev detKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra R n) (detKernelHopfIdeal R n C)

/-- The determinant-one quotient for the identity matrix is the standard special
orthogonal coordinate Hopf algebra. -/
@[simp]
theorem detKernelCoordinateHopfAlgebra_one :
    detKernelCoordinateHopfAlgebra R n 1 = SpecialOrthogonal.coordinateHopfAlgebra R n := by
  rw [detKernelCoordinateHopfAlgebra, detKernelHopfIdeal_one,
    SpecialOrthogonal.coordinateHopfAlgebra]

/-- The closed subgroup scheme of determinant-one matrices preserving `C`. -/
noncomputable abbrev detKernelGroupScheme :=
  CommHopfAlgCat.quotientSpec (GeneralLinear.coordinateHopfAlgebra R n) (detKernelHopfIdeal R n C)

/-- The form equations are among the equations of the determinant-one group. -/
theorem definingHopfIdeal_le_detKernelHopfIdeal :
    definingHopfIdeal R n C ≤ detKernelHopfIdeal R n C := by
  rw [detKernelHopfIdeal_def]
  exact le_sup_left

/-- The inclusion of the determinant kernel into the full group preserving `C`. -/
noncomputable def detKernelInclusionToConstantForm :
    detKernelGroupScheme R n C ⟶ groupScheme R n C :=
  CommHopfAlgCat.quotientSpecMapOfLe (GeneralLinear.coordinateHopfAlgebra R n)
    (definingHopfIdeal_le_detKernelHopfIdeal R n C)

/-- The inclusion is induced by containment of the two defining ideals. -/
theorem detKernelInclusionToConstantForm_def :
    detKernelInclusionToConstantForm R n C =
      CommHopfAlgCat.quotientSpecMapOfLe (GeneralLinear.coordinateHopfAlgebra R n)
        (definingHopfIdeal_le_detKernelHopfIdeal R n C) :=
  (rfl)

/-- The determinant kernel is a closed subgroup of the full form stabilizer. -/
instance isClosedImmersion_detKernelInclusionToConstantForm :
    AlgebraicGeometry.IsClosedImmersion (detKernelInclusionToConstantForm R n C).hom.hom.left := by
  rw [detKernelInclusionToConstantForm_def]
  infer_instance

/-- The inclusion into `GLₙ` factors through the group of the form. -/
@[reassoc (attr := simp)]
theorem detKernelInclusionToConstantForm_comp_inclusion :
    detKernelInclusionToConstantForm R n C ≫ inclusion R n C =
      GeneralLinear.hopfIdealInclusion R n (detKernelHopfIdeal R n C) := by
  rw [detKernelInclusionToConstantForm_def, inclusion_def,
    GeneralLinear.hopfIdealInclusion_def, GeneralLinear.hopfIdealInclusion_def,
    ← Category.assoc, CommHopfAlgCat.quotientSpecMapOfLe_comp_quotientSpecι]

/-- The determinant-one coordinate algebra bundled with its finite-type property. -/
noncomputable def finiteTypeDetKernelCoordinateHopfAlgebra : FiniteTypeCommHopfAlgCat R :=
  FiniteTypeCommHopfAlgCat.quotient
    (⟨GeneralLinear.coordinateHopfAlgebra R n,
      inferInstanceAs (Algebra.FiniteType R (GeneralLinear.coordinateHopfAlgebra R n))⟩ :
      FiniteTypeCommHopfAlgCat R)
    (detKernelHopfIdeal R n C)

/-- The underlying Hopf algebra of the finite-type object is the defining quotient. -/
@[simp]
theorem finiteTypeDetKernelCoordinateHopfAlgebra_obj :
    (finiteTypeDetKernelCoordinateHopfAlgebra R n C).obj =
      detKernelCoordinateHopfAlgebra R n C := by
  rw [finiteTypeDetKernelCoordinateHopfAlgebra]

/-- The subgroup of matrices over any value algebra is the intersection of the form
stabilizer with the determinant kernel. -/
theorem hopfIdealPointsSubgroup_detKernelHopfIdeal (A : Type*) [CommRing A] [Algebra R A] :
    GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal R n C) A =
      pointsSubgroup (C.map (algebraMap R A)) ⊓
        (Matrix.GeneralLinearGroup.det : GL (Fin n) A →* Aˣ).ker := by
  rw [detKernelHopfIdeal_def, GeneralLinear.hopfIdealPointsSubgroup_sup,
    hopfIdealPointsSubgroup_definingHopfIdeal,
    SpecialLinear.hopfIdealPointsSubgroup_definingHopfIdeal]

variable {R n C} in
/-- Matrix equations for membership in the determinant-one group of `C`. -/
theorem mem_hopfIdealPointsSubgroup_detKernelHopfIdeal_iff {A : Type*} [CommRing A]
    [Algebra R A] (g : GL (Fin n) A) :
    g ∈ GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal R n C) A ↔
      (g : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) * (g : Matrix (Fin n) (Fin n) A)ᵀ =
        C.map (algebraMap R A) ∧ (g : Matrix (Fin n) (Fin n) A).det = 1 := by
  rw [hopfIdealPointsSubgroup_detKernelHopfIdeal, Subgroup.mem_inf, mem_pointsSubgroup_iff,
    MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one]

end Definition

section Congruence

variable {R : Type u} [CommRing R] {n : ℕ} (P : GL (Fin n) R)
  {C C' : Matrix (Fin n) (Fin n) R}
  (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C')

/-- Congruence identifies the determinant-one groups by conjugation on the ambient group. -/
noncomputable def detKernelCoordinateHopfAlgebraCongr :
    detKernelCoordinateHopfAlgebra R n C ≅ detKernelCoordinateHopfAlgebra R n C' :=
  CommHopfAlgCat.quotientIsoOfComapEq (GeneralLinear.conjCoordinateIso P⁻¹)
    (detKernelHopfIdeal R n C') (by
      rw [detKernelHopfIdeal_def, detKernelHopfIdeal_def]
      exact sup_specialLinear_comapOfSurjective_conjCoordinateIso_inv P hP)

/-- On coordinates the congruence is induced by conjugation by `P⁻¹`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_detKernelCoordinateHopfAlgebraCongr_hom :
    CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal R n C) ≫
        (detKernelCoordinateHopfAlgebraCongr P hP).hom =
      (GeneralLinear.conjCoordinateIso P⁻¹).hom ≫
        CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal R n C') := by
  rw [detKernelCoordinateHopfAlgebraCongr,
    CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom]

/-- On coordinates the inverse congruence is induced by conjugation by `P`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_detKernelCoordinateHopfAlgebraCongr_inv :
    CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal R n C') ≫
        (detKernelCoordinateHopfAlgebraCongr P hP).inv =
      (GeneralLinear.conjCoordinateIso P).hom ≫
        CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal R n C) := by
  rw [Iso.comp_inv_eq, Category.assoc, mkQuotient_comp_detKernelCoordinateHopfAlgebraCongr_hom,
    GeneralLinear.conjCoordinateIso_inv, Iso.symm_hom, Iso.hom_inv_id_assoc]

end Congruence

section BaseChange

variable {R : Type u} {K : Type max u v} [CommRing R] [CommRing K] [Algebra R K] {n : ℕ}
  {C : Matrix (Fin n) (Fin n) R} {C' : Matrix (Fin n) (Fin n) K}

/-- The defining ideal commutes with scalar extension along the ambient `GLₙ` isomorphism. -/
theorem map_baseChangeHopfIdeal_detKernelHopfIdeal (hC : C.map (algebraMap R K) = C') :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (detKernelHopfIdeal R n C)).map
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom =
      detKernelHopfIdeal K n C' := by
  rw [detKernelHopfIdeal_def, detKernelHopfIdeal_def, CommHopfAlgCat.baseChangeHopfIdeal_sup,
    HopfIdeal.map_sup, map_baseChangeHopfIdeal_definingHopfIdeal hC,
    SpecialLinear.map_baseChangeHopfIdeal_definingHopfIdeal]

/-- Scalar extension of the determinant-one coordinate algebra is the coordinate algebra
of the determinant-one group of the extended form. -/
noncomputable def detKernelCoordinateHopfAlgebraBaseChangeIso (hC : C.map (algebraMap R K) = C') :
    CommHopfAlgCat.baseChange (K := K) (detKernelCoordinateHopfAlgebra R n C) ≅
      detKernelCoordinateHopfAlgebra K n C' :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq (detKernelHopfIdeal R n C)
    (detKernelHopfIdeal K n C') (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (map_baseChangeHopfIdeal_detKernelHopfIdeal hC)

/-- The base-change isomorphism respects the quotient from general linear coordinates. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_detKernelCoordinateHopfAlgebraBaseChangeIso_hom
    (hC : C.map (algebraMap R K) = C') :
    CommHopfAlgCat.baseChangeMap (K := K)
        (CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal R n C)) ≫
        (detKernelCoordinateHopfAlgebraBaseChangeIso hC).hom =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom ≫
        CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal K n C') := by
  rw [detKernelCoordinateHopfAlgebraBaseChangeIso]
  exact CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _ _

/-- The inverse base-change isomorphism respects the quotient maps as well. -/
@[reassoc]
theorem mkQuotient_comp_detKernelCoordinateHopfAlgebraBaseChangeIso_inv
    (hC : C.map (algebraMap R K) = C') :
    CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal K n C') ≫
        (detKernelCoordinateHopfAlgebraBaseChangeIso hC).inv =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).inv ≫
        CommHopfAlgCat.baseChangeMap (K := K)
          (CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal R n C)) := by
  rw [detKernelCoordinateHopfAlgebraBaseChangeIso]
  exact CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIsoOfMapEq_inv _ _ _ _

end BaseChange

end TauCeti.ConstantForm
