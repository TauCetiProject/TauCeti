/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.TensorProduct.Galois
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Galois action and fields of definition of cocharacter conjugacy classes

Automorphisms of the scalar ring act on cocharacters of a base-changed affine group and
preserve conjugacy. Over the algebraic closure the resulting absolute Galois action gives the
stabilizer used in defining the reflex field of a Shimura datum.

The field of definition is the fixed field of the class stabilizer. For a finite-type group over
an integral extension, the stabilizer is open in the Krull topology. Over a Galois extension the
field of definition then has finite degree over the base, and its fixing subgroup is the class
stabilizer. A group homomorphism over the base can only shrink the field of definition.

See J. S. Milne, *Introduction to Shimura varieties*, §12.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

section Scalar

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {H G : CommHopfAlgCat.{u} k}

local notation "L" => CommHopfAlgCat.of K (LaurentPolynomial K)
local notation "laurentBaseChange" => AddMonoidAlgebra.scalarTensorBialgEquiv k K (G := ℤ)

/-- Transport a cocharacter of a base-changed group by a base-ring automorphism of the
scalar ring. The coordinate of the multiplicative group is fixed under this transport. -/
noncomputable def scalarConjCocharacter (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    baseChange (K := K) H ⟶ L :=
  CommHopfAlgCat.ofHom ((laurentBaseChange).toBialgHom.comp
    (((laurentBaseChange).symm.toBialgHom.comp μ.hom).scalarConj σ))

private theorem laurentBaseChange_smul (σ : K ≃ₐ[k] K) (x : LaurentPolynomial K) :
    laurentBaseChange (σ • (laurentBaseChange).symm x) =
      AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, TensorProduct.smul_zero]
  | add x y hx hy => simp only [map_add, ScalarAut.smul_add_tensor, hx, hy]
  | single n c =>
    rw [AddMonoidAlgebra.scalarTensorBialgEquiv_symm_single, ScalarAut.smul_tmul,
      AddMonoidAlgebra.mapRingEquiv_single]
    simp only [AddMonoidAlgebra.scalarTensorBialgEquiv_tmul,
      AddMonoidAlgebra.mapAlgHom_single, map_one, AddMonoidAlgebra.smul_single, smul_eq_mul,
      mul_one, AlgEquiv.coe_toRingEquiv]

/-- On the original coordinate algebra, transport acts on the Laurent-polynomial coefficients. -/
@[simp]
theorem scalarConjCocharacter_hom_one_tmul (σ : K ≃ₐ[k] K)
    (μ : baseChange (K := K) H ⟶ L) (h : H) :
    (scalarConjCocharacter σ μ).hom (1 ⊗ₜ h) =
      AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv (μ.hom (1 ⊗ₜ h)) := by
  simpa [scalarConjCocharacter] using laurentBaseChange_smul σ (μ.hom (1 ⊗ₜ h))

/-- The identity automorphism fixes a cocharacter. -/
@[simp]
theorem scalarConjCocharacter_one (μ : baseChange (K := K) H ⟶ L) :
    scalarConjCocharacter 1 μ = μ := by
  apply CommHopfAlgCat.hom_ext
  simp [scalarConjCocharacter]

/-- Transport by a product of automorphisms is successive transport. -/
theorem scalarConjCocharacter_mul (σ τ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    scalarConjCocharacter (σ * τ) μ = scalarConjCocharacter σ (scalarConjCocharacter τ μ) := by
  apply CommHopfAlgCat.hom_ext
  simp [scalarConjCocharacter, ← BialgHom.comp_assoc, BialgHom.scalarConj_mul]

private theorem scalarConjCocharacter_innerConjugation (σ : K ≃ₐ[k] K)
    (g : HopfAlgebra.points (H := baseChange (K := K) H) (CommAlgCat.of K K))
    (μ : baseChange (K := K) H ⟶ L) :
    scalarConjCocharacter σ (((baseChange (K := K) H).innerConjugationIso g).hom ≫ μ) =
      ((baseChange (K := K) H).innerConjugationIso (scalarConjGroundPoint (H := H) σ g)).hom ≫
        scalarConjCocharacter σ μ := by
  have h := scalarConj_innerConjugation (H := H)
    (G := CommHopfAlgCat.of k (LaurentPolynomial k)) σ g
    (CommHopfAlgCat.ofHom ((laurentBaseChange).symm.toBialgHom.comp μ.hom))
  apply CommHopfAlgCat.hom_ext
  simp only [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom] at h
  simpa only [scalarConjCocharacter, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_ofHom, ← BialgHom.comp_assoc] using
      congrArg ((laurentBaseChange).toBialgHom.comp) h

private noncomputable def scalarConjClass (σ : K ≃ₐ[k] K) :
    CocharacterClass (baseChange (K := K) H) → CocharacterClass (baseChange (K := K) H) :=
  Quotient.lift (fun μ ↦ ofHom (scalarConjCocharacter σ μ)) (by
    intro μ ν h
    have hμν : ofHom μ = ofHom ν := by simpa only [ofHom_eq_mk] using Quotient.sound h
    obtain ⟨g, hg⟩ := ofHom_eq_ofHom_iff.mp hμν
    rw [← hg, CommHopfAlgCat.smul_hom_def, scalarConjCocharacter_innerConjugation,
      ofHom_innerConjugation])

private theorem scalarConjClass_ofHom (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    scalarConjClass σ (ofHom μ) = ofHom (scalarConjCocharacter σ μ) := by
  rw [ofHom_eq_mk μ, scalarConjClass, Quotient.lift_mk]

-- The action laws reduce the structure field to the private quotient action.
/-- Scalar-ring automorphisms act on classes by transporting their cocharacters. -/
@[no_expose] noncomputable instance instMulActionScalarAut : MulAction (K ≃ₐ[k] K)
    (CocharacterClass (baseChange (K := K) H)) where
  smul := scalarConjClass
  one_smul X := CocharacterClass.induction_on X fun μ ↦ by
    change scalarConjClass 1 (ofHom μ) = ofHom μ
    rw [scalarConjClass_ofHom, scalarConjCocharacter_one]
  mul_smul σ τ X := CocharacterClass.induction_on X fun μ ↦ by
    change scalarConjClass (σ * τ) (ofHom μ) = scalarConjClass σ (scalarConjClass τ (ofHom μ))
    rw [scalarConjClass_ofHom, scalarConjClass_ofHom, scalarConjClass_ofHom,
      scalarConjCocharacter_mul]

/-- The action on a class represented by a cocharacter is represented by its scalar conjugate. -/
@[simp]
theorem smul_ofHom (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    σ • ofHom μ = ofHom (scalarConjCocharacter σ μ) :=
  scalarConjClass_ofHom σ μ

/-- The class map induced by a group homomorphism over the base ring commutes with
transport by scalar automorphisms. -/
theorem map_baseChangeMap_smul (σ : K ≃ₐ[k] K) (f : G ⟶ H)
    (X : CocharacterClass (baseChange (K := K) H)) :
    map (baseChangeMap (K := K) f) (σ • X) = σ • map (baseChangeMap (K := K) f) X := by
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  simp only [smul_ofHom, map_ofHom]
  congr 1
  apply CommHopfAlgCat.hom_ext
  simp only [scalarConjCocharacter, CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_comp,
    ← BialgHom.comp_assoc, BialgHom.scalarConj_comp]
  rw [BialgHom.scalarConj_baseChange]

end Scalar

/-- The absolute Galois group acts on cocharacter classes of the group over the algebraic
closure. -/
noncomputable instance instMulActionAbsoluteGaloisGroup {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} :
    MulAction (Field.absoluteGaloisGroup k) (CocharacterClass
      (baseChange (K := AlgebraicClosure k) H)) :=
  MulAction.compHom _ (Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom)

/-- The absolute Galois action is scalar conjugation by the corresponding automorphism. -/
theorem absoluteGaloisGroup_smul_def {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    (σ : Field.absoluteGaloisGroup k) (X : CocharacterClass
      (baseChange (K := AlgebraicClosure k) H)) :
    σ • X = Field.absoluteGaloisGroup.toAlgEquiv σ • X :=
  (rfl)


section FieldOfDefinition

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H G : CommHopfAlgCat.{u} k}

/-- Over an integral field extension, the stabilizer of a cocharacter class of a finite-type
group is open in the Krull topology. -/
theorem isOpen_stabilizer [Algebra.IsIntegral k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k)) := by
  classical
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let e := AddMonoidAlgebra.scalarTensorBialgEquiv k K (G := ℤ)
  let U (h : s) : OpenSubgroup Gal(K/k) :=
    ⟨MulAction.stabilizer Gal(K/k) (e.symm (μ.hom (1 ⊗ₜ (h : H)))),
      ScalarAut.stabilizer_isOpen_of_isIntegral _⟩
  refine Subgroup.isOpen_mono (H₁ := (OpenSubgroup.iInfOfFinite U).toSubgroup)
    ?_ (OpenSubgroup.iInfOfFinite U).isOpen
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff, smul_ofHom]
  apply congrArg ofHom
  apply CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply (AlgHom.liftEquiv k K H _).symm.injective
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro h hh
  simp only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom]
  rw [scalarConjCocharacter_hom_one_tmul σ μ h, ← laurentBaseChange_smul]
  have hfix : σ • e.symm (μ.hom (1 ⊗ₜ h)) = e.symm (μ.hom (1 ⊗ₜ h)) :=
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hσ ⟨h, hh⟩)
  rw [hfix, BialgEquiv.apply_symm_apply]

/-- The field of definition of a cocharacter class after base change is the fixed field of its
stabilizer in the automorphism group of the extension. -/
noncomputable def fieldOfDefinition (X : CocharacterClass (baseChange (K := K) H)) :
    IntermediateField k K :=
  IntermediateField.fixedField (MulAction.stabilizer Gal(K/k) X)

/-- The field of definition is the fixed field of the class stabilizer. -/
theorem fieldOfDefinition_eq_fixedField (X : CocharacterClass (baseChange (K := K) H)) :
    X.fieldOfDefinition = IntermediateField.fixedField (MulAction.stabilizer Gal(K/k) X) :=
  (rfl)

/-- An element lies in the field of definition exactly when every automorphism preserving the
class fixes it. -/
@[simp]
theorem mem_fieldOfDefinition_iff (X : CocharacterClass (baseChange (K := K) H)) (x : K) :
    x ∈ X.fieldOfDefinition ↔ ∀ σ ∈ MulAction.stabilizer Gal(K/k) X, σ x = x := by
  rw [fieldOfDefinition_eq_fixedField, IntermediateField.mem_fixedField_iff]

/-- Over a Galois extension, the field of definition of a cocharacter class of a finite-type
group has finite degree over the base. -/
instance instFiniteDimensionalFieldOfDefinition [IsGalois k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    FiniteDimensional k X.fieldOfDefinition := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.finiteDimensional_fixedField_of_isOpen (isOpen_stabilizer X)

/-- The automorphisms fixing the field of definition are exactly those preserving the class. -/
@[simp]
theorem fixingSubgroup_fieldOfDefinition [IsGalois k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    X.fieldOfDefinition.fixingSubgroup = MulAction.stabilizer Gal(K/k) X := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.fixingSubgroup_fixedField_of_isOpen (isOpen_stabilizer X)

/-- A candidate field contains the field of definition exactly when its fixing subgroup
preserves the class. -/
theorem fieldOfDefinition_le_iff [IsGalois k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) {F : IntermediateField k K} :
    X.fieldOfDefinition ≤ F ↔ F.fixingSubgroup ≤ MulAction.stabilizer Gal(K/k) X := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.fixedField_le_iff_fixingSubgroup_le_of_isClosed
    (Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer X))

/-- A group homomorphism can only shrink the field of definition of a cocharacter class. -/
theorem fieldOfDefinition_map_baseChangeMap_le (f : G ⟶ H)
    (X : CocharacterClass (baseChange (K := K) H)) :
    (map (baseChangeMap (K := K) f) X).fieldOfDefinition ≤ X.fieldOfDefinition := by
  rw [fieldOfDefinition_eq_fixedField, fieldOfDefinition_eq_fixedField]
  apply IntermediateField.fixedField_le
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  rw [← map_baseChangeMap_smul, hσ]

end FieldOfDefinition

end TauCeti.CocharacterClass
