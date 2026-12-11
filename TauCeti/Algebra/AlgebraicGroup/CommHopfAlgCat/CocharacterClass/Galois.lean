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
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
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

/-- On the original coordinate algebra, transport acts on the Laurent-polynomial coefficients. -/
@[simp]
theorem scalarConjCocharacter_hom_one_tmul (σ : K ≃ₐ[k] K)
    (μ : baseChange (K := K) H ⟶ L) (h : H) :
    (scalarConjCocharacter σ μ).hom (1 ⊗ₜ h) =
      laurentBaseChange (σ • (laurentBaseChange).symm (μ.hom (1 ⊗ₜ h))) := by
  simp [scalarConjCocharacter]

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

/-- Scalar-ring automorphisms act on classes by transporting their cocharacters. -/
noncomputable instance instMulActionScalarAut : MulAction (K ≃ₐ[k] K)
    (CocharacterClass (baseChange (K := K) H)) where
  smul σ := Quotient.lift (fun μ ↦ ofHom (scalarConjCocharacter σ μ)) (by
    intro μ ν h
    have hμν : ofHom μ = ofHom ν := by simpa only [ofHom_eq_mk] using Quotient.sound h
    obtain ⟨g, hg⟩ := ofHom_eq_ofHom_iff.mp hμν
    rw [← hg, CommHopfAlgCat.smul_hom_def, scalarConjCocharacter_innerConjugation,
      ofHom_innerConjugation])
  one_smul X := CocharacterClass.induction_on X fun μ ↦ by
    nth_rw 1 [ofHom_eq_mk μ]
    -- The action on a representative is the defining quotient lift.
    change ofHom (scalarConjCocharacter 1 μ) = ofHom μ
    apply congrArg ofHom
    apply CommHopfAlgCat.hom_ext
    simp [scalarConjCocharacter]
  mul_smul σ τ X := CocharacterClass.induction_on X fun μ ↦ by
    rw [ofHom_eq_mk μ]
    -- Expose the representative of the inner quotient lift to compute the outer one.
    change ofHom (scalarConjCocharacter (σ * τ) μ) =
      Quotient.lift (fun ν ↦ ofHom (scalarConjCocharacter σ ν)) _
        (ofHom (scalarConjCocharacter τ μ))
    rw [ofHom_eq_mk (scalarConjCocharacter τ μ), Quotient.lift_mk]
    apply congrArg ofHom
    apply CommHopfAlgCat.hom_ext
    simp [scalarConjCocharacter, ← BialgHom.comp_assoc, BialgHom.scalarConj_mul]

/-- The action on a class represented by a cocharacter is represented by its scalar conjugate. -/
@[simp]
theorem smul_ofHom (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    σ • ofHom μ = ofHom (scalarConjCocharacter σ μ) := by
  rw [ofHom_eq_mk μ]
  -- The action at a quotient constructor is the defining quotient lift.
  rfl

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

local notation "Gal" => (K ≃ₐ[k] K)

/-- Over an integral field extension, the stabilizer of a cocharacter class of a finite-type
group is open in the Krull topology. -/
theorem isOpen_stabilizer [Algebra.IsIntegral k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    IsOpen (MulAction.stabilizer Gal X : Set Gal) := by
  classical
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let e := AddMonoidAlgebra.scalarTensorBialgEquiv k K (G := ℤ)
  choose n a b hab using fun h : s ↦
    TensorProduct.exists_sum_tmul_eq (e.symm (μ.hom (1 ⊗ₜ (h : H))))
  let U (i : Σ h : s, Fin (n h)) : OpenSubgroup Gal :=
    ⟨MulAction.stabilizer Gal (a i.1 i.2), stabilizer_isOpen_of_isIntegral _⟩
  refine Subgroup.isOpen_mono (H₁ := (OpenSubgroup.iInfOfFinite U).toSubgroup)
    ?_ (OpenSubgroup.iInfOfFinite U).isOpen
  intro σ hσ
  have hfix (h : s) (i : Fin (n h)) : σ (a h i) = a h i :=
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hσ ⟨h, i⟩)
  rw [MulAction.mem_stabilizer_iff, smul_ofHom]
  apply congrArg ofHom
  apply CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply (AlgHom.liftEquiv k K H _).symm.injective
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro h hh
  simp only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom]
  rw [scalarConjCocharacter_hom_one_tmul σ μ h]
  -- Use the chosen tensor presentation of the value on this generator.
  suffices σ • e.symm (μ.hom (1 ⊗ₜ h)) = e.symm (μ.hom (1 ⊗ₜ h)) by
    exact (congrArg e this).trans (e.apply_symm_apply _)
  rw [hab ⟨h, hh⟩, ← TauCeti.ScalarAut.tensorProductMap_eq_smul]
  simp only [map_sum, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
    LinearMap.id_apply, hfix]

/-- The field of definition of a cocharacter class after base change is the fixed field of its
stabilizer in the automorphism group of the extension. -/
noncomputable def fieldOfDefinition (X : CocharacterClass (baseChange (K := K) H)) :
    IntermediateField k K :=
  IntermediateField.fixedField (MulAction.stabilizer Gal X)

/-- The field of definition is the fixed field of the class stabilizer. -/
theorem fieldOfDefinition_eq_fixedField (X : CocharacterClass (baseChange (K := K) H)) :
    X.fieldOfDefinition = IntermediateField.fixedField (MulAction.stabilizer Gal X) :=
  (rfl)

/-- An element lies in the field of definition exactly when every automorphism preserving the
class fixes it. -/
theorem mem_fieldOfDefinition_iff (X : CocharacterClass (baseChange (K := K) H)) (x : K) :
    x ∈ X.fieldOfDefinition ↔ ∀ σ ∈ MulAction.stabilizer Gal X, σ x = x := by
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
    X.fieldOfDefinition.fixingSubgroup = MulAction.stabilizer Gal X := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.fixingSubgroup_fixedField_of_isOpen (isOpen_stabilizer X)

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
