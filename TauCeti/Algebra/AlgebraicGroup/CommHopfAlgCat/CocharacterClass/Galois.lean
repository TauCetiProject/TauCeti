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
# The scalar action on cocharacter conjugacy classes

Automorphisms of the scalar ring act on cocharacters of a base-changed affine group and
preserve conjugacy. Over the algebraic closure the resulting absolute Galois action gives the
stabilizer used in defining the reflex field of a Shimura datum.

See J. S. Milne, *Introduction to Shimura varieties*, §12.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

-- Quotient induction and lifting use the quotient constructor, while the public API
-- uses the representative constructor.
private theorem ofHom_eq_mk {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
    (μ : H ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) : ofHom μ = ⟦μ⟧ :=
  mem_orbit_iff.mp (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)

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
theorem scalarConjCocharacter_hom_one_tmul (σ : K ≃ₐ[k] K)
    (μ : baseChange (K := K) H ⟶ L) (h : H) :
    (scalarConjCocharacter σ μ).hom (1 ⊗ₜ h) =
      laurentBaseChange (σ • (laurentBaseChange).symm (μ.hom (1 ⊗ₜ h))) := by
  simp [scalarConjCocharacter]

private theorem scalarConjCocharacter_smul (σ : K ≃ₐ[k] K)
    (g : HopfAlgebra.points (H := baseChange (K := K) H) (CommAlgCat.of K K))
    (μ : baseChange (K := K) H ⟶ L) :
    scalarConjCocharacter σ (((baseChange (K := K) H).innerConjugationIso g).hom ≫ μ) =
      ((baseChange (K := K) H).innerConjugationIso (scalarConjGroundPoint (H := H) σ g)).hom ≫
        scalarConjCocharacter σ μ := by
  have h := scalarConj_smul (H := H) (G := CommHopfAlgCat.of k (LaurentPolynomial k)) σ g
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
    rw [← hg, CommHopfAlgCat.smul_hom_def, scalarConjCocharacter_smul, ofHom_innerConjugation])
  one_smul X := Quotient.inductionOn X fun μ ↦ by
    -- The action on a representative is the defining quotient lift.
    change ofHom (scalarConjCocharacter 1 μ) = ⟦μ⟧
    rw [← ofHom_eq_mk μ]
    apply congrArg ofHom
    apply CommHopfAlgCat.hom_ext
    simp [scalarConjCocharacter]
  mul_smul σ τ X := Quotient.inductionOn X fun μ ↦ by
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
  rfl

/-- The class map induced by a group homomorphism over the base ring commutes with
transport by scalar automorphisms. -/
theorem map_baseChangeMap_smul (σ : K ≃ₐ[k] K) (f : G ⟶ H)
    (X : CocharacterClass (baseChange (K := K) H)) :
    map (baseChangeMap (K := K) f) (σ • X) = σ • map (baseChangeMap (K := K) f) X := by
  refine Quotient.inductionOn X fun μ ↦ ?_
  rw [← ofHom_eq_mk μ]
  simp only [smul_ofHom, map_ofHom]
  congr 1
  apply CommHopfAlgCat.hom_ext
  simp only [scalarConjCocharacter, CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_comp,
    ← BialgHom.comp_assoc, BialgHom.scalarConj_comp]
  have hf : (baseChangeMap (K := K) f).hom.scalarConj σ = (baseChangeMap (K := K) f).hom := by
    apply BialgHom.coe_toAlgHom_injective
    apply (AlgHom.liftEquiv k K G _).symm.injective
    ext h
    simp only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom,
      BialgHom.scalarConj_one_tmul]
    rw [baseChangeMap_apply_tmul, TauCeti.ScalarAut.smul_tmul, map_one]
  rw [hom_baseChangeMap] at hf
  rw [hf]

end Scalar

/-- The absolute Galois group acts on cocharacter classes of the group over the algebraic
closure. -/
noncomputable instance instMulActionAbsoluteGaloisGroup {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} :
    MulAction (Field.absoluteGaloisGroup k) (CocharacterClass
      (baseChange (K := AlgebraicClosure k) H)) :=
  MulAction.compHom _ (Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom)

/-- The absolute Galois action is scalar conjugation by the corresponding automorphism. -/
theorem absGalois_smul_def {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    (σ : Field.absoluteGaloisGroup k) (X : CocharacterClass
      (baseChange (K := AlgebraicClosure k) H)) :
    σ • X = Field.absoluteGaloisGroup.toAlgEquiv σ • X :=
  (rfl)


section FieldOfDefinition

variable {k : Type u} [Field k] {H G : CommHopfAlgCat.{u} k}

local notation "kbar" => AlgebraicClosure k
local notation "Gal" => (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)

/-- The stabilizer of a geometric cocharacter class is open in the Krull topology
when the group is of finite type. -/
theorem isOpen_stabilizer [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := kbar) H)) :
    IsOpen (MulAction.stabilizer Gal X : Set Gal) := by
  classical
  refine Quotient.inductionOn X fun μ ↦ ?_
  rw [← ofHom_eq_mk μ]
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let e := AddMonoidAlgebra.scalarTensorBialgEquiv k kbar (G := ℤ)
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
  apply (AlgHom.liftEquiv k kbar H _).symm.injective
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

/-- The field of definition of a geometric cocharacter class is the fixed field of its
Galois stabilizer. -/
noncomputable def fieldOfDefinition (X : CocharacterClass (baseChange (K := kbar) H)) :
    IntermediateField k kbar :=
  IntermediateField.fixedField (MulAction.stabilizer Gal X)

/-- The field of definition is the fixed field of the class stabilizer. -/
theorem fieldOfDefinition_eq_fixedField (X : CocharacterClass (baseChange (K := kbar) H)) :
    X.fieldOfDefinition = IntermediateField.fixedField (MulAction.stabilizer Gal X) :=
  (rfl)

/-- A geometric cocharacter class of a finite-type group has a finite field of definition. -/
instance instFiniteDimensionalFieldOfDefinition [PerfectField k] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := kbar) H)) :
    FiniteDimensional k X.fieldOfDefinition := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.finiteDimensional_fixedField_of_isOpen (isOpen_stabilizer X)

/-- The automorphisms fixing the field of definition are exactly those preserving the class. -/
@[simp]
theorem fixingSubgroup_fieldOfDefinition [PerfectField k] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := kbar) H)) :
    X.fieldOfDefinition.fixingSubgroup = MulAction.stabilizer Gal X := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.fixingSubgroup_fixedField_of_isOpen (isOpen_stabilizer X)

/-- A group homomorphism can only shrink the field of definition of a cocharacter class. -/
theorem fieldOfDefinition_map_baseChangeMap_le (f : G ⟶ H)
    (X : CocharacterClass (baseChange (K := kbar) H)) :
    (map (baseChangeMap (K := kbar) f) X).fieldOfDefinition ≤ X.fieldOfDefinition := by
  rw [fieldOfDefinition_eq_fixedField, fieldOfDefinition_eq_fixedField]
  apply IntermediateField.fixedField_le
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  rw [← map_baseChangeMap_smul, hσ]

end FieldOfDefinition

end TauCeti.CocharacterClass
