/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.BaseChange

/-!
# Cocharacter classes and reflex fields of finite products

The conjugacy class of a cocharacter of a product of affine groups is determined by its
projections. Conversely, classes on the factors can be assembled without choosing compatible
representatives. Both statements hold over a commutative ring.

For a product defined over the base, projection after scalar extension is equivariant for
scalar automorphisms. Thus the stabilizer of a geometric class is the intersection of the
stabilizers of its projections. The reflex field of the product class is the compositum of the
factor reflex fields when these stabilizers are open and the compositum is the fixed field of
its fixing subgroup. This holds for groups of finite type over a Galois extension, giving the
common field over which to take products of Schubert bounds and their local models.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open CommHopfAlgCat (iteratedTensorProduct includeFactor iteratedTensorProductDesc
  iteratedTensorProductPointsMulEquiv)

namespace TauCeti.CocharacterClass

universe u v w

variable {ι : Type*} [Finite ι]

section Product

variable {R : Type u} [CommRing R] (H : ι → CommHopfAlgCat.{u} R)

/-- Cocharacters of a product are conjugate if their projections are conjugate in each factor. -/
theorem ext_includeFactor {X Y : CocharacterClass (iteratedTensorProduct R H)}
    (h : ∀ i, map (includeFactor R H i) X = map (includeFactor R H i) Y) : X = Y := by
  induction X using CocharacterClass.induction_on with
  | h μ =>
    induction Y using CocharacterClass.induction_on with
    | h ν =>
      simp only [map_ofHom, ofHom_eq_ofHom_iff] at h
      choose g hg using h
      refine ofHom_eq_ofHom_iff.mpr
        ⟨(iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R) H).symm g, ?_⟩
      apply CommHopfAlgCat.iteratedTensorProduct_hom_ext
      intro i
      rw [CommHopfAlgCat.Hom.comp_smul,
        CommHopfAlgCat.mapDomain_iteratedTensorProductPointsMulEquiv_symm, hg]

/-- Cocharacter conjugacy classes in a finite product correspond to tuples of classes. -/
noncomputable def iteratedTensorProductEquiv :
    CocharacterClass (iteratedTensorProduct R H) ≃ (∀ i, CocharacterClass (H i)) :=
  Equiv.ofBijective (fun X i ↦ map (includeFactor R H i) X) <| by
    refine ⟨fun _ _ h ↦ ext_includeFactor H (congrFun h), fun X ↦ ?_⟩
    refine ⟨ofHom (iteratedTensorProductDesc R H fun i ↦ (X i).out), ?_⟩
    funext i
    simp only [map_ofHom, CommHopfAlgCat.includeFactor_iteratedTensorProductDesc]
    rw [ofHom_eq_mk, Quotient.out_eq]

/-- The component of a class is its image under the corresponding group projection. -/
@[simp]
theorem iteratedTensorProductEquiv_apply (X : CocharacterClass (iteratedTensorProduct R H))
    (i : ι) :
    iteratedTensorProductEquiv H X i = map (includeFactor R H i) X :=
  (rfl)

/-- Projecting the assembled class recovers the prescribed class. -/
@[simp]
theorem map_includeFactor_iteratedTensorProductEquiv_symm (X : ∀ i, CocharacterClass (H i))
    (i : ι) :
    map (includeFactor R H i) ((iteratedTensorProductEquiv H).symm X) = X i := by
  rw [← iteratedTensorProductEquiv_apply, Equiv.apply_symm_apply]

/-- A tuple of representatives represents the assembled class. -/
@[simp]
theorem iteratedTensorProductEquiv_symm_ofHom
    (μ : ∀ i, H i ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    (iteratedTensorProductEquiv H).symm (fun i ↦ ofHom (μ i)) =
      ofHom (iteratedTensorProductDesc R H μ) := by
  apply ext_includeFactor H
  intro i
  simp

end Product

section BaseChange

variable {k : Type u} {K : Type (max u v w)} [CommRing k] [CommRing K] [Algebra k K]
  (H : ι → CommHopfAlgCat.{max u v} k)

/-- Classes on a scalar extension of a product correspond to classes on the extended factors.
The projections here are defined over the original base. -/
noncomputable def baseChangeIteratedTensorProductEquiv :
    CocharacterClass (baseChange (K := K) (iteratedTensorProduct.{u, v} k H)) ≃
      (∀ i, CocharacterClass (baseChange (K := K) (H i))) :=
  (mapEquiv (baseChangeIteratedTensorProductIso K H)).trans
    (iteratedTensorProductEquiv (fun i ↦ baseChange (K := K) (H i)))

/-- Projection is induced by extending the original coordinate inclusion. -/
@[simp]
theorem baseChangeIteratedTensorProductEquiv_apply
    (X : CocharacterClass (baseChange (K := K) (iteratedTensorProduct.{u, v} k H))) (i : ι) :
    baseChangeIteratedTensorProductEquiv H X i =
      map (baseChangeMap (includeFactor k H i)) X := by
  simp only [baseChangeIteratedTensorProductEquiv, Equiv.trans_apply, mapEquiv_apply,
    iteratedTensorProductEquiv_apply, ← map_comp,
    includeFactor_comp_baseChangeIteratedTensorProductIso_inv]

/-- Projecting the assembled class over the extension recovers its component. -/
@[simp]
theorem map_baseChangeMap_includeFactor_baseChangeIteratedTensorProductEquiv_symm
    (X : ∀ i, CocharacterClass (baseChange (K := K) (H i))) (i : ι) :
    map (baseChangeMap (includeFactor k H i))
      ((baseChangeIteratedTensorProductEquiv H).symm X) = X i := by
  rw [← baseChangeIteratedTensorProductEquiv_apply, Equiv.apply_symm_apply]

/-- The scalar extension comparison assembles representatives over the extended ring. -/
@[simp]
theorem baseChangeIteratedTensorProductEquiv_symm_ofHom
    (μ : ∀ i, baseChange (K := K) (H i) ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) :
    (baseChangeIteratedTensorProductEquiv H).symm (fun i ↦ ofHom (μ i)) =
      ofHom ((baseChangeIteratedTensorProductIso K H).hom ≫ iteratedTensorProductDesc K _ μ) := by
  simp only [baseChangeIteratedTensorProductEquiv, Equiv.symm_trans_apply,
    iteratedTensorProductEquiv_symm_ofHom, mapEquiv_symm_apply, map_ofHom]

end BaseChange

section Scalar

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  (H : ι → CommHopfAlgCat.{u} k)

/-- Scalar automorphisms act on a product class coordinate by coordinate. -/
theorem baseChangeIteratedTensorProductEquiv_smul (σ : K ≃ₐ[k] K)
    (X : CocharacterClass (baseChange (K := K) (iteratedTensorProduct k H))) :
    baseChangeIteratedTensorProductEquiv H (σ • X) =
      σ • baseChangeIteratedTensorProductEquiv H X := by
  funext i
  rw [Pi.smul_apply, baseChangeIteratedTensorProductEquiv_apply,
    baseChangeIteratedTensorProductEquiv_apply, map_baseChangeMap_smul]

/-- A scalar automorphism fixes a product class precisely when it fixes each factor class. -/
theorem stabilizer_eq_iInf_map_includeFactor
    (X : CocharacterClass (baseChange (K := K) (iteratedTensorProduct k H))) :
    MulAction.stabilizer (K ≃ₐ[k] K) X = ⨅ i, MulAction.stabilizer (K ≃ₐ[k] K)
      (map (baseChangeMap (includeFactor k H i)) X) := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, ← (baseChangeIteratedTensorProductEquiv H).injective.eq_iff,
    baseChangeIteratedTensorProductEquiv_smul, funext_iff, Subgroup.mem_iInf]
  simp only [Pi.smul_apply, baseChangeIteratedTensorProductEquiv_apply,
    MulAction.mem_stabilizer_iff]

end Scalar

section Field

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (H : ι → CommHopfAlgCat.{u} k)

/-- If the projected classes have open stabilizers and the compositum of their fields of
definition is the fixed field of its fixing subgroup, it is the field of the product class. -/
theorem fieldOfDefinition_eq_iSup_map_includeFactor_of_isOpen
    {X : CocharacterClass (baseChange (K := K) (iteratedTensorProduct k H))}
    (hX : ∀ i, IsOpen (MulAction.stabilizer Gal(K/k)
      (map (baseChangeMap (includeFactor k H i)) X) : Set Gal(K/k)))
    [hF : let F := ⨆ i, (map (baseChangeMap (includeFactor k H i)) X).fieldOfDefinition
          IsGaloisGroup Gal(K/F) F K] :
    X.fieldOfDefinition =
      ⨆ i, (map (baseChangeMap (includeFactor k H i)) X).fieldOfDefinition := by
  rw [fieldOfDefinition_eq_fixedField, stabilizer_eq_iInf_map_includeFactor]
  refine Eq.trans ?_ (IntermediateField.fixedField_fixingSubgroup _)
  simp only [IntermediateField.fixingSubgroup_iSup,
    fun i ↦ fixingSubgroup_fieldOfDefinition_of_isOpen (hX i)]

/-- For prescribed classes with open stabilizers, the product has their compositum as
reflex field if that compositum is the fixed field of its fixing subgroup. -/
theorem fieldOfDefinition_baseChangeIteratedTensorProductEquiv_symm_of_isOpen
    {X : ∀ i, CocharacterClass (baseChange (K := K) (H i))}
    (hX : ∀ i, IsOpen (MulAction.stabilizer Gal(K/k) (X i) : Set Gal(K/k)))
    [hF : let F := ⨆ i, (X i).fieldOfDefinition
          IsGaloisGroup Gal(K/F) F K] :
    ((baseChangeIteratedTensorProductEquiv H).symm X).fieldOfDefinition =
      ⨆ i, (X i).fieldOfDefinition := by
  have h : (⨆ i, (map (baseChangeMap (includeFactor k H i))
      ((baseChangeIteratedTensorProductEquiv H).symm X)).fieldOfDefinition) =
      ⨆ i, (X i).fieldOfDefinition := by
    simp only [map_baseChangeMap_includeFactor_baseChangeIteratedTensorProductEquiv_symm]
  refine (fieldOfDefinition_eq_iSup_map_includeFactor_of_isOpen H ?_ (hF := ?_)).trans h
  · simpa only [map_baseChangeMap_includeFactor_baseChangeIteratedTensorProductEquiv_symm] using hX
  · rw [h]
    exact hF

variable [IsGalois k K] [∀ i, Algebra.FiniteType k (H i)]

/-- Over a Galois extension the field of definition of a cocharacter class of a finite
product of affine groups of finite type is the compositum of the fields of its projections. -/
theorem fieldOfDefinition_eq_iSup_map_includeFactor
    (X : CocharacterClass (baseChange (K := K) (iteratedTensorProduct k H))) :
    X.fieldOfDefinition =
      ⨆ i, (map (baseChangeMap (includeFactor k H i)) X).fieldOfDefinition :=
  fieldOfDefinition_eq_iSup_map_includeFactor_of_isOpen H fun _ ↦ isOpen_stabilizer _

/-- For prescribed factor classes the product has exactly their compositum as reflex field. -/
@[simp]
theorem fieldOfDefinition_baseChangeIteratedTensorProductEquiv_symm
    (X : ∀ i, CocharacterClass (baseChange (K := K) (H i))) :
    ((baseChangeIteratedTensorProductEquiv H).symm X).fieldOfDefinition =
      ⨆ i, (X i).fieldOfDefinition :=
  fieldOfDefinition_baseChangeIteratedTensorProductEquiv_symm_of_isOpen H
    fun i ↦ isOpen_stabilizer (X i)

/-- The reflex field of a product of explicit cocharacters is the compositum of the
reflex fields of their classes. -/
@[simp]
theorem fieldOfDefinition_ofHom_baseChangeIteratedTensorProductIso_hom_comp
    (μ : ∀ i, baseChange (K := K) (H i) ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) :
    (ofHom ((baseChangeIteratedTensorProductIso K H).hom ≫
      iteratedTensorProductDesc K _ μ)).fieldOfDefinition =
      ⨆ i, (ofHom (μ i)).fieldOfDefinition := by
  rw [← baseChangeIteratedTensorProductEquiv_symm_ofHom,
    fieldOfDefinition_baseChangeIteratedTensorProductEquiv_symm]

end Field

end TauCeti.CocharacterClass
