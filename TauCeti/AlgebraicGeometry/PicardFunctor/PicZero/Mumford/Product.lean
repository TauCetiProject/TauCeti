/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Product.Pullback
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Represented
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.ExternalTensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# The Mumford morphism of an external tensor product

Over a field, for proper geometrically integral monoid schemes and the product
of the Picard-zero representatives, the Mumford morphism of an external tensor
product is the product of the two factor morphisms.

Over an arbitrary base, given trivial cube classes and Picard-zero representatives
for the factors, the normalized family is the external tensor of the factor
families. For group schemes, given also a representative for the product Picard-zero
functor, the scheme-theoretic kernel is the product of the two factor kernels.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonObj
  Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

universe u

noncomputable section

namespace CategoryTheory.Functor.RepresentableBy

section Family

variable {S : Scheme.{u}} {A B P Q : Over S} [MonObj A] [MonObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)
  {L : InvertibleSheaf A.left} {M : InvertibleSheaf B.left}
  (hL : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)
  (hM : LineBundleClass.cubeClass (LineBundleClass.mk M) = 1)

local notation "φ₁" => hP.mumfordPicardZeroMorphism hL
local notation "φ₂" => hQ.mumfordPicardZeroMorphism hM

/-- At any test point, the class of the external Mumford family is the product pullback of
the classes at the projected Mumford parameters. -/
private theorem mumfordPicardMap_app_externalTensorProduct {T : Over S} (a : T ⟶ A ⊗ B) :
    (mumfordPicardMap (L.externalTensorProduct M)).app (op T) ⟨a⟩ =
      (rigidifiedPicardZeroFunctorι (A ⊗ B)).app (op T)
        (rigidifiedPicardZeroProductPullback A B (op T)
          (hP.homEquiv' ((a ≫ fst A B) ≫ φ₁), hQ.homEquiv' ((a ≫ snd A B) ≫ φ₂))) := by
  rw [rigidifiedPicardZeroProductPullback_apply, map_mul,
    rigidifiedPicardZeroFunctorPullback_ι_app, rigidifiedPicardZeroFunctorPullback_ι_app,
    hP.homEquiv'_comp_mumfordPicardZeroMorphism, hQ.homEquiv'_comp_mumfordPicardZeroMorphism,
    mumfordPicardZeroHom_apply, mumfordPicardZeroHom_apply,
    rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    InvertibleSheaf.externalTensorProduct_def, mumfordPicardMap_app_tensorProduct,
    mumfordPicardMap_app_pullback, mumfordPicardMap_app_pullback]

/-- The normalized external Mumford family over any base is the product family at the two
projected Mumford parameters. This assumes that `L` and `M` have trivial cube class and
that the two factor Picard-zero functors are represented; no product representative is needed. -/
theorem nonempty_rigidifiedIso_mumford_externalTensorProduct :
    Nonempty (RigidifiedIso (mumfordRigidifiedLineBundle (L.externalTensorProduct M))
      (hP.rigidifiedPicardZeroProductFamily hQ (fst A B ≫ φ₁) (snd A B ≫ φ₂))) := by
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [mk_rigidifiedPicardZeroProductFamily]
  have h := mumfordPicardMap_app_externalTensorProduct hP hQ hL hM (𝟙 (A ⊗ B))
  rw [← uliftYonedaEquiv_apply, uliftYonedaEquiv_mumfordPicardMap] at h
  simp only [Category.id_comp] at h
  exact h

variable {R : Over S}
  (hR : (rigidifiedPicardZeroFunctor (A ⊗ B) ⋙ forget CommGrpCat).RepresentableBy R)

local notation "hLM" => LineBundleClass.cubeClass_mk_externalTensorProduct_eq_one hL hM

/-- For any product Picard-zero representative, the external Mumford map kills exactly the
test points whose projections are killed by both factor Mumford maps. -/
theorem comp_mumfordPicardZeroMorphism_externalTensorProduct_eq_one_iff_of_representableBy
    {T : Over S} (a : T ⟶ A ⊗ B) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    letI := CommGrpObj.ofRepresentableBy R _ hR
    a ≫ hR.mumfordPicardZeroMorphism hLM = 1 ↔
      (a ≫ fst A B) ≫ φ₁ = 1 ∧ (a ≫ snd A B) ≫ φ₂ = 1 := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  let := CommGrpObj.ofRepresentableBy R _ hR
  let eP := hP.homMulEquiv (F := rigidifiedPicardZeroFunctor A ⋙ forget₂ CommGrpCat GrpCat) T
  let eQ := hQ.homMulEquiv (F := rigidifiedPicardZeroFunctor B ⋙ forget₂ CommGrpCat GrpCat) T
  let eR := hR.homMulEquiv (F := rigidifiedPicardZeroFunctor (A ⊗ B) ⋙ forget₂ CommGrpCat GrpCat) T
  have hclass : eR (a ≫ hR.mumfordPicardZeroMorphism hLM) =
      rigidifiedPicardZeroProductPullback A B (op T)
        (eP ((a ≫ fst A B) ≫ φ₁), eQ ((a ≫ snd A B) ≫ φ₂)) := by
    have hr : eR (a ≫ hR.mumfordPicardZeroMorphism hLM) = mumfordPicardZeroHom hLM T a :=
      (homMulEquiv_apply _ _).trans (hR.homEquiv'_comp_mumfordPicardZeroMorphism hLM a)
    have hp : eP ((a ≫ fst A B) ≫ φ₁) = hP.homEquiv' ((a ≫ fst A B) ≫ φ₁) :=
      homMulEquiv_apply _ _
    have hq : eQ ((a ≫ snd A B) ≫ φ₂) = hQ.homEquiv' ((a ≫ snd A B) ≫ φ₂) :=
      homMulEquiv_apply _ _
    apply rigidifiedPicardZeroFunctorι_app_injective (A ⊗ B) (op T)
    rw [hr, hp, hq, mumfordPicardZeroHom_apply,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
    exact mumfordPicardMap_app_externalTensorProduct hP hQ hL hM a
  rw [← eR.map_eq_one_iff, hclass,
    map_eq_one_iff _ (Function.LeftInverse.injective
      (rigidifiedPicardZeroProductRestrict_pullback A B (op T))),
    Prod.mk_eq_one, eP.map_eq_one_iff, eQ.map_eq_one_iff]

end Family

section Product

variable {K : Type u} [Field K] {A B P Q : Over (Spec (.of K))} [MonObj A] [MonObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)
  [IsProper A.hom] [GeometricallyIntegral A.hom] [IsProper B.hom] [GeometricallyIntegral B.hom]
  (L : InvertibleSheaf A.left) (M : InvertibleSheaf B.left)

local notation "hR" => hP.rigidifiedPicardZeroProductRepresentableBy hQ
local notation "cube" L => LineBundleClass.cubeClass_eq_one (LineBundleClass.mk L)

/-- Under the product Picard-zero representation, the Mumford morphism of the external
tensor product is the product of the two represented Mumford morphisms. -/
theorem mumfordPicardZeroMorphism_externalTensorProduct :
    (hR).mumfordPicardZeroMorphism (cube (L.externalTensorProduct M)) =
      hP.mumfordPicardZeroMorphism (cube L) ⊗ₘ hQ.mumfordPicardZeroMorphism (cube M) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  let := CommGrpObj.ofRepresentableBy (P ⊗ Q) _ hR
  let := hP.productRepresentative_isMonHom_fst hQ
  let := hP.productRepresentative_isMonHom_snd hQ
  rw [InvertibleSheaf.externalTensorProduct_def,
    (hR).mumfordPicardZeroMorphism_tensorProduct
      (cube ((InvertibleSheaf.pullback (fst A B).left).obj L))
      (cube ((InvertibleSheaf.pullback (snd A B).left).obj M)),
    (hR).mumfordPicardZeroMorphism_pullback hP (fst A B) (cube L),
    (hR).mumfordPicardZeroMorphism_pullback hQ (snd A B) (cube M),
    hP.rigidifiedPicardZeroPullbackMap_fst hQ, hP.rigidifiedPicardZeroPullbackMap_snd hQ]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [MonObj.mul_comp, Category.assoc, lift_fst, lift_snd, Category.comp_id,
      MonObj.comp_one, tensorHom_fst, tensorHom_snd, _root_.one_mul, _root_.mul_one]

/-- The external tensor Mumford map kills a test point exactly when both factor Mumford
maps kill its two projected points. -/
theorem comp_mumfordPicardZeroMorphism_externalTensorProduct_eq_one_iff
    {T : Over (Spec (.of K))} (a : T ⟶ A ⊗ B) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    letI : GrpObj (P ⊗ Q) := (CommGrpObj.ofRepresentableBy (P ⊗ Q) _ hR).toGrpObj
    a ≫ (hR).mumfordPicardZeroMorphism (cube (L.externalTensorProduct M)) = 1 ↔
      (a ≫ fst A B) ≫ hP.mumfordPicardZeroMorphism (cube L) = 1 ∧
      (a ≫ snd A B) ≫ hQ.mumfordPicardZeroMorphism (cube M) = 1 :=
  hP.comp_mumfordPicardZeroMorphism_externalTensorProduct_eq_one_iff_of_representableBy
    hQ (cube L) (cube M) hR a

end Product

section Kernel

variable {S : Scheme.{u}} {A B P Q R : Over S} [GrpObj A] [GrpObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)
  {L : InvertibleSheaf A.left} {M : InvertibleSheaf B.left}
  (hL : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)
  (hM : LineBundleClass.cubeClass (LineBundleClass.mk M) = 1)
  (hR : (rigidifiedPicardZeroFunctor (A ⊗ B) ⋙ forget CommGrpCat).RepresentableBy R)

local notation "φ₁" => hP.mumfordPicardZeroGroupHom hL
local notation "φ₂" => hQ.mumfordPicardZeroGroupHom hM
local notation "φ₁₂" => hR.mumfordPicardZeroGroupHom
  (LineBundleClass.cubeClass_mk_externalTensorProduct_eq_one hL hM)
local notation "ιₖ(" f ")" => Mon.Hom.hom (InducedCategory.Hom.hom (Limits.kernel.ι f))

/-- For group schemes `A` and `B` over `S`, line bundles `L` and `M` with trivial cube class,
and Picard-zero representatives for both factors and their product, the isomorphism of
underlying schemes over `S` from the kernel of the external tensor Mumford morphism to
the product of the two factor kernels. -/
def kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy :
    (Limits.kernel φ₁₂).X ≅ (Limits.kernel φ₁).X ⊗ (Limits.kernel φ₂).X := by
  have hcriterion {T : Over S} (a : T ⟶ A ⊗ B) :=
    hP.comp_mumfordPicardZeroMorphism_externalTensorProduct_eq_one_iff_of_representableBy
      hQ hL hM hR a
  let i := ιₖ(φ₁₂)
  have hi := (hcriterion i).mp
    (by simpa only [mumfordPicardZeroGroupHom_hom_hom] using kernel_ι_comp_hom φ₁₂)
  let p : (Limits.kernel φ₁₂).X ⟶ (Limits.kernel φ₁).X := kernelLift (i ≫ fst A B)
    (by simpa only [mumfordPicardZeroGroupHom_hom_hom] using hi.1)
  let q : (Limits.kernel φ₁₂).X ⟶ (Limits.kernel φ₂).X := kernelLift (i ≫ snd A B)
    (by simpa only [mumfordPicardZeroGroupHom_hom_hom] using hi.2)
  let j := lift (fst (Limits.kernel φ₁).X (Limits.kernel φ₂).X ≫ ιₖ(φ₁))
    (snd (Limits.kernel φ₁).X (Limits.kernel φ₂).X ≫ ιₖ(φ₂))
  have hj := (hcriterion j).mpr
    (by simp only [j, lift_fst, lift_snd, Category.assoc, ← mumfordPicardZeroGroupHom_hom_hom,
      kernel_ι_comp_hom, MonObj.comp_one, and_self])
  let k : (Limits.kernel φ₁).X ⊗ (Limits.kernel φ₂).X ⟶ (Limits.kernel φ₁₂).X := kernelLift j
    (by simpa only [mumfordPicardZeroGroupHom_hom_hom] using hj)
  refine ⟨lift p q, k, ?_, ?_⟩
  · apply kernel_hom_ext
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, Category.id_comp, k, j, lift_fst, lift_snd,
        lift_fst_assoc, lift_snd_assoc, p, q, kernelLift_ι, i]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply kernel_hom_ext
      simp only [Category.assoc, p, kernelLift_ι, k, kernelLift_ι_assoc, i, j, lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply kernel_hom_ext
      simp only [Category.assoc, q, kernelLift_ι, k, kernelLift_ι_assoc, i, j, lift_snd]

/-- The inverse kernel isomorphism composed with the external tensor kernel inclusion is
the product of the two factor inclusions. -/
@[reassoc (attr := simp)]
theorem kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy_inv_ι :
    (hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy
      hQ hL hM hR).inv ≫ ιₖ(φ₁₂) =
      ιₖ(φ₁) ⊗ₘ ιₖ(φ₂) := by
  rw [kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy, kernelLift_ι]
  exact lift_fst_comp_snd_comp _ _

/-- The forward kernel isomorphism followed by the product inclusion is the external tensor
kernel inclusion. -/
@[reassoc (attr := simp)]
theorem kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy_hom_ι :
    (hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy
      hQ hL hM hR).hom ≫ (ιₖ(φ₁) ⊗ₘ ιₖ(φ₂)) = ιₖ(φ₁₂) := by
  rw [← hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy_inv_ι
    hQ hL hM hR, Iso.hom_inv_id_assoc]

end Kernel

section FieldKernel

variable {K : Type u} [Field K] {A B P Q : Over (Spec (.of K))} [GrpObj A] [GrpObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)
  [IsProper A.hom] [GeometricallyIntegral A.hom] [IsProper B.hom] [GeometricallyIntegral B.hom]
  (L : InvertibleSheaf A.left) (M : InvertibleSheaf B.left)

local notation "hR" => hP.rigidifiedPicardZeroProductRepresentableBy hQ
local notation "cube" L => LineBundleClass.cubeClass_eq_one (LineBundleClass.mk L)
local notation "φ₁" => hP.mumfordPicardZeroGroupHom (cube L)
local notation "φ₂" => hQ.mumfordPicardZeroGroupHom (cube M)
local notation "φ₁₂" => mumfordPicardZeroGroupHom hR (cube (L.externalTensorProduct M))
local notation "ιₖ(" f ")" => Mon.Hom.hom (InducedCategory.Hom.hom (Limits.kernel.ι f))

/-- For proper geometrically integral group schemes over a field, the scheme-theoretic
kernel of the Mumford morphism of `L ⊠ M` for the product Picard-zero representative
is isomorphic to the product of the kernels of the Mumford morphisms of `L` and `M`. -/
def kernelMumfordPicardZeroGroupHomExternalTensorProductIso :
    (Limits.kernel φ₁₂).X ≅ (Limits.kernel φ₁).X ⊗ (Limits.kernel φ₂).X :=
  hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy
    hQ (cube L) (cube M) hR

/-- Over a field the inverse kernel isomorphism identifies the external tensor kernel
inclusion with the product of the two factor inclusions. -/
@[reassoc (attr := simp)]
theorem kernelMumfordPicardZeroGroupHomExternalTensorProductIso_inv_ι :
    (hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIso hQ L M).inv ≫ ιₖ(φ₁₂) =
      ιₖ(φ₁) ⊗ₘ ιₖ(φ₂) :=
  hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy_inv_ι
    hQ (cube L) (cube M) hR

/-- Over a field the forward kernel isomorphism followed by the product inclusion is the
external tensor kernel inclusion. -/
@[reassoc (attr := simp)]
theorem kernelMumfordPicardZeroGroupHomExternalTensorProductIso_hom_ι :
    (hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIso hQ L M).hom ≫
      (ιₖ(φ₁) ⊗ₘ ιₖ(φ₂)) = ιₖ(φ₁₂) :=
  hP.kernelMumfordPicardZeroGroupHomExternalTensorProductIsoOfRepresentableBy_hom_ι
    hQ (cube L) (cube M) hR

end FieldKernel

end CategoryTheory.Functor.RepresentableBy
