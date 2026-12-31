/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.PicardZero.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented

/-!
# The represented Picard-zero functor of an abelian curve

The Jacobian of the underlying curve represents the translation-invariant rigidified Picard
functor of a dimension-one abelian variety over any field. The representing equivalence
identifies the existing group law of the Jacobian with tensor product. Its universal bundle is
trivialized along the unit of the original variety and along the neutral Jacobian parameter.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k] (A : AbelianVariety k) (hA : A.dim = 1)

/-- The Jacobian of the unit-pointed abelian curve. -/
abbrev picardZeroJacobian : AbelianVariety k :=
  letI := A.smoothOfRelativeDimension_of_dim_eq hA
  jacobian A.toOver.hom

/-- The Jacobian represents the translation-invariant rigidified Picard functor of the abelian
curve, on arbitrary test schemes. -/
def picardZeroJacobianRepresentableBy :
    (rigidifiedPicardZeroFunctor A.toOver ⋙
      forget CommGrpCat).RepresentableBy (A.picardZeroJacobian hA).toOver := by
  letI := A.smoothOfRelativeDimension_of_dim_eq hA
  exact (jacobianRigidifiedDegreeZeroRepresentableBy A.toOver.hom A.zeroSection
    A.zeroSection_comp_toOver_hom).ofIso (Functor.isoWhiskerRight
      (A.rigidifiedPicardZeroIsoDegreeZero hA).symm (forget CommGrpCat))

/-- The representing equivalence applies the inverse degree-zero comparison to the
canonical rigidified class of the Jacobian parameter. -/
theorem picardZeroJacobianRepresentableBy_homEquiv_apply {T : Over (Spec (.of k))}
    (a : T ⟶ (A.picardZeroJacobian hA).toOver) :
    letI := A.smoothOfRelativeDimension_of_dim_eq hA
    (A.picardZeroJacobianRepresentableBy hA).homEquiv a =
      (A.rigidifiedPicardZeroIsoDegreeZero hA).inv.app (op T)
        ((jacobianRigidifiedDegreeZeroRepresentableBy A.toOver.hom A.zeroSection
          A.zeroSection_comp_toOver_hom).homEquiv a) := by
  let := A.smoothOfRelativeDimension_of_dim_eq hA
  rw [picardZeroJacobianRepresentableBy, Functor.RepresentableBy.ofIso_homEquiv_apply,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
    ConcreteCategory.forget_map_eq_ofHom, TypeCat.ofHom_apply]

/-- Products of Jacobian parameters classify tensor products of rigidified classes. -/
@[simp↓]
theorem picardZeroJacobianRepresentableBy_homEquiv_mul {T : Over (Spec (.of k))}
    (a b : T ⟶ (A.picardZeroJacobian hA).toOver) :
    (A.picardZeroJacobianRepresentableBy hA).homEquiv (a * b) =
      (A.picardZeroJacobianRepresentableBy hA).homEquiv a *
        (A.picardZeroJacobianRepresentableBy hA).homEquiv b := by
  let := A.smoothOfRelativeDimension_of_dim_eq hA
  simp only [picardZeroJacobianRepresentableBy_homEquiv_apply,
    jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_mul, map_mul]

/-- The abelian curve's representing equivalence as a group isomorphism. -/
def picardZeroJacobianMulEquiv (T : Over (Spec (.of k))) :
    (T ⟶ (A.picardZeroJacobian hA).toOver) ≃*
      (rigidifiedPicardZeroFunctor A.toOver).obj (op T) :=
  (A.picardZeroJacobianRepresentableBy hA).homMulEquivOfMapMulMonCat
    (F := (rigidifiedPicardZeroFunctor A.toOver ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat)
    (A.picardZeroJacobianRepresentableBy_homEquiv_mul hA)

/-- The bundled equivalence evaluates a parameter by the representing bijection. -/
@[simp]
theorem picardZeroJacobianMulEquiv_apply {T : Over (Spec (.of k))}
    (a : T ⟶ (A.picardZeroJacobian hA).toOver) :
    A.picardZeroJacobianMulEquiv hA T a =
      (A.picardZeroJacobianRepresentableBy hA).homEquiv a := by
  unfold picardZeroJacobianMulEquiv
  exact Functor.RepresentableBy.homMulEquivOfMapMulMonCat_apply _ _ _

/-- The inverse bundled equivalence recovers the representing parameter. -/
@[simp]
theorem picardZeroJacobianMulEquiv_symm_apply {T : Over (Spec (.of k))}
    (a : (rigidifiedPicardZeroFunctor A.toOver).obj (op T)) :
    (A.picardZeroJacobianMulEquiv hA T).symm a =
      (A.picardZeroJacobianRepresentableBy hA).homEquiv.symm a := by
  unfold picardZeroJacobianMulEquiv
  exact Functor.RepresentableBy.homMulEquivOfMapMulMonCat_symm_apply _ _ _

/-- Recover the parameter before simplification expands the forward map on a product. -/
@[simp↓]
theorem picardZeroJacobianMulEquiv_symm_apply_apply {T : Over (Spec (.of k))}
    (p : T ⟶ (A.picardZeroJacobian hA).toOver) :
    (A.picardZeroJacobianMulEquiv hA T).symm (A.picardZeroJacobianMulEquiv hA T p) = p :=
  MulEquiv.symm_apply_apply _ _

/-- The unit of the Jacobian classifies the trivial rigidified class. -/
@[simp↓]
theorem picardZeroJacobianRepresentableBy_homEquiv_one (T : Over (Spec (.of k))) :
    (A.picardZeroJacobianRepresentableBy hA).homEquiv (1 : T ⟶ _) = 1 :=
  (A.picardZeroJacobianRepresentableBy hA).homEquiv_one_of_map_mul_monCat
    (F := (rigidifiedPicardZeroFunctor A.toOver ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat)
    (A.picardZeroJacobianRepresentableBy_homEquiv_mul hA)

/-- Jacobian inversion classifies inversion of rigidified classes. -/
@[simp↓]
theorem picardZeroJacobianRepresentableBy_homEquiv_inv {T : Over (Spec (.of k))}
    (a : T ⟶ (A.picardZeroJacobian hA).toOver) :
    (A.picardZeroJacobianRepresentableBy hA).homEquiv a⁻¹ =
      ((A.picardZeroJacobianRepresentableBy hA).homEquiv a)⁻¹ :=
  (A.picardZeroJacobianRepresentableBy hA).homEquiv_inv_of_map_mul_grpCat
    (F := rigidifiedPicardZeroFunctor A.toOver ⋙ forget₂ CommGrpCat GrpCat)
    (A.picardZeroJacobianRepresentableBy_homEquiv_mul hA) a

/-- Recover the parameter before simplifying products or the unit in its rigidified class. -/
@[simp↓]
theorem picardZeroJacobianRepresentableBy_homEquiv_symm_apply_apply
    {T : Over (Spec (.of k))} (a : T ⟶ (A.picardZeroJacobian hA).toOver) :
    (A.picardZeroJacobianRepresentableBy hA).homEquiv.symm
      ((A.picardZeroJacobianRepresentableBy hA).homEquiv a) = a :=
  (A.picardZeroJacobianRepresentableBy hA).homEquiv.symm_apply_apply a

/-- Pulling back the universal bundle along the Jacobian unit gives the trivial class. -/
@[simp↓ high]
theorem mk_pullback_rigidifiedPicardZeroUniversalBundle_one (T : Over (Spec (.of k))) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom (1 : T ⟶ _))
      (A.picardZeroJacobianRepresentableBy hA).rigidifiedPicardZeroUniversalBundle) = 1 :=
  let r := A.picardZeroJacobianRepresentableBy hA
  r.mk_pullback_rigidifiedPicardZeroUniversalBundle_of_homEquiv_eq_one _
      (A.picardZeroJacobianRepresentableBy_homEquiv_one hA T)

/-- Along the constant parameter at the Jacobian unit, the universal bundle is trivial as
a rigidified bundle. -/
theorem nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle_one
    (T : Over (Spec (.of k))) :
    Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap
      A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom (1 : T ⟶ _))
      (A.picardZeroJacobianRepresentableBy hA).rigidifiedPicardZeroUniversalBundle)
      (RigidifiedLineBundle.trivial (baseChangeSection A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom T))) :=
  let r := A.picardZeroJacobianRepresentableBy hA
  r.nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle_of_homEquiv_eq_one _
      (A.picardZeroJacobianRepresentableBy_homEquiv_one hA T)

end TauCeti.AlgebraicGeometry.AbelianVariety
