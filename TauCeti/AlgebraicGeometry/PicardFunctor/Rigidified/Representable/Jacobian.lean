/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Rigidified
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# The Jacobian as a representative of rigidified degree-zero classes

For a smooth proper geometrically connected curve with a rational point, the Jacobian
represents the rigidified degree-zero functor. Its group law classifies tensor products.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _)

/-- The Jacobian of a pointed smooth proper geometrically connected curve represents the
degree-zero rigidified Picard functor on all test schemes. -/
def jacobianRigidifiedDegreeZeroRepresentableBy :
    (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙
      forget CommGrpCat).RepresentableBy (jacobian f).toOver := by
  letI := isIso_relativePicardDegreeZeroToFppfSheaf_of_pointedCurve f x₀ hx₀
  exact (jacobianRepresentableBy f).toRigidifiedPicardDegreeZero x₀ hx₀

/-- The representing equivalence restores a rigidification from the usual Jacobian class. -/
theorem jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_apply
    {T : Over (Spec (.of k))} (a : T ⟶ (jacobian f).toOver) :
    letI := isIso_relativePicardDegreeZeroToFppfSheaf_of_pointedCurve f x₀ hx₀
    (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv a =
      (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv.app (op T)
        ((jacobianRepresentableBy f).homEquiv a) := by
  let := isIso_relativePicardDegreeZeroToFppfSheaf_of_pointedCurve f x₀ hx₀
  rw [jacobianRigidifiedDegreeZeroRepresentableBy]
  exact (jacobianRepresentableBy f).toRigidifiedPicardDegreeZero_homEquiv_apply x₀ hx₀ a

/-- Transport to rigidified classes preserves the tensor-product law of the Jacobian. -/
@[simp↓]
theorem jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_mul
    {T : Over (Spec (.of k))} (a b : T ⟶ (jacobian f).toOver) :
    (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv (a * b) =
      (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv a *
        (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv b := by
  let := isIso_relativePicardDegreeZeroToFppfSheaf_of_pointedCurve f x₀ hx₀
  rw [jacobianRigidifiedDegreeZeroRepresentableBy]
  exact (jacobianRepresentableBy f).toRigidifiedPicardDegreeZero_homEquiv_mul x₀ hx₀ a b
    (jacobianRepresentableBy_homEquiv_mul f a b)

/-- The pointed Jacobian's representing equivalence as a group isomorphism. -/
def jacobianRigidifiedDegreeZeroMulEquiv (T : Over (Spec (.of k))) :
    (T ⟶ (jacobian f).toOver) ≃* (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj (op T) :=
  (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homMulEquivOfMapMulMonCat
    (F := (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat)
    (jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_mul f x₀ hx₀)

/-- The bundled equivalence evaluates a parameter by the representing bijection. -/
@[simp]
theorem jacobianRigidifiedDegreeZeroMulEquiv_apply {T : Over (Spec (.of k))}
    (a : T ⟶ (jacobian f).toOver) :
    jacobianRigidifiedDegreeZeroMulEquiv f x₀ hx₀ T a =
      (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv a := by
  unfold jacobianRigidifiedDegreeZeroMulEquiv
  exact Functor.RepresentableBy.homMulEquivOfMapMulMonCat_apply _ _ _

/-- The inverse bundled equivalence recovers the representing parameter. -/
@[simp]
theorem jacobianRigidifiedDegreeZeroMulEquiv_symm_apply {T : Over (Spec (.of k))}
    (a : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj (op T)) :
    (jacobianRigidifiedDegreeZeroMulEquiv f x₀ hx₀ T).symm a =
      (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv.symm a := by
  unfold jacobianRigidifiedDegreeZeroMulEquiv
  exact Functor.RepresentableBy.homMulEquivOfMapMulMonCat_symm_apply _ _ _

/-- Recover the parameter before simplification expands the forward map on a product. -/
@[simp↓]
theorem jacobianRigidifiedDegreeZeroMulEquiv_symm_apply_apply {T : Over (Spec (.of k))}
    (p : T ⟶ (jacobian f).toOver) :
    (jacobianRigidifiedDegreeZeroMulEquiv f x₀ hx₀ T).symm
      (jacobianRigidifiedDegreeZeroMulEquiv f x₀ hx₀ T p) = p :=
  MulEquiv.symm_apply_apply _ _

/-- The Jacobian unit corresponds to the trivial rigidified class. -/
@[simp↓]
theorem jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_one (T : Over (Spec (.of k))) :
    (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv (1 : T ⟶ _) = 1 :=
  (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv_one_of_map_mul_monCat
    (F := (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat)
    (jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_mul f x₀ hx₀)

/-- Jacobian inversion corresponds to inversion of the rigidified class. -/
@[simp↓]
theorem jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_inv
    {T : Over (Spec (.of k))} (a : T ⟶ (jacobian f).toOver) :
    (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv a⁻¹ =
      ((jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv a)⁻¹ :=
  (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv_inv_of_map_mul_grpCat
    (F := rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget₂ CommGrpCat GrpCat)
    (jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_mul f x₀ hx₀) a

/-- Recover the Jacobian parameter before simplifying products in its rigidified class. -/
@[simp↓]
theorem jacobianRigidifiedDegreeZeroRepresentableBy_homEquiv_symm_apply_apply
    {T : Over (Spec (.of k))} (a : T ⟶ (jacobian f).toOver) :
    (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv.symm
      ((jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv a) = a :=
  (jacobianRigidifiedDegreeZeroRepresentableBy f x₀ hx₀).homEquiv.symm_apply_apply a

end TauCeti.AlgebraicGeometry
