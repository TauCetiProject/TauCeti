/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Rigidified
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.CategoryTheory.Yoneda

/-!
# Rigidified families in the degree-zero Picard sheaf

When the relative degree-zero comparison is an isomorphism, every degree-zero fppf class
is represented by a rigidified line bundle of fibrewise degree zero. This hypothesis on
the relative comparison does not depend on the choice of section.
For a smooth proper geometrically connected curve over a field, a rational point gives this
isomorphism by `isIso_relativePicardDegreeZeroToFppfSheaf_of_pointedCurve`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- The degree-zero Picard comparison with its fppf sheafification is an isomorphism for a
pointed smooth proper geometrically connected curve family over a locally Noetherian base. -/
theorem isIso_relativePicardDegreeZeroToFppfSheaf_of_pointedCurve
    {S X : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    IsIso (relativePicardDegreeZeroToFppfSheaf f) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := isIso_relativePicardToFppfSheaf_of_section hx₀
  infer_instance

variable {S X : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- The map from rigidified degree-zero classes to the degree-zero fppf Picard sheaf. -/
def rigidifiedPicardDegreeZeroToFppf :
    rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ CommGrpCat.toAddCommGrp ⟶
      (relativePicardDegreeZeroFppfSheaf f).obj :=
  Functor.whiskerRight (rigidifiedPicardDegreeZeroToRelative f x₀ hx₀) CommGrpCat.toAddCommGrp ≫
    eqToHom (relativePicardDegreeZeroAddPresheaf_eq f).symm ≫ relativePicardDegreeZeroToFppfSheaf f

/-- The degree-zero comparison first forgets the rigidification, then sheafifies the class. -/
@[simp]
theorem rigidifiedPicardDegreeZeroToFppf_app_apply {T : (Over S)ᵒᵖ}
    (c : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj T) :
    dsimp% only [Functor.comp_obj]
      (rigidifiedPicardDegreeZeroToFppf f x₀ hx₀).app T (Additive.ofMul c) =
      (relativePicardDegreeZeroToFppfSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T
          (Additive.ofMul ((rigidifiedPicardDegreeZeroToRelative f x₀ hx₀).app T c))) := by
  simp only [rigidifiedPicardDegreeZeroToFppf, NatTrans.comp_app, eqToHom_app]
  -- The additivization changes the group operations and tags the same underlying class.
  exact congrArg (fun a ↦ (relativePicardDegreeZeroToFppfSheaf f).app T a)
    (relativePicardDegreeZeroAddPresheaf_eqToHom_symm_app f T
      (Additive.ofMul ((rigidifiedPicardDegreeZeroToRelative f x₀ hx₀).app T c)))

/-- The image of a rigidified degree-zero class in the full sheaf is the sheafified class
of its underlying line bundle. -/
@[simp↓]
theorem relativePicardDegreeZeroFppfSheafι_hom_app_rigidifiedPicardDegreeZeroToFppf
    {T : (Over S)ᵒᵖ} (c : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj T) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app T
        ((rigidifiedPicardDegreeZeroToFppf f x₀ hx₀).app T (Additive.ofMul c)) =
      (relativePicardToFppfSheafOfMul f).app T ((rigidifiedPicardFunctorIso f x₀ hx₀).hom.app T
        ((rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app T c)) := by
  let b := (rigidifiedPicardDegreeZeroToRelative f x₀ hx₀).app T c
  let a := (relativePicardDegreeZeroFunctorι f).app T b
  have ha := relativePicardDegreeZeroFunctorι_app_mem f b
  have hb : relativePicardDegreeZeroFunctor.mk f a ha = b :=
    relativePicardDegreeZeroFunctorι_app_injective f T
      (relativePicardDegreeZeroFunctorι_app_mk f a ha)
  rw [rigidifiedPicardDegreeZeroToFppf_app_apply,
    ← rigidifiedPicardDegreeZeroToRelative_comp_relativePicardDegreeZeroFunctorι_app_apply]
  simpa only [hb] using relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf_mk f a ha

/-- A rigidified class has degree zero exactly when its image in the full fppf sheaf lies
in the degree-zero component. -/
theorem mem_rigidifiedPicardDegreeZeroSubgroup_iff_mem_relativePicardDegreeFppfSubfunctor
    {T : (Over S)ᵒᵖ} (a : (rigidifiedPicardFunctor f x₀ hx₀).obj T) :
    a ∈ rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ T ↔
      (relativePicardToFppfSheafOfMul f).app T ((rigidifiedPicardFunctorIso f x₀ hx₀).hom.app T a) ∈
        (relativePicardDegreeFppfSubfunctor f 0).obj T := by
  -- Use the class-group carrier to express the underlying line-bundle class.
  let b : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop) := a
  rw [mem_rigidifiedPicardDegreeZeroSubgroup_iff_fiberDegree,
    rigidifiedPicardFunctorIso_hom_app_apply f x₀ hx₀ T b,
    relativePicardToFppfSheafOfMul_app_mk]
  exact (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff f
    b.toLineBundleClass).symm

/-- Rigidification preserves invertibility of the relative degree-zero comparison. -/
theorem isIso_rigidifiedPicardDegreeZeroToFppf
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] :
    IsIso (rigidifiedPicardDegreeZeroToFppf f x₀ hx₀) := by
  unfold rigidifiedPicardDegreeZeroToFppf
  rw [← rigidifiedPicardDegreeZeroFunctorIso_hom]
  infer_instance

/-- The relative degree-zero comparison identifies the additivized rigidified degree-zero
presheaf with the degree-zero fppf Picard sheaf. -/
def rigidifiedPicardDegreeZeroFppfIso
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] :
    rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ CommGrpCat.toAddCommGrp ≅
      (relativePicardDegreeZeroFppfSheaf f).obj :=
  haveI := isIso_rigidifiedPicardDegreeZeroToFppf f x₀ hx₀
  asIso (rigidifiedPicardDegreeZeroToFppf f x₀ hx₀)

/-- The forward comparison sends a rigidified class to its sheafified degree-zero class. -/
@[simp]
theorem rigidifiedPicardDegreeZeroFppfIso_hom
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] :
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).hom =
      rigidifiedPicardDegreeZeroToFppf f x₀ hx₀ := by
  unfold rigidifiedPicardDegreeZeroFppfIso
  rfl

/-- Applying the inverse and then the degree-zero comparison gives the identity. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardDegreeZeroFppfIso_inv_comp_toFppf
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] :
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv ≫
      rigidifiedPicardDegreeZeroToFppf f x₀ hx₀ = 𝟙 _ := by
  simpa only [rigidifiedPicardDegreeZeroFppfIso_hom] using
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv_hom_id

/-- Applying the degree-zero comparison and then its inverse gives the identity. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardDegreeZeroToFppf_comp_fppfIso_inv
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] :
    rigidifiedPicardDegreeZeroToFppf f x₀ hx₀ ≫
      (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv = 𝟙 _ := by
  simpa only [rigidifiedPicardDegreeZeroFppfIso_hom] using
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).hom_inv_id

/-- The degree-zero comparison recovers any sheaf section from its inverse image. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroToFppf_app_inv_app
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (b : (relativePicardDegreeZeroFppfSheaf f).obj.obj T) :
    (rigidifiedPicardDegreeZeroToFppf f x₀ hx₀).app T
      ((rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app T b) = b := by
  simpa only [rigidifiedPicardDegreeZeroFppfIso_hom] using
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv_hom_id_app_apply T b

-- Cancel the composite before simplification expands the forward map.
/-- The forward additive comparison recovers a sheaf section from its inverse image. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroFppfIso_hom_app_inv_app
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (b : (relativePicardDegreeZeroFppfSheaf f).obj.obj T) :
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).hom.app T
      ((rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app T b) = b :=
  (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv_hom_id_app_apply T b

/-- The inverse comparison recovers a rigidified section from its image in the sheaf. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroFppfIso_inv_app_toFppf_app
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (c : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ CommGrpCat.toAddCommGrp).obj T) :
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app T
      ((rigidifiedPicardDegreeZeroToFppf f x₀ hx₀).app T c) = c := by
  simpa only [rigidifiedPicardDegreeZeroFppfIso_hom] using
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).hom_inv_id_app_apply T c

-- Cancel the composite before simplification expands the forward map.
/-- The inverse additive comparison recovers a rigidified degree-zero section from its image. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroFppfIso_inv_app_hom_app
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (c : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ CommGrpCat.toAddCommGrp).obj T) :
    (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app T
      ((rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).hom.app T c) = c :=
  (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).hom_inv_id_app_apply T c

/-- The inverse comparison sends a sheafified degree-zero class to its rigidification. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroFppfIso_inv_app_toFppfSheaf
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (b : (relativePicardDegreeZeroFunctor f).obj T) :
    dsimp% only [Functor.comp_obj] (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app T
        ((relativePicardDegreeZeroToFppfSheaf f).app T
          (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul b))) =
      Additive.ofMul ((relativePicardDegreeZeroToRigidified f x₀ hx₀).app T b) := by
  let c := (relativePicardDegreeZeroToRigidified f x₀ hx₀).app T b
  have h := rigidifiedPicardDegreeZeroFppfIso_inv_app_toFppf_app f x₀ hx₀
    (T := T) (Additive.ofMul c)
  have hmap := rigidifiedPicardDegreeZeroToFppf_app_apply f x₀ hx₀ c
  have hc : (rigidifiedPicardDegreeZeroToRelative f x₀ hx₀).app T c = b :=
    rigidifiedPicardDegreeZeroToRelative_app_relativePicardDegreeZeroToRigidified f x₀ hx₀ T b
  rw [hc] at hmap
  exact (congrArg ((rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app T)
    hmap).symm.trans h

/-- Forget the additive structure of the comparison to transport a representation of the
degree-zero fppf Picard sheaf to the rigidified degree-zero presheaf. -/
def rigidifiedPicardDegreeZeroFppfIsoOfMul
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] :
    rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat ≅
      (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  Functor.isoWhiskerRight (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀) (forget AddCommGrpCat)

/-- The underlying comparison forgets the rigidification and sheafifies the class. -/
@[simp]
theorem rigidifiedPicardDegreeZeroFppfIsoOfMul_hom_app_apply
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (c : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ToType ((rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj T))
        (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
        ((rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).hom.app T) c =
      (relativePicardDegreeZeroToFppfSheafOfMul f).app T
        ((rigidifiedPicardDegreeZeroToRelative f x₀ hx₀).app T c) := by
  rw [relativePicardDegreeZeroToFppfSheafOfMul_app_apply]
  -- Forgetting the additive structure preserves the component's action on classes.
  change (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).hom.app T (Additive.ofMul c) = _
  rw [rigidifiedPicardDegreeZeroFppfIso_hom, rigidifiedPicardDegreeZeroToFppf_app_apply]

/-- The inverse comparison on a sheaf section forgets the additive notation on its inverse
image under the comparison of abelian groups. -/
@[simp]
theorem rigidifiedPicardDegreeZeroFppfIsoOfMul_inv_app_apply
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (b : (relativePicardDegreeZeroFppfSheaf f).obj.obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
        (Y := ToType ((rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj T))
        ((rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv.app T) b =
      Additive.toMul ((rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app T b) := by
  unfold rigidifiedPicardDegreeZeroFppfIsoOfMul
  rfl

/-- The inverse of the underlying comparison restores the rigidification of a sheafified class. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroFppfIsoOfMul_inv_app_toFppfSheafOfMul
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (b : (relativePicardDegreeZeroFunctor f).obj T) :
    (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv.app T
        ((relativePicardDegreeZeroToFppfSheafOfMul f).app T b) =
      (relativePicardDegreeZeroToRigidified f x₀ hx₀).app T b := by
  rw [relativePicardDegreeZeroToFppfSheafOfMul_app_apply]
  -- Whiskering with `forget` leaves the component unchanged on underlying classes.
  exact rigidifiedPicardDegreeZeroFppfIso_inv_app_toFppfSheaf f x₀ hx₀ b

/-- Applying the forward comparison and then its inverse recovers the rigidified class. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroFppfIsoOfMul_inv_app_hom_app
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (c : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj T) :
    (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv.app T
      ((rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).hom.app T c) = c :=
  (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).hom_inv_id_app_apply T c

/-- The underlying forward comparison recovers any sheaf section from its inverse image. -/
@[simp↓]
theorem rigidifiedPicardDegreeZeroFppfIsoOfMul_hom_app_inv_app
    [IsIso (relativePicardDegreeZeroToFppfSheaf f)] {T : (Over S)ᵒᵖ}
    (b : (relativePicardDegreeZeroFppfSheaf f).obj.obj T) :
    (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).hom.app T
      ((rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv.app T b) = b :=
  (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv_hom_id_app_apply T b

variable {f} {J : Over S}
  (hJ : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)
  [IsIso (relativePicardDegreeZeroToFppfSheaf f)]

/-- A representative of the degree-zero fppf Picard sheaf also represents the rigidified
degree-zero Picard functor when the degree-zero comparison is invertible. -/
def _root_.CategoryTheory.Functor.RepresentableBy.toRigidifiedPicardDegreeZero :
    (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J :=
  hJ.ofIso (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).symm

/-- Evaluation of the transported representation restores the rigidification of the
degree-zero fppf class. -/
-- Evaluate the represented formula before simplifying the coerced function application.
@[simp↓]
theorem _root_.CategoryTheory.Functor.RepresentableBy.toRigidifiedPicardDegreeZero_homEquiv_apply
    {T : Over S} (a : T ⟶ J) :
    (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).homEquiv a =
      (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv.app (op T) (hJ.homEquiv a) := by
  rw [Functor.RepresentableBy.toRigidifiedPicardDegreeZero,
    Functor.RepresentableBy.ofIso_homEquiv_apply, Iso.symm_hom]

/-- Rigidification turns an additive representing law into tensor multiplication. -/
theorem _root_.CategoryTheory.Functor.RepresentableBy.toRigidifiedPicardDegreeZero_homEquiv_mul
    [MonObj J] {T : Over S} (a b : T ⟶ J)
    (hmul : hJ.homEquiv (a * b) = hJ.homEquiv a + hJ.homEquiv b) :
    (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).homEquiv (a * b) =
      (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).homEquiv a *
        (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).homEquiv b := by
  let eval := (rigidifiedPicardDegreeZeroFppfIsoOfMul f x₀ hx₀).inv.app (op T)
  let e := (rigidifiedPicardDegreeZeroFppfIso f x₀ hx₀).inv.app (op T)
  let a' := hJ.homEquiv a
  let b' := hJ.homEquiv b
  have h := rigidifiedPicardDegreeZeroFppfIsoOfMul_inv_app_apply f x₀ hx₀ (T := op T)
  let toMul (c : Additive ((rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj (op T))) :
      (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj (op T) := Additive.toMul c
  calc
    _ = eval (hJ.homEquiv (a * b)) := hJ.toRigidifiedPicardDegreeZero_homEquiv_apply x₀ hx₀ _
    _ = eval (a' + b') := congrArg eval hmul
    _ = toMul (e (a' + b')) := h (a' + b')
    _ = toMul (e a') * toMul (e b') := congrArg toMul (map_add e.hom a' b')
    _ = eval a' * eval b' := congrArg₂ (· * ·) (h a').symm (h b').symm
    _ = _ := congrArg₂ (· * ·)
      (hJ.toRigidifiedPicardDegreeZero_homEquiv_apply x₀ hx₀ a).symm
      (hJ.toRigidifiedPicardDegreeZero_homEquiv_apply x₀ hx₀ b).symm

end

end TauCeti.AlgebraicGeometry
