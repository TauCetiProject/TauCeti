/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Poincare

/-!
# The Poincaré bundle on a Picard component

The universal rigidified line bundle on the degree `d` component represents the
underlying line-bundle class of each parameter. At field-valued points its Euler
degree is `d`. If the full Picard scheme exists, this bundle is rigidified
isomorphic to the restriction of its Poincaré bundle.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
  (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀) (d : ℤ)
  [HasPicardComponent f d]

private def componentToRigidified : (relativePicardDegreeFppfSubfunctor f d).toFunctor ⟶
    rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat :=
  (relativePicardDegreeFppfSubfunctor f d).ι ≫
    Functor.whiskerRight (rigidifiedPicardFppfIso f x₀ hx₀ hRigid).inv (forget AddCommGrpCat)

/-- The universal rigidified line bundle on the degree `d` Picard component. -/
def picardComponentPoincareLineBundle :
    RigidifiedLineBundle (baseChangeSection f x₀ hx₀ (picardComponent f d)) :=
  (picardComponentRepresentableBy f d).universalRigidifiedLineBundle
    (componentToRigidified f x₀ hx₀ hRigid d)

/-- Pulling back the component Poincaré bundle gives the rigidified class of the parameter. -/
theorem mk_pullback_picardComponentPoincareLineBundle {T : Over S} (φ : T ⟶ picardComponent f d) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ)
      (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)) =
    (rigidifiedPicardFppfIso f x₀ hx₀ hRigid).inv.app (op T)
      ((picardComponentRepresentableBy f d).homEquiv φ).val :=
  (picardComponentRepresentableBy f d).mk_pullback_universalRigidifiedLineBundle
    (componentToRigidified f x₀ hx₀ hRigid d) φ

/-- The component bundle is rigidified isomorphic to the restriction of the full Poincaré bundle. -/
theorem nonempty_rigidifiedIso_picardComponentPoincareLineBundle [HasPicardScheme f] :
    Nonempty (RigidifiedIso (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)
      ((poincareLineBundle f x₀ hx₀ hRigid).pullback
        (baseChangeSection_comp_baseChangeMap f x₀ hx₀ (picardComponentι f d)))) := by
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [mk_pullback_poincareLineBundle, rigidifiedPicardSchemeIso_hom_app,
    ← Category.id_comp (picardComponentι f d),
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  exact (picardComponentRepresentableBy f d).mk_universalRigidifiedLineBundle
    (componentToRigidified f x₀ hx₀ hRigid d)

/-- The underlying line bundle of the Poincaré bundle at a parameter in the
degree `d` component has the class specified by that parameter. -/
theorem relativePicardToFppfSheaf_app_mk_lineBundle_pullback_picardComponentPoincareLineBundle
    {T : Over S} (φ : T ⟶ picardComponent f d) :
    (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
      (LineBundleClass.mk (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ)
        (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle)) =
      ((picardComponentRepresentableBy f d).homEquiv φ).val := by
  rw [← rigidifiedPicardFppfIso_hom_app_mk f x₀ hx₀ hRigid,
    mk_pullback_picardComponentPoincareLineBundle]
  exact Iso.inv_hom_id_apply ((rigidifiedPicardFppfIso f x₀ hx₀ hRigid).app (op T)) _

/-- The Poincaré line bundle at a field-valued point of the degree `d` component
has Euler degree `d`. -/
theorem eulerDegree_lineBundle_pullback_picardComponentPoincareLineBundle
    {K : Type u} [Field K] {g : Spec (.of K) ⟶ S}
    [CompactSpace ↥(pullback g f)] [QuasiSeparatedSpace ↥(pullback g f)]
    (φ : Over.mk g ⟶ picardComponent f d) :
    letI : (pullback (Over.mk g).hom f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
    (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ)
      (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.eulerDegree K = d := by
  let : (pullback (Over.mk g).hom f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  rw [← LineBundleClass.eulerDegree_mk]
  apply (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
    f g _).mp
  rw [relativePicardToFppfSheaf_app_mk_lineBundle_pullback_picardComponentPoincareLineBundle]
  exact ((picardComponentRepresentableBy f d).homEquiv φ).property

end

end TauCeti.AlgebraicGeometry
