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

The restriction of the Poincaré line bundle to the degree `d` component
represents the underlying line-bundle class of each parameter. At field-valued
points its Euler degree is `d`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
  (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀) (d : ℤ)
  [HasPicardScheme f] [HasPicardComponent f d]

/-- The Poincaré line bundle restricted to the degree `d` Picard component. -/
def picardComponentPoincareLineBundle :
    RigidifiedLineBundle (baseChangeSection f x₀ hx₀ (picardComponent f d)) :=
  RigidifiedLineBundle.pullback
    (baseChangeSection_comp_pullback_map f x₀ hx₀ (picardComponentι f d))
    (poincareLineBundle f x₀ hx₀ hRigid)

/-- The Poincaré bundle on the component is the pullback along the component inclusion. -/
theorem picardComponentPoincareLineBundle_def :
    picardComponentPoincareLineBundle f x₀ hx₀ hRigid d =
      (poincareLineBundle f x₀ hx₀ hRigid).pullback
        (baseChangeSection_comp_pullback_map f x₀ hx₀ (picardComponentι f d)) := by
  unfold picardComponentPoincareLineBundle
  exact Eq.refl _

/-- The underlying line bundle of the Poincaré bundle at a parameter in the
degree `d` component has the class specified by that parameter. -/
theorem relativePicardToFppfSheaf_app_mk_lineBundle_pullback_picardComponentPoincareLineBundle
    {T : Over S} (φ : T ⟶ picardComponent f d) :
    (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
      (LineBundleClass.mk (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle)) =
      ((picardComponentRepresentableBy f d).homEquiv φ).val := by
  have h := RigidifiedLineBundleClass.mk_eq_mk_iff.mpr
    ⟨rigidifiedParameterPullbackCompIso f x₀ hx₀ φ (picardComponentι f d)
      (poincareLineBundle f x₀ hx₀ hRigid)⟩
  rw [← rigidifiedPicardFppfIso_hom_app_mk f x₀ hx₀ hRigid,
    picardComponentPoincareLineBundle_def, h, mk_pullback_poincareLineBundle,
    rigidifiedPicardSchemeIso_hom_app,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  exact Iso.inv_hom_id_apply ((rigidifiedPicardFppfIso f x₀ hx₀ hRigid).app (op T)) _

/-- The Poincaré line bundle at a field-valued point of the degree `d` component
has Euler degree `d`. -/
theorem eulerDegree_lineBundle_pullback_picardComponentPoincareLineBundle [IsProper f]
    {K : Type u} [Field K]
    {g : Spec (.of K) ⟶ S} (φ : Over.mk g ⟶ picardComponent f d) :
    letI : (pullback (Over.mk g).hom f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
    (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
      (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.eulerDegree K = d := by
  let : (pullback (Over.mk g).hom f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have : CompactSpace ↥(pullback g f) :=
    (quasiCompact_iff_compactSpace (pullback.fst g f)).mp inferInstance
  have : QuasiSeparatedSpace ↥(pullback g f) :=
    (quasiSeparated_iff_quasiSeparatedSpace (pullback.fst g f)).mp inferInstance
  rw [← LineBundleClass.eulerDegree_mk]
  apply (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
    f g _).mp
  rw [relativePicardToFppfSheaf_app_mk_lineBundle_pullback_picardComponentPoincareLineBundle]
  exact ((picardComponentRepresentableBy f d).homEquiv φ).property

end

end TauCeti.AlgebraicGeometry
