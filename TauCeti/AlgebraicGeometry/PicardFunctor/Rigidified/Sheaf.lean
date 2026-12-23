/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Descent
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Sites.Over.Basic

/-! # The rigidified Picard sheaf

Trivial rigidified automorphisms on every base change make the rigidified Picard presheaf an
fpqc sheaf, and hence an fppf sheaf. Universal surjectivity on global functions suffices.

Under the same rigidity hypothesis, the relative Picard presheaf is an fppf sheaf and its
sheafification map is an isomorphism. The comparison `rigidifiedPicardFppfIso` identifies
rigidified classes with the relative Picard fppf sheaf.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open RigidifiedPicardDescent

universe u

section SheafCondition

variable {S X : Scheme.{u}} (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)

/-- The rigidified Picard presheaf satisfies fpqc descent if all rigidified line bundles on
base changes have trivial rigidified automorphisms. -/
theorem isSheaf_rigidifiedPicardFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardFunctor f s hs) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)).2
  rw [isSheaf_iff_isSheaf_of_type,
    over_toGrothendieck_eq_toGrothendieck_comap_forget,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{u}]
  intro T E
  rw [PreZeroHypercover.presieve₀, Presieve.isSheafFor_arrows_iff]
  intro x hx
  have cover : Sieve.ofArrows E.X E.f ∈ Scheme.fpqcTopology.over S T := by
    rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
    exact Precoverage.generate_mem_toGrothendieck E.mem₀
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows] at cover
  have hx_mk (i : E.I₀) :
      ∃ P : RigidifiedLineBundle (baseChangeSection f s hs (E.X i)),
        RigidifiedLineBundleClass.mk P = x i :=
    RigidifiedLineBundleClass.mk_surjective (x i)
  choose P hP using hx_mk
  have hcompat (V : Over S) (i j : E.I₀) (a : V ⟶ E.X i) (b : V ⟶ E.X j)
      (hab : a ≫ E.f i = b ≫ E.f j) :
      RigidifiedLineBundleClass.mk ((P i).pullback (baseChangeSection_comp_pullback_map f s hs a)) =
        RigidifiedLineBundleClass.mk ((P j).pullback
          (baseChangeSection_comp_pullback_map f s hs b)) := by
    rw [← rigidifiedPicardFunctor_map_mk, ← rigidifiedPicardFunctor_map_mk, hP, hP]
    exact hx i j V a b hab
  -- The underlying type of the presheaf at T is the quotient of rigidified bundles.
  change ∃! y : RigidifiedLineBundleClass (baseChangeSection f s hs T),
    ∀ i, (rigidifiedPicardFunctor f s hs).map (E.f i).op y = x i
  simpa only [hP] using RigidifiedPicardDescent.existsUnique_rigidifiedLineBundleClass_amalgamation
    f s hs E.f P hRigid cover hcompat

/-- Trivial rigidified automorphisms on all base changes imply the fppf sheaf condition. -/
theorem isSheaf_rigidifiedPicardFunctor_fppf_of_hasTrivialRigidifiedAutomorphisms
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (rigidifiedPicardFunctor f s hs) :=
  fun E ↦ Presieve.isSheaf_of_le _
    (GrothendieckTopology.over_mono Scheme.fppfTopology_le_fpqcTopology S)
    (isSheaf_rigidifiedPicardFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms f s hs hRigid E)

/-- Universal surjectivity on global functions implies the fpqc sheaf condition. -/
theorem isSheaf_rigidifiedPicardFunctor_fpqc_of_surjective_appTop
    (hΓ : ∀ T : Over S, Function.Surjective (pullback.fst T.hom f).appTop) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardFunctor f s hs) :=
  isSheaf_rigidifiedPicardFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms f s hs
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop f s hs hΓ)

/-- The rigidified Picard presheaf satisfies fppf descent under the same hypothesis. -/
theorem isSheaf_rigidifiedPicardFunctor_fppf_of_surjective_appTop
    (hΓ : ∀ T : Over S, Function.Surjective (pullback.fst T.hom f).appTop) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (rigidifiedPicardFunctor f s hs) :=
  isSheaf_rigidifiedPicardFunctor_fppf_of_hasTrivialRigidifiedAutomorphisms f s hs
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop f s hs hΓ)

end SheafCondition

section Comparison

open Opposite

variable {X S : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
  (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀)

/-- Forget the rigidification and write the relative Picard presheaf additively. -/
private noncomputable def rigidifiedPicardAddIso :
    rigidifiedPicardFunctor f x₀ hx₀ ⋙ CommGrpCat.toAddCommGrp ≅
      relativePicardAddPresheaf f :=
  Functor.isoWhiskerRight (rigidifiedPicardFunctorIso f x₀ hx₀) CommGrpCat.toAddCommGrp ≪≫
    eqToIso (relativePicardAddPresheaf_eq f).symm

include hRigid in
/-- Trivial rigidified automorphisms make the relative Picard presheaf an fppf sheaf. -/
theorem isSheaf_relativePicardAddPresheaf_fppf_of_hasTrivialRigidifiedAutomorphisms :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (relativePicardAddPresheaf f) :=
  (Presheaf.isSheaf_of_iso_iff (rigidifiedPicardAddIso f x₀ hx₀)).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ commGroupAddCommGroupEquivalence.functor
      (isSheaf_rigidifiedPicardFunctor_fppf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀ hRigid))

include hRigid in
/-- Sheafification is an isomorphism when rigidified automorphisms are trivial. -/
theorem isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms :
    IsIso (relativePicardToFppfSheaf f) := by
  rw [relativePicardToFppfSheaf_eq]
  have h :=
    isSheaf_relativePicardAddPresheaf_fppf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀ hRigid
  have := isIso_toSheafify (Scheme.fppfTopology.over S) h
  infer_instance

/-- With trivial rigidified automorphisms, rigidified classes realize the relative Picard fppf
sheaf. -/
noncomputable def rigidifiedPicardFppfIso :
    rigidifiedPicardFunctor f x₀ hx₀ ⋙ CommGrpCat.toAddCommGrp ≅
      (relativePicardFppfSheaf f).obj :=
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀ hRigid
  rigidifiedPicardAddIso f x₀ hx₀ ≪≫ asIso (relativePicardToFppfSheaf f)

/-- The comparison to the relative Picard sheaf sends a rigidified class to the
sheafified class of its underlying line bundle. -/
theorem rigidifiedPicardFppfIso_hom_app (T : Over S)
    (c : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)) :
    (rigidifiedPicardFppfIso f x₀ hx₀ hRigid).hom.app (op T) c =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) c.toLineBundleClass) := by
  simp only [rigidifiedPicardFppfIso, rigidifiedPicardAddIso, Iso.trans_hom, NatTrans.comp_app,
    asIso_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, eqToIso.hom]
  rw [relativePicardAddPresheafMk_eq]
  let φ := (relativePicardToFppfSheaf f).app (op T)
  let ψ := (eqToHom (relativePicardAddPresheaf_eq f).symm).app (op T)
  -- The additive functor applies the same underlying pointwise map as the multiplicative one.
  calc
    _ = φ (ψ (Additive.ofMul ((rigidifiedPicardFunctorIso f x₀ hx₀).hom.app (op T) c))) := (rfl)
    _ = _ := by rw [rigidifiedPicardFunctorIso_hom_app_apply]

/-- Forgetting the rigidification sends a represented class to the sheafified class of
its underlying line bundle. -/
@[simp↓]
theorem rigidifiedPicardFppfIso_hom_app_mk (T : Over S)
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) :
    (rigidifiedPicardFppfIso f x₀ hx₀ hRigid).hom.app (op T) (RigidifiedLineBundleClass.mk P) =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk P.lineBundle)) := by
  rw [rigidifiedPicardFppfIso_hom_app, RigidifiedLineBundleClass.toLineBundleClass_mk]

end Comparison

end TauCeti.AlgebraicGeometry
