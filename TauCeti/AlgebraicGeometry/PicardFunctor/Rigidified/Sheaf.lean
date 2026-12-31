/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Descent
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity
import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Sites.Over.Basic

/-! # The rigidified Picard sheaf

Trivial rigidified automorphisms on every base change make the rigidified Picard presheaf an
fpqc sheaf, and hence an fppf sheaf. Universal surjectivity on global functions suffices.
In particular, a line bundle class on `T ×_S X` is determined by its pullbacks along an fpqc cover
of `T` and along the base-changed section (`LineBundleClass.eq_of_pullback_baseChangeMap_eq`).

Under the same rigidity hypothesis, the relative Picard presheaf is an fppf sheaf and its
sheafification map is an isomorphism. The comparison `rigidifiedPicardFppfIso` identifies
rigidified classes with the relative Picard fppf sheaf. Through base change, the same holds after
restriction to schemes over a base `S'`: if the base change of `X` to `S'` has a section with
trivial rigidified automorphisms, then `Pic(T ×_S X) / Pic(T) → Pic_{X/S}(T)` is bijective for
every scheme `T` over `S'`
(`relativePicardToFppfSheaf_app_map_obj_bijective_of_hasTrivialRigidifiedAutomorphisms`).

If `f` is proper and flat with geometrically reduced and geometrically connected fibres over a
locally Noetherian scheme, then `f_* 𝒪_X = 𝒪_S` holds after every base change, so every section of
`f` has trivial rigidified automorphisms, and the relative Picard presheaf is an fppf sheaf
(`isIso_relativePicardToFppfSheaf_of_section`).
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
      RigidifiedLineBundleClass.mk ((P i).pullback
        (baseChangeSection_comp_baseChangeMap f s hs a)) =
        RigidifiedLineBundleClass.mk ((P j).pullback
          (baseChangeSection_comp_baseChangeMap f s hs b)) := by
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

/-- Let `s` be a section of `f : X ⟶ S` for which rigidified line bundles have trivial
automorphisms, and let `φ : T' ⟶ T` be an fpqc cover over `S`. Two line bundle classes on `T ×_S X`
are equal if their pullbacks to `T' ×_S X` are equal and their pullbacks along the base-changed
section `T ⟶ T ×_S X` are equal. -/
theorem LineBundleClass.eq_of_pullback_baseChangeMap_eq
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    {T' T : Over S} (φ : T' ⟶ T) [IsFpqcCover φ.left]
    {c d : LineBundleClass (Limits.pullback T.hom f)}
    (hcover : LineBundleClass.pullback (baseChangeMap f φ) c =
      LineBundleClass.pullback (baseChangeMap f φ) d)
    (hsection : LineBundleClass.pullback (baseChangeSection f s hs T) c =
      LineBundleClass.pullback (baseChangeSection f s hs T) d) : c = d := by
  -- The quotient `c / d` is the class of a line bundle rigidified along the section.
  obtain ⟨a, ha⟩ : c / d ∈ Set.range (RigidifiedLineBundleClass.toLineBundleClass
      (s := baseChangeSection f s hs T)) := by
    rw [RigidifiedLineBundleClass.range_toLineBundleClass, Set.mem_ofPred_eq,
      LineBundleClass.pullback_div, hsection, div_self']
  -- Restriction of rigidified classes along `φ` is injective, by the sheaf property.
  have hsheaf := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)).1
      (isSheaf_rigidifiedPicardFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms f s hs hRigid))
  have hinj := Presieve.isSeparatedFor_singleton.1 (Presieve.isSeparatedFor_iff_generate.2
    (hsheaf.isSeparated _ ((Scheme.fpqcTopology.generate_singleton_mem_over_iff φ).2
      (Precoverage.generate_mem_toGrothendieck
        ((isFpqcCover_iff_singleton_mem_fpqcPrecoverage φ.left).1 ‹_›)))))
  have hmap : (rigidifiedPicardFunctor f s hs).map φ.op a = 1 := by
    refine RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst f s hs T') ?_
    rw [rigidifiedPicardFunctor_map_apply, RigidifiedLineBundleClass.toLineBundleClass_pullback,
      ha, Quiver.Hom.unop_op, LineBundleClass.pullback_div, hcover, div_self']
    exact RigidifiedLineBundleClass.toLineBundleClass_one.symm
  have ha₁ : a = 1 :=
    hinj (hmap.trans (map_one ((rigidifiedPicardFunctor f s hs).map φ.op).hom).symm)
  rw [← div_eq_one, ← ha, ha₁, RigidifiedLineBundleClass.toLineBundleClass_one]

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

include hRigid in
/-- With trivial rigidified automorphisms, sheafification is bijective at every test scheme. -/
theorem relativePicardToFppfSheaf_app_bijective_of_hasTrivialRigidifiedAutomorphisms
    (T : Over S) :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op T)) := by
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀ hRigid
  exact ConcreteCategory.bijective_of_isIso _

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

section Section

variable {S X : Scheme.{u}} {f : X ⟶ S} [IsLocallyNoetherian S] [IsProper f] [Flat f]
  [GeometricallyReduced f] [GeometricallyConnected f]

/-- The relative Picard presheaf of a proper flat morphism with geometrically reduced and
geometrically connected fibres over a locally Noetherian scheme is an fppf sheaf if the morphism has
a section. -/
theorem isIso_relativePicardToFppfSheaf_of_section {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) :
    IsIso (relativePicardToFppfSheaf f) :=
  isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f x₀ hx₀
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop f x₀ hx₀ fun V ↦
      (f.appTop_pullback_fst_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
        V.hom).surjective)

end Section

section BaseChange

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- **Test schemes over a base change with trivial rigidified automorphisms.** Let `g : S' ⟶ S`
and let `σ` be a section of the base change `X' = S' ×_S X ⟶ S'` along which line bundles on every
base change of `X'` have no nontrivial rigidified automorphisms. Then for every scheme `T` over
`S'`, viewed over `S` through `g`, the canonical map `Pic(T ×_S X) / Pic(T) → Pic_{X/S}(T)` is
bijective. -/
theorem relativePicardToFppfSheaf_app_map_obj_bijective_of_hasTrivialRigidifiedAutomorphisms
    {S' : Scheme.{u}} (g : S' ⟶ S) (σ : S' ⟶ pullback g f) (hσ : σ ≫ pullback.fst g f = 𝟙 _)
    (hRigid : HasTrivialRigidifiedAutomorphisms (pullback.fst g f) σ hσ) (T : Over S') :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op ((Over.map g).obj T))) := by
  -- Rigidified along `σ`, the relative Picard presheaf of `X' ⟶ S'` is an fppf sheaf.
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms
    (pullback.fst g f) σ hσ hRigid
  -- Up to the base change isomorphisms of the presheaves and of the sheaves, the map at `T` is
  -- the sheafification map of `X' ⟶ S'` at `T`, which is an isomorphism.
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativePicardToFppfSheaf_comp_baseChangeIso_hom f g) (op T))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app] at h
  refine (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso
    ((relativePicardAddPresheafBaseChangeIso f g).hom.app (op T)))).mp ?_
  have key : (relativePicardToFppfSheaf f).app (op ((Over.map g).obj T)) ∘
      (relativePicardAddPresheafBaseChangeIso f g).hom.app (op T) =
      (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T) ∘
        (relativePicardToFppfSheaf (pullback.fst g f)).app (op T) :=
    funext fun x ↦ (h x).symm
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

end BaseChange

end TauCeti.AlgebraicGeometry
