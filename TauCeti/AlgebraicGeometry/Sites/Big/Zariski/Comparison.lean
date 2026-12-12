/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.AlgebraicGeometry.Sites.Big.GmGrp
public import TauCeti.CategoryTheory.Sites.Units
import Mathlib.CategoryTheory.Products.Basic

/-!
# The small and big Zariski sites

The functor from open subsets of a scheme to its open subschemes is representably flat,
continuous, and cocontinuous for the Zariski topologies. Restriction along this functor
identifies the big multiplicative group with the units of the small structure sheaf.

The equivalence `Scheme.restrictedZariskiUnitsObjEquiv` describes its sections on an
open subscheme, and `Scheme.restrictedZariskiUnits_map_restrictedZariskiUnitsObjEquiv`
computes restriction of those sections.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

instance representablyFlat_restrictFunctor : RepresentablyFlat X.restrictFunctor where
  cofiltered A := by
    have ht : (A.hom ≫ X.topIso.inv) ≫ (⊤ : X.Opens).ι = A.hom := by
      rw [Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
    let t : StructuredArrow A X.restrictFunctor :=
      StructuredArrow.mk (Y := ⊤) (Over.homMk (A.hom ≫ X.topIso.inv) ht)
    refine { nonempty := ⟨t⟩, cone_objs := ?_, cone_maps := ?_ }
    · intro p q
      let h := isPullback_opens_inf p.right q.right
      let a : A.left ⟶ p.right.toScheme := p.hom.left
      let b : A.left ⟶ q.right.toScheme := q.hom.left
      have hw : a ≫ p.right.ι = b ≫ q.right.ι :=
        (Over.w p.hom).trans (Over.w q.hom).symm
      have hι : h.lift a b hw ≫ (p.right ⊓ q.right).ι = A.hom := by
        rw [← X.homOfLE_ι (U := p.right ⊓ q.right) (V := p.right) inf_le_left,
          ← Category.assoc]
        exact (congrArg (· ≫ p.right.ι) (h.lift_fst a b hw)).trans (Over.w p.hom)
      let v : StructuredArrow A X.restrictFunctor :=
        StructuredArrow.mk (Y := p.right ⊓ q.right)
          (Over.homMk (h.lift a b hw) hι)
      refine ⟨v, StructuredArrow.homMk (homOfLE inf_le_left) ?_,
        StructuredArrow.homMk (homOfLE inf_le_right) ?_, trivial⟩
      · ext1
        exact h.lift_fst _ _ _
      · ext1
        exact h.lift_snd _ _ _
    · intro p _ f g
      refine ⟨p, 𝟙 _, ?_⟩
      rw [Category.id_comp, Category.id_comp]
      exact StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

/-- Open-subscheme inclusions send small Zariski covering families to big Zariski covers. -/
theorem coverPreserving_restrictFunctor :
    CoverPreserving (Opens.grothendieckTopology X) (zariskiTopology.over X) X.restrictFunctor where
  cover_preserve {U R} hR := by
    let ι := {p : Σ V : X.Opens, V ⟶ U // R p.2}
    refine GrothendieckTopology.superset_covering _ (S := Sieve.ofArrows
      (fun i : ι ↦ X.restrictFunctor.obj i.val.1)
      (fun i ↦ X.restrictFunctor.map i.val.2)) ?_ ?_
    · rintro _ _ ⟨_, _, _, ⟨i⟩, rfl⟩
      exact Sieve.downward_closed _ (Sieve.image_mem_functorPushforward _ _ i.property) _
    · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      apply Precoverage.generate_mem_toGrothendieck
      rw [ofArrows_mem_precoverage_iff]
      refine ⟨fun x ↦ ?_, fun i ↦ inferInstanceAs (IsOpenImmersion (X.homOfLE i.val.2.le))⟩
      obtain ⟨V, f, hf, hx⟩ := hR x.val x.property
      exact ⟨⟨⟨V, f⟩, hf⟩, ⟨x.val, hx⟩, Subtype.ext (X.homOfLE_apply f.le ⟨x.val, hx⟩)⟩

instance isContinuous_restrictFunctor :
    X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) (zariskiTopology.over X) :=
  Functor.isContinuous_iff_coverPreserving.2 (coverPreserving_restrictFunctor X)

instance isCocontinuous_restrictFunctor :
    X.restrictFunctor.IsCocontinuous (Opens.grothendieckTopology X) (zariskiTopology.over X) where
  cover_lift {U R} hR := by
    rw [GrothendieckTopology.mem_over_iff] at hR
    obtain ⟨(𝒰 : U.toScheme.OpenCover), h𝒰⟩ := exists_cover_of_mem_grothendieckTopology hR
    intro x hx
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq ⟨x, hx⟩
    let f := 𝒰.f i
    let V : X.Opens := U.ι ''ᵁ f.opensRange
    let j : V ⟶ U := homOfLE (U.ι_image_le _)
    let e := U.ι.isoImage f.opensRange
    let g : V.toScheme ⟶ 𝒰.X i := e.inv ≫ f.isoOpensRange.inv
    have hg : g ≫ f = X.homOfLE j.le := by
      apply (cancel_mono U.ι).1
      rw [Category.assoc, X.homOfLE_ι]
      simp only [g, Category.assoc]
      rw [← Category.assoc f.isoOpensRange.inv f U.ι, f.isoOpensRange_inv_comp]
      exact U.ι.isoImage_inv_ι f.opensRange
    have hf := (Sieve.overEquiv_iff _ f).1 (h𝒰 _ _ (.mk i))
    have hj : g ≫ (f ≫ U.ι) = V.ι := by
      rw [← Category.assoc, hg, X.homOfLE_ι]
    let k : X.restrictFunctor.obj V ⟶ Over.mk (f ≫ U.ι) :=
      Over.homMk g hj
    let a : Over.mk (f ≫ U.ι) ⟶ X.restrictFunctor.obj U := Over.homMk f rfl
    refine ⟨V, j, ?_, ?_⟩
    · have hh : k ≫ a = X.restrictFunctor.map j := by
        ext1
        exact hg
      -- The pulled-back sieve tests membership of the open immersion in the original sieve.
      change R (X.restrictFunctor.map j)
      exact hh ▸ R.downward_closed hf k
    · exact ⟨f y, ⟨y, rfl⟩, congrArg Subtype.val hy⟩

noncomputable section

/-- The multiplicative-group sheaf restricted from the big Zariski site to the opens. -/
abbrev restrictedZariskiUnits : Sheaf (Opens.grothendieckTopology X) GrpCat.{u} :=
  (X.restrictFunctor.sheafPushforwardContinuous GrpCat.{u}
    (Opens.grothendieckTopology X) (Scheme.zariskiTopology.over X)).obj
      (Scheme.GmGrp X Scheme.zariskiTopology Scheme.zariskiTopology_le_fpqcTopology)

/-- The sections of the restricted multiplicative group on an open are the units of the
global functions on the corresponding open subscheme. -/
def restrictedZariskiUnitsObjEquiv (U : X.Opens) :
    Γ(U.toScheme, ⊤)ˣ ≃* X.restrictedZariskiUnits.obj.obj (op U) :=
  Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology) (X.restrictFunctor.obj U)

/-- Evaluation of the sections equivalence agrees with the big-site equivalence
on the open subscheme. -/
theorem restrictedZariskiUnitsObjEquiv_apply (U : X.Opens) (r : Γ(U.toScheme, ⊤)ˣ) :
    X.restrictedZariskiUnitsObjEquiv U r =
      Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
        (X.restrictFunctor.obj U) r := (rfl)

/-- Restriction of a section corresponds to pulling its unit back along the open inclusion. -/
@[simp↓]
theorem restrictedZariskiUnits_map_restrictedZariskiUnitsObjEquiv
    {U V : X.Opens} (i : U ⟶ V) (r : Γ(V.toScheme, ⊤)ˣ) :
    X.restrictedZariskiUnits.obj.map i.op (X.restrictedZariskiUnitsObjEquiv V r) =
      X.restrictedZariskiUnitsObjEquiv U (Units.map (X.homOfLE i.le).appTop.hom r) :=
  Scheme.GmGrp_map_GmGrpObjEquiv (X.restrictFunctor.map i) r

/-- The big multiplicative group restricts to the additive sheaf of units. -/
def restrictGmAddIso :
    (X.restrictFunctor.sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Scheme.zariskiTopology.over X)).obj
        ⟨(Scheme.Gm X).obj, Scheme.isSheaf_Gm_of_le X Scheme.zariskiTopology_le_fpqcTopology⟩ ≅
      (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight X.restrictFunctorΓ CommRingCat.additiveUnits)

/-- The big multiplicative group restricts to the group sheaf of units. -/
def restrictGmGrpIso :
    X.restrictedZariskiUnits ≅
      (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj
        ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf) :=
  ((abelianSheafToGrpSheafPushforwardIso (Opens.grothendieckTopology X)
    (Scheme.zariskiTopology.over X) X.restrictFunctor).app
      ⟨(Scheme.Gm X).obj, Scheme.isSheaf_Gm_of_le X Scheme.zariskiTopology_le_fpqcTopology⟩).symm ≪≫
    (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).mapIso X.restrictGmAddIso

/-- On an open, the additive comparison sends a unit through the restriction
identification of global functions. -/
@[simp↓]
theorem restrictGmAddIso_hom_app (U : X.Opensᵒᵖ)
    (r : Γ(U.unop.toScheme, ⊤)ˣ) :
    X.restrictGmAddIso.hom.hom.app U (Additive.ofMul r) =
      Additive.ofMul (Units.map (show Γ(U.unop.toScheme, ⊤) →+* Γ(X, U.unop) from
        (X.restrictFunctorΓ.hom.app U).hom).toMonoidHom r) := (rfl)

/-- On an open, the inverse additive comparison uses the inverse identification
of its ring of sections. -/
@[simp↓]
theorem restrictGmAddIso_inv_app (U : X.Opensᵒᵖ) (r : (X.presheaf.obj U)ˣ) :
    X.restrictGmAddIso.inv.hom.app U (Additive.ofMul r) =
      Additive.ofMul (Units.map (show Γ(X, U.unop) →+* Γ(U.unop.toScheme, ⊤) from
        (X.restrictFunctorΓ.inv.app U).hom).toMonoidHom r) := (rfl)

/-- The forward group comparison takes a big-site unit to the corresponding unit
in the small structure sheaf. -/
@[simp↓]
theorem restrictGmGrpIso_hom_app (U : X.Opensᵒᵖ) (r : Γ(U.unop.toScheme, ⊤)ˣ) :
    X.restrictGmGrpIso.hom.hom.app U (X.restrictedZariskiUnitsObjEquiv U.unop r) =
      abelianSheafToGrpSheafObjEquiv
        ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf) U
        (.ofAdd (Additive.ofMul (Units.map
          (show Γ(U.unop.toScheme, ⊤) →+* Γ(X, U.unop) from
            (X.restrictFunctorΓ.hom.app U).hom).toMonoidHom r))) := by
  let B : Sheaf (Scheme.zariskiTopology.over X) AddCommGrpCat.{u} :=
    ⟨(Scheme.Gm X).obj, Scheme.isSheaf_Gm_of_le X Scheme.zariskiTopology_le_fpqcTopology⟩
  let J := Opens.grothendieckTopology X
  let K := Scheme.zariskiTopology.over X
  let B' := (X.restrictFunctor.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj B
  let e := (abelianSheafToGrpSheafPushforwardIso J K X.restrictFunctor).app B
  have h : e.hom.hom.app U (abelianSheafToGrpSheafObjEquiv B' U (.ofAdd (.ofMul r))) =
      X.restrictedZariskiUnitsObjEquiv U.unop r :=
    (abelianSheafToGrpSheafPushforwardIso_hom_app_hom_app J K X.restrictFunctor B U
      (.ofAdd (.ofMul r))).trans (GmGrpObjEquiv_apply _ _).symm
  let q := (abelianSheafToGrpSheaf J).map X.restrictGmAddIso.hom
  let z := abelianSheafToGrpSheafObjEquiv B' U (.ofAdd (.ofMul r))
  have hcomp : e.hom ≫ X.restrictGmGrpIso.hom = q := e.hom_inv_id_assoc q
  rw [← h]
  have he := congrArg (fun g ↦ g.hom.app U z) hcomp
  refine he.trans ?_
  exact (abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv
    X.restrictGmAddIso.hom U (.ofAdd (.ofMul r))).trans
      (congrArg (fun b ↦ abelianSheafToGrpSheafObjEquiv _ U (.ofAdd b))
        (X.restrictGmAddIso_hom_app U r))

/-- The inverse group comparison takes a small-site unit to the corresponding unit
on the open subscheme. -/
@[simp↓]
theorem restrictGmGrpIso_inv_app (U : X.Opensᵒᵖ) (r : (X.presheaf.obj U)ˣ) :
    X.restrictGmGrpIso.inv.hom.app U
        (abelianSheafToGrpSheafObjEquiv
          ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf) U
          (.ofAdd (Additive.ofMul r))) =
      X.restrictedZariskiUnitsObjEquiv U.unop (Units.map
          (show Γ(X, U.unop) →+* Γ(U.unop.toScheme, ⊤) from
            (X.restrictFunctorΓ.inv.app U).hom).toMonoidHom r) := by
  let E := sheafToPresheaf (Opens.grothendieckTopology X) GrpCat ⋙
    (CategoryTheory.evaluation _ _).obj U
  let e := E.mapIso X.restrictGmGrpIso
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  let z := abelianSheafToGrpSheafObjEquiv
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf) U
      (.ofAdd (Additive.ofMul r))
  have h : e.hom (e.inv z) = z := ConcreteCategory.congr_hom e.inv_hom_id z
  refine h.trans ?_
  let f : Γ(U.unop.toScheme, ⊤) →+* Γ(X, U.unop) := (X.restrictFunctorΓ.hom.app U).hom
  let g : Γ(X, U.unop) →+* Γ(U.unop.toScheme, ⊤) := (X.restrictFunctorΓ.inv.app U).hom
  have hr : Units.map f.toMonoidHom (Units.map g.toMonoidHom r) = r := by
    apply Units.ext
    exact ConcreteCategory.congr_hom ((X.restrictFunctorΓ.app U).inv_hom_id) r.val
  exact ((X.restrictGmGrpIso_hom_app U (Units.map g.toMonoidHom r)).trans
    (congrArg (fun t : (X.presheaf.obj U)ˣ ↦
      abelianSheafToGrpSheafObjEquiv
        ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf) U
        (Multiplicative.ofAdd (Additive.ofMul t))) hr)).symm

end

end AlgebraicGeometry.Scheme
