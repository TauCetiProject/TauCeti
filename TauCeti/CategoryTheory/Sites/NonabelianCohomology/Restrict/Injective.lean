/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict.Basic
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Injectivity of restriction of torsor classes

For a continuous, cocontinuous, representably flat functor, an equivariant map
of restricted torsors extends to a morphism of the original torsors.
-/

public noncomputable section

open CategoryTheory Opposite

universe v v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [hContinuous : F.IsContinuous J K] [hCocontinuous : F.IsCocontinuous J K]
  {G : Sheaf K GrpCat.{v}} {P Q : Torsor G}
  (α : P.restrict J F ⟶ Q.restrict J F)

private abbrev basisApp (U : C) (p : P.sheaf.obj.obj (op (F.obj U))) :
    Q.sheaf.obj.obj (op (F.obj U)) :=
  α.hom.hom.app (op U) p

private lemma basisApp_naturality {U V : C} (f : U ⟶ V)
    (p : P.sheaf.obj.obj (op (F.obj V))) :
    Q.sheaf.obj.map (F.map f).op (basisApp α V p) =
      basisApp α U (P.sheaf.obj.map (F.map f).op p) :=
  (NatTrans.naturality_apply α.hom.hom f.op p).symm

include hContinuous hCocontinuous in
private lemma coversTop_image [RepresentablyFlat F] :
    K.CoversTop (fun U : {U : C // Nonempty (P.sheaf.obj.obj (op (F.obj U)))} ↦
      F.obj U.val) := by
  intro Y
  obtain ⟨t⟩ := IsCofiltered.nonempty (C := StructuredArrow Y F)
  have h := (CoverPreserving.of_isContinuous (F := F) (J := J) (K := K)).cover_preserve
    ((P.restrict J F).coversTop t.right)
  refine K.superset_covering ?_ (K.pullback_stable t.hom h)
  rintro Z g ⟨U, f, a, ⟨⟨V, hV⟩, ⟨b⟩⟩, -⟩
  exact ⟨⟨V, hV⟩, ⟨a ≫ F.map b⟩⟩

private lemma sdiv_basisApp_eq [RepresentablyFlat F] {Y : D} {U V : C}
    (f : Y ⟶ F.obj U) (g : Y ⟶ F.obj V)
    (p : P.sheaf.obj.obj (op (F.obj U))) (q : P.sheaf.obj.obj (op (F.obj V))) :
    P.sdiv (P.sheaf.obj.map f.op p) (P.sheaf.obj.map g.op q) =
      Q.sdiv (Q.sheaf.obj.map f.op (basisApp α U p))
        (Q.sheaf.obj.map g.op (basisApp α V q)) := by
  obtain ⟨W, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs
    (StructuredArrow.mk f) (StructuredArrow.mk g)
  have ha : W.hom ≫ F.map a.right = f := StructuredArrow.w a
  have hb : W.hom ≫ F.map b.right = g := StructuredArrow.w b
  rw [← ha, ← hb]
  simp only [op_comp, Functor.map_comp_apply]
  rw [basisApp_naturality α (V := U) a.right p, basisApp_naturality α (V := V) b.right q,
    ← P.map_sdiv, ← Q.map_sdiv]
  have hrestrict (R : Torsor G) (x y : R.sheaf.obj.obj (op (F.obj W.right))) :
      (R.restrict J F).sdiv (U := op W.right) x y = R.sdiv x y :=
    ((R.restrict J F).eq_sdiv_of_smul_eq (R.sdiv_smul x y)).symm
  let p' := P.sheaf.obj.map (F.map a.right).op p
  let q' := P.sheaf.obj.map (F.map b.right).op q
  have h := α.sdiv_map (U := op W.right) p' q'
  exact congrArg (G.obj.map W.hom.op) <| (hrestrict P p' q').symm.trans
    (h.symm.trans (hrestrict Q (basisApp α W.right p') (basisApp α W.right q')))

private lemma exists_hom_app_eq_basisApp [RepresentablyFlat F] :
    ∃ f : P ⟶ Q, ∀ U : {U : C // Nonempty (P.sheaf.obj.obj (op (F.obj U)))},
      f.hom.hom.app (op (F.obj U.val)) U.property.some =
        basisApp α U.val U.property.some :=
  Torsor.exists_hom_app_eq_of_sdiv_eq (coversTop_image (J := J) (P := P) (F := F))
    (fun U ↦ U.property.some) (fun U ↦ basisApp α U.val U.property.some)
    (by
      intro Z i j f g
      exact sdiv_basisApp_eq α f g _ _)

/-- An equivariant morphism of restricted torsors gives a morphism of the original torsors
when the restriction functor is continuous, cocontinuous and representably flat. -/
def Torsor.homOfRestrict [RepresentablyFlat F] : P ⟶ Q :=
  (exists_hom_app_eq_basisApp α).choose

/-- Restriction of the extended torsor morphism recovers the supplied morphism. -/
@[simp]
theorem Torsor.restrictMap_homOfRestrict [RepresentablyFlat F] :
    Torsor.restrictMap J F (Torsor.homOfRestrict α) = α := by
  refine Torsor.hom_ext_of_coversTop (P.restrict J F).coversTop
    (fun U ↦ U.property.some) ?_
  rintro ⟨U, hU⟩
  rw [Torsor.restrictMap_hom, Functor.sheafPushforwardContinuous_map_hom_app]
  exact (exists_hom_app_eq_basisApp α).choose_spec ⟨U, hU⟩

/-- The extension agrees with the supplied morphism on sections over each image object. -/
@[simp]
theorem Torsor.homOfRestrict_hom_app [RepresentablyFlat F] (U : C)
    (p : P.sheaf.obj.obj (op (F.obj U))) :
    (Torsor.homOfRestrict α).hom.hom.app (op (F.obj U)) p = α.hom.hom.app (op U) p := by
  have hU := congrArg (fun f : P.restrict J F ⟶ Q.restrict J F ↦ f.hom.hom.app (op U) p)
    (Torsor.restrictMap_homOfRestrict α)
  rw [Torsor.restrictMap_hom, Functor.sheafPushforwardContinuous_map_hom_app] at hU
  exact hU

/-- A continuous, cocontinuous, representably flat functor detects equality of torsor classes. -/
theorem NonabelianH1.restrict_injective [RepresentablyFlat F] :
    Function.Injective (NonabelianH1.restrict J F (G := G)) := by
  intro x y
  obtain ⟨P, rfl⟩ := NonabelianH1.mk_surjective x
  obtain ⟨Q, rfl⟩ := NonabelianH1.mk_surjective y
  rw [NonabelianH1.restrict_mk, NonabelianH1.restrict_mk, NonabelianH1.mk_eq_mk_iff]
  intro ⟨e⟩
  exact NonabelianH1.mk_eq_mk_of_hom (Torsor.homOfRestrict e.hom)

end CategoryTheory.Sheaf
