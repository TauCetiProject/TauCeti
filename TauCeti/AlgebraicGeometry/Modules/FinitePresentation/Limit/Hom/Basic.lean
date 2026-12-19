/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Affine
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Descent
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Limits.Affine.Basic

/-!
# Morphisms of sheaves on affine inverse limits

For a cofiltered limit of affine schemes, a morphism between the pullbacks of
two quasicoherent modules at a stage descends to a later stage if its source
is finitely presented. Equality is detected at a later stage if its source
is of finite type.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Limits hiding pullback
open Scheme.Hom
open scoped ChangeOfRings TensorProduct

universe u

namespace CategoryTheory.Functor

noncomputable section

variable {X Y Z : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine Z]

private abbrev pullbackTriangleIso (p : Z ⟶ Y) (f : Y ⟶ X) {q : Z ⟶ X} (h : p ≫ f = q) :
    pullback f ⋙ pullback p ≅ pullback q :=
  pullbackComp p f ≪≫ pullbackCongr h

private theorem exists_pullback_factorization_of_sections
    (p : Z ⟶ Y) (f : Y ⟶ X) {q : Z ⟶ X} (h : p ≫ f = q)
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (α : (pullback q).obj M ⟶ (pullback q).obj N)
    (β : (ModuleCat.extendScalars f.appTop.hom).obj ((Scheme.Modules.sectionsFunctor
        (⊤ : X.Opens)).obj M) ⟶
      (ModuleCat.extendScalars f.appTop.hom).obj ((Scheme.Modules.sectionsFunctor
        (⊤ : X.Opens)).obj N))
    (hβ : (pullbackSectionsIso q M).hom ≫ (Scheme.Modules.sectionsFunctor (⊤ : Z.Opens)).map α ≫
        (pullbackSectionsIso q N).inv ≫ (ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom
          q.appTop.hom (by rw [← h, Scheme.Hom.comp_appTop]; rfl)).hom.app
            ((Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).obj N) =
      (ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom q.appTop.hom
        (by rw [← h, Scheme.Hom.comp_appTop]; rfl)).hom.app _ ≫
          (ModuleCat.extendScalars p.appTop.hom).map β) :
    ∃ γ : (pullback f).obj M ⟶ (pullback f).obj N,
      (pullback p).map γ ≫ (pullbackTriangleIso p f h).hom.app N =
        (pullbackTriangleIso p f h).hom.app M ≫ α := by
  let GX := Scheme.Modules.sectionsFunctor (⊤ : X.Opens)
  let GY := Scheme.Modules.sectionsFunctor (⊤ : Y.Opens)
  let GZ := Scheme.Modules.sectionsFunctor (⊤ : Z.Opens)
  let P := ModuleCat.extendScalars p.appTop.hom
  let F := ModuleCat.extendScalars f.appTop.hom
  let Q := ModuleCat.extendScalars q.appTop.hom
  let C : Q ≅ F ⋙ P := ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom q.appTop.hom
    (by rw [← h, Scheme.Hom.comp_appTop]; rfl)
  -- View the comparison isomorphisms as arrows between values of the section functors.
  let s (L : X.Modules) [L.IsQuasicoherent] : F.obj (GX.obj L) ≅ GY.obj ((pullback f).obj L) :=
    pullbackSectionsIso f L
  let t (L : Y.Modules) [L.IsQuasicoherent] : P.obj (GY.obj L) ≅ GZ.obj ((pullback p).obj L) :=
    pullbackSectionsIso p L
  let u (L : X.Modules) [L.IsQuasicoherent] : Q.obj (GX.obj L) ≅ GZ.obj ((pullback q).obj L) :=
    pullbackSectionsIso q L
  let E := pullbackTriangleIso p f h
  have hC (L : X.Modules) [L.IsQuasicoherent] :
      C.hom.app (GX.obj L) ≫ P.map (s L).hom ≫ (t ((pullback f).obj L)).hom ≫
        GZ.map (E.hom.app L) = (u L).hom := pullbackSectionsIso_comp p f h L
  obtain ⟨γ, hγ⟩ := (bijective_sectionsFunctor_map_top ((pullback f).obj M) ((pullback f).obj N)).2
    ((s M).inv ≫ β ≫ (s N).hom)
  have ht : P.map (GY.map γ) ≫ (t ((pullback f).obj N)).hom =
      (t ((pullback f).obj M)).hom ≫ GZ.map ((pullback p).map γ) :=
    pullbackSectionsIso_naturality p γ
  have hβ' : (u M).hom ≫ GZ.map α ≫ (u N).inv ≫ C.hom.app (GX.obj N) =
      C.hom.app (GX.obj M) ≫ P.map β := hβ
  refine ⟨γ, (bijective_sectionsFunctor_map_top _ _).injective ?_⟩
  -- Use the section functor and triangle isomorphism named in the comparison equations.
  change GZ.map (_ ≫ E.hom.app N) = GZ.map (E.hom.app M ≫ α)
  simp only [Functor.map_comp]
  rw [← cancel_epi (C.hom.app (GX.obj M) ≫ P.map (s M).hom ≫ (t ((pullback f).obj M)).hom)]
  have hb := congrArg (fun k ↦ k ≫ P.map (s N).hom ≫ (t ((pullback f).obj N)).hom ≫
    GZ.map (E.hom.app N)) hβ'
  simp only [Category.assoc] at hb ⊢
  rw [hC N, Iso.inv_hom_id, Category.comp_id] at hb
  rw [reassoc_of% hC M]
  rw [← reassoc_of% ht, hγ]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_assoc,
    CategoryTheory.Functor.map_comp_assoc]
  exact hb.symm

section AffineLimit

variable {I : Type u} [Category.{u} I] [IsFiltered I]
  (D : Iᵒᵖ ⥤ Scheme.{u}) [∀ i, IsAffine (D.obj i)] (c : Cone D) (hc : IsLimit c)
  (i : I) {M N : (D.obj (op i)).Modules} [N.IsQuasicoherent]

include hc

/-- A morphism from the pullback of a finitely presented module to the pullback of a
quasicoherent module on the limit of affine schemes comes from a later stage. The cone
equation identifies the two consecutive pullbacks with the pullback along one projection.
This is the affine case of the Stacks Project,
[Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_hom_of_affine_limit [M.IsFinitePresentation]
    (α : (pullback (c.π.app (op i))).obj M ⟶ (pullback (c.π.app (op i))).obj N) :
    ∃ (j : I) (a : i ⟶ j) (β : (pullback (D.map a.op)).obj M ⟶ (pullback (D.map a.op)).obj N),
      let e := pullbackComp (c.π.app (op j)) (D.map a.op) ≪≫ pullbackCongr (c.w a.op)
      (pullback (c.π.app (op j))).map β ≫ e.hom.app N = e.hom.app M ≫ α := by
  let hcΓ := isColimitΓMapCoconeOfIsLimit D c hc
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let Mi : ModuleCat.{u} ((D.rightOp ⋙ Scheme.Γ).obj i) :=
    (Scheme.Modules.sectionsFunctor (⊤ : (D.obj (op i)).Opens)).obj M
  let Ni : ModuleCat.{u} ((D.rightOp ⋙ Scheme.Γ).obj i) :=
    (Scheme.Modules.sectionsFunctor (⊤ : (D.obj (op i)).Opens)).obj N
  have : Module.FinitePresentation ((D.rightOp ⋙ Scheme.Γ).obj i) Mi :=
    M.finitePresentation_globalSections_of_isAffine
  let q : c.pt ⟶ D.obj (op i) := c.π.app (op i)
  let m := (pullbackSectionsIso q M).hom ≫
    (Scheme.Modules.sectionsFunctor (⊤ : c.pt.Opens)).map α ≫ (pullbackSectionsIso q N).inv
  obtain ⟨j, a, β, hβ⟩ := IsColimit.exists_extendScalars_map_factorization hcΓ Mi Ni m
  let p : c.pt ⟶ D.obj (op j) := c.π.app (op j)
  obtain ⟨γ, hγ⟩ := exists_pullback_factorization_of_sections p (D.map a.op) (c.w a.op) M N α β hβ
  exact ⟨j, a, γ, hγ⟩

/-- Two maps from a finite type quasicoherent module to a quasicoherent module at a stage
of an affine inverse system agree at some later stage if they agree on the limit.
This is the affine case of the Stacks Project,
[Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_hom_eq_of_affine_limit [M.IsQuasicoherent] [M.IsFiniteType] {α β : M ⟶ N}
    (h : (pullback (c.π.app (op i))).map α = (pullback (c.π.app (op i))).map β) :
    ∃ (j : I) (a : i ⟶ j), (pullback (D.map a.op)).map α = (pullback (D.map a.op)).map β := by
  let hcΓ := isColimitΓMapCoconeOfIsLimit D c hc
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let Mi : ModuleCat.{u} ((D.rightOp ⋙ Scheme.Γ).obj i) :=
    (Scheme.Modules.sectionsFunctor (⊤ : (D.obj (op i)).Opens)).obj M
  let Ni : ModuleCat.{u} ((D.rightOp ⋙ Scheme.Γ).obj i) :=
    (Scheme.Modules.sectionsFunctor (⊤ : (D.obj (op i)).Opens)).obj N
  have : Module.Finite ((D.rightOp ⋙ Scheme.Γ).obj i) Mi :=
    M.finite_sections_of_isAffineOpen ⊤ (isAffineOpen_top _)
  let q : c.pt ⟶ D.obj (op i) := c.π.app (op i)
  have hq : (ModuleCat.extendScalars q.appTop.hom).map
      ((Scheme.Modules.sectionsFunctor (⊤ : (D.obj (op i)).Opens)).map α) =
      (ModuleCat.extendScalars q.appTop.hom).map
        ((Scheme.Modules.sectionsFunctor (⊤ : (D.obj (op i)).Opens)).map β) := by
    apply (cancel_mono (pullbackSectionsIso q N).hom).mp
    exact (pullbackSectionsIso_naturality q α).trans
      ((congrArg (fun k ↦ (pullbackSectionsIso q M).hom ≫
          (Scheme.Modules.sectionsFunctor ⊤).map k) h).trans
        (pullbackSectionsIso_naturality q β).symm)
  obtain ⟨j, a, ha⟩ := IsColimit.exists_extendScalars_map_eq (M := Mi) (N := Ni) hcΓ hq
  let f := D.map a.op
  refine ⟨j, a, (bijective_sectionsFunctor_map_top _ _).1 ?_⟩
  apply (cancel_epi (pullbackSectionsIso f M).hom).mp
  exact (pullbackSectionsIso_naturality f α).symm.trans
    ((congrArg (· ≫ (pullbackSectionsIso f N).hom) ha).trans
      (pullbackSectionsIso_naturality f β))

end AffineLimit

end

end CategoryTheory.Functor
