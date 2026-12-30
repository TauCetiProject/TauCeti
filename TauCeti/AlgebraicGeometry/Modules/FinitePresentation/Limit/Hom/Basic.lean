/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Descent
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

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
  -- The Γ-cocone legs and transition maps are `appTop` of the projections and
  -- scheme transition maps. Unfolding the local `m` and the associative
  -- composition of ModuleCat morphisms identifies `hβ` with the sections equation.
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
        ((Scheme.Modules.sectionsFunctor (⊤ : (D.obj (op i)).Opens)).map β) :=
    (q.pullback_map_eq_iff_extendScalars_map_eq α β).mp h
  -- The Γ-cocone leg at `i` is definitionally `q.appTop`; the same identification
  -- for its transition maps turns the scalar-extension equality `ha` into the
  -- premise of the native pullback comparison at the later stage.
  obtain ⟨j, a, ha⟩ := IsColimit.exists_extendScalars_map_eq (M := Mi) (N := Ni) hcΓ hq
  exact ⟨j, a, ((D.map a.op).pullback_map_eq_iff_extendScalars_map_eq α β).mpr ha⟩

end AffineLimit

end

end CategoryTheory.Functor
