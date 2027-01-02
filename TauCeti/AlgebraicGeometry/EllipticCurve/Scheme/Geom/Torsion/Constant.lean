/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Discrete

/-!
# Morphisms from constant group schemes to elliptic torsion

A homomorphism `A →* E(S)` killed by `[n]` determines a group-scheme morphism `A_S ⟶ E[n]`.
The construction works for arbitrary groups and levels, including cyclic groups and level zero.
It is characterized by its values on the constant sections and commutes with base change.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {n : ℤ}
variable {A : Type*} [Group A] [Small.{u} A]

/-- The morphism from `A_S` to `E[n]` induced by a homomorphism of sections killed by `[n]`. -/
noncomputable def torsionHom
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker) :
    sigmaConstOver (S := S) A ⟶ (E.torsion n).X :=
  (GroupScheme.isSplitBy_sigmaConstOverSection S A).desc (E.torsionSections n _ φ hφ)

/-- The morphism `A_S ⟶ E[n]` induced by a homomorphism of sections is a group homomorphism. -/
instance isMonHom_torsionHom
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker) :
    IsMonHom (torsionHom φ hφ) :=
  (GroupScheme.isSplitBy_sigmaConstOverSection S A).isMonHom_desc _

/-- The value of the induced morphism on a constant section is its prescribed torsion section. -/
@[reassoc (attr := simp)]
theorem sigmaConstOverSection_torsionHom
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker) (a : A) :
    GroupScheme.sigmaConstOverSection S A a ≫ torsionHom φ hφ =
      E.torsionSections n _ φ hφ a :=
  (GroupScheme.isSplitBy_sigmaConstOverSection S A).comp_desc _ a

/-- The induced morphism `A_S ⟶ E[n]` is an isomorphism exactly when its lifted sections
split `E[n]`. -/
theorem isIso_torsionHom_iff
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker) :
    IsIso (torsionHom φ hφ) ↔ GroupScheme.IsSplitBy (E.torsionSections n _ φ hφ) :=
  (GroupScheme.isSplitBy_sigmaConstOverSection S A).isIso_desc_iff _

section BaseChange

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker)

omit [Small.{u} A] in
include hφ in
/-- A homomorphism killed by `[n]` remains killed by `[n]` after base change. -/
theorem range_le_ker_mulBy_pointsPullback :
    ((pointsPullback hg h0).comp φ).range ≤
      (IsMonHom.monoidHom (E'.mulBy n) _).ker := by
  rintro _ ⟨a, rfl⟩
  rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply, comp_mulBy, MonoidHom.comp_apply,
    ← map_zpow]
  have ha : φ a ^ n = 1 := (E.comp_mulBy (φ a) n).symm.trans (hφ ⟨a, rfl⟩)
  rw [ha, map_one]

omit [Small.{u} A] in
/-- Lifted torsion sections commute with arbitrary base change. -/
@[reassoc (attr := simp)]
theorem torsionSections_pointsPullback_left_comp (a : A) :
    (E'.torsionSections n _ ((pointsPullback hg h0).comp φ)
      (range_le_ker_mulBy_pointsPullback hg h0 φ hφ) a).left ≫ torsionMap n hg h0 =
      f ≫ (E.torsionSections n _ φ hφ a).left := by
  rw [← cancel_mono (E.torsionι n).left]
  rw [Category.assoc, torsionMap_torsionι, ← Category.assoc,
    ← Over.comp_left, torsionSections_torsionι]
  rw [Category.assoc, ← Over.comp_left, torsionSections_torsionι]
  exact pointsPullback_left_comp hg h0 _

/-- The induced morphism from the constant group scheme commutes with arbitrary base change. -/
@[reassoc]
theorem torsionHom_pointsPullback_left_comp :
    (torsionHom ((pointsPullback hg h0).comp φ)
      (range_le_ker_mulBy_pointsPullback hg h0 φ hφ)).left ≫ torsionMap n hg h0 =
      Limits.Sigma.map (fun _ : A ↦ f) ≫ (torsionHom φ hφ).left := by
  apply Sigma.hom_ext (f := fun _ : A ↦ S')
  intro a
  have hleft := congrArg Over.Hom.left (sigmaConstOverSection_torsionHom
    ((pointsPullback hg h0).comp φ) (range_le_ker_mulBy_pointsPullback hg h0 φ hφ) a)
  have hright := congrArg Over.Hom.left (sigmaConstOverSection_torsionHom φ hφ a)
  simp only [Over.comp_left, GroupScheme.sigmaConstOverSection_left] at hleft hright
  -- The sources are coproducts by `sigmaConstOver_left`; rewriting their composites
  -- needs `erw` to unfold this scheme-over-base wrapper in the morphism types.
  erw [Sigma.ι_map_assoc, ← Category.assoc, hleft, hright]
  exact torsionSections_pointsPullback_left_comp hg h0 φ hφ a

end BaseChange

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
