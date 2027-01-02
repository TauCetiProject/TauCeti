/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Constant
-- Unfold the elliptic torsion wrappers locally to specialize the group-scheme API.
import all TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion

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
  GroupScheme.torsionHom (G := E.toCommGrp) φ
    (fun a ↦ (E.comp_mulBy (φ a) n).symm.trans (hφ ⟨a, rfl⟩))

/-- The morphism `A_S ⟶ E[n]` induced by a homomorphism of sections is a group homomorphism. -/
instance isMonHom_torsionHom
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker) :
    IsMonHom (torsionHom φ hφ) :=
  GroupScheme.isMonHom_torsionHom (G := E.toCommGrp) _ _

/-- The value of the induced morphism on a constant section is its prescribed torsion section. -/
@[reassoc (attr := simp)]
theorem sigmaConstOverSection_torsionHom
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker) (a : A) :
    GroupScheme.sigmaConstOverSection S A a ≫ torsionHom φ hφ =
      E.torsionSections n _ φ hφ a :=
  GroupScheme.sigmaConstOverSection_torsionHom (G := E.toCommGrp) _ _ a

/-- The induced morphism `A_S ⟶ E[n]` is an isomorphism exactly when its lifted sections
split `E[n]`. -/
theorem isIso_torsionHom_iff
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker) :
    IsIso (torsionHom φ hφ) ↔ GroupScheme.IsSplitBy (E.torsionSections n _ φ hφ) :=
  GroupScheme.isIso_torsionHom_iff (G := E.toCommGrp) _ _

section BaseChange

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker)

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
