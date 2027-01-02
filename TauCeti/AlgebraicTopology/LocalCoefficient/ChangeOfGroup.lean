/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Change of group for local systems of representations

Suppose a pointed map induces a homomorphism `φ` under given maps from the fundamental
groups. A morphism to the restriction of a representation along `φ` then induces a morphism
to the pullback local system. The latter is characterized by its value at the base point.
The paths chosen in `ofRepresentation` on the two spaces need not correspond under the map,
so the other components need not be the same linear map.
-/

public section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u v w t

namespace MonoidHom

variable {k : Type u} [Ring k] {G H : Type*} [Monoid G] [Monoid H]
  {X : TopCat.{v}} {Y : TopCat.{w}} [PathConnectedSpace X] [PathConnectedSpace Y]
  {x : X} {y : Y} {f : C(X, Y)} (φ : G →* H)
  (Ψ : FundamentalGroup X x →* G) (Ψ' : FundamentalGroup Y y →* H)
  (hf : f x = y) (hφ : ∀ a, Ψ' (FundamentalGroup.mapOfEq f hf a) = φ (Ψ a))
  {A : Rep.{t} k G} {D : Rep.{t} k H} (ξ : A ⟶ Rep.res φ D)

/-- The morphism of local systems over a pointed map induced by a compatible morphism of
representations. Its component at the base point is the given linear map. -/
noncomputable def ofRepresentationMapOver :
    ofRepresentation x (A.ρ.comp Ψ) ⟶ (pullback f).obj (ofRepresentation y (D.ρ.comp Ψ')) :=
  ofRepresentationMap x (ρ := A.ρ.comp Ψ)
      (σ := (D.ρ.comp Ψ').comp (FundamentalGroup.mapOfEq f hf))
      ⟨ξ.hom.toLinearMap, fun g ↦ by
        simp only [comp_apply, hφ]
        exact ξ.hom.isIntertwining' (Ψ g)⟩ ≫
    (ofRepresentationPullbackIso y f hf (D.ρ.comp Ψ')).hom

/-- The morphism over a pointed map factors as the map of representations followed by
the canonical identification with the pullback. -/
theorem ofRepresentationMapOver_def :
    φ.ofRepresentationMapOver Ψ Ψ' hf hφ ξ =
      ofRepresentationMap x (ρ := A.ρ.comp Ψ)
          (σ := (D.ρ.comp Ψ').comp (FundamentalGroup.mapOfEq f hf))
          ⟨ξ.hom.toLinearMap, fun g ↦ by
            simp only [comp_apply, hφ]
            exact ξ.hom.isIntertwining' (Ψ g)⟩ ≫
        (ofRepresentationPullbackIso y f hf (D.ρ.comp Ψ')).hom :=
  (rfl)

/-- The coefficient map over a pointed map acts by `ξ` on the base fibre. -/
@[simp]
theorem ofRepresentationMapOver_app_mk :
    (φ.ofRepresentationMapOver Ψ Ψ' hf hφ ξ).app (FundamentalGroupoid.mk x) =
      ModuleCat.ofHom ξ.hom.toLinearMap := by
  rw [ofRepresentationMapOver_def, NatTrans.comp_app]
  ext a
  -- The fibres on both sides of the pullback identification are the module of D.
  exact (ofRepresentationPullbackIso_hom_app_mk_apply y f hf _ _).trans
    (ofRepresentationMap_app_apply _ _ _ a)

/-- The morphism over a pointed map is determined by its component at the base point. -/
theorem eq_ofRepresentationMapOver
    (η : ofRepresentation x (A.ρ.comp Ψ) ⟶ (pullback f).obj (ofRepresentation y (D.ρ.comp Ψ')))
    (hη : η.app (FundamentalGroupoid.mk x) = ModuleCat.ofHom ξ.hom.toLinearMap) :
    η = φ.ofRepresentationMapOver Ψ Ψ' hf hφ ξ := by
  apply TauCeti.Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom (FundamentalGroupoid.mk x))
  rw [ofRepresentationMapOver_app_mk, hη]

/-- Over identity maps and with identity coefficients the comparison is the canonical
identification with the pullback along the identity. -/
@[simp]
theorem ofRepresentationMapOver_id (A : Rep.{t} k G) :
    (MonoidHom.id G).ofRepresentationMapOver (f := ContinuousMap.id X) Ψ Ψ rfl
        (fun a ↦ congrArg Ψ (FundamentalGroup.mapOfEq_id rfl a)) (𝟙 A) =
      (pullbackIdIso X).inv.app (ofRepresentation x (A.ρ.comp Ψ)) := by
  symm
  apply eq_ofRepresentationMapOver
  rw [pullbackIdIso_inv_app_app]
  -- Both sides are the identity linear map on the underlying module of A.
  rfl

/-- The coefficient map over a composite is the first coefficient map followed by the
pullback of the second, under the identification with the iterated pullback. -/
@[reassoc]
theorem ofRepresentationMapOver_comp {Z : TopCat} [PathConnectedSpace Z] {z : Z}
    {g : C(Y, Z)} {K : Type*} [Monoid K] (ψ : H →* K) (Ψ'' : FundamentalGroup Z z →* K)
    (hg : g y = z) (hψ : ∀ a, Ψ'' (FundamentalGroup.mapOfEq g hg a) = ψ (Ψ' a))
    {E : Rep.{t} k K} (ζ : D ⟶ Rep.res ψ E) :
    (ψ.comp φ).ofRepresentationMapOver (f := g.comp f) Ψ Ψ'' ((congrArg g hf).trans hg)
        (fun a ↦ by rw [← FundamentalGroup.mapOfEq_comp _ _ hf hg, hψ, hφ, comp_apply])
        (ξ ≫ (Rep.resFunctor φ).map ζ) ≫
      (pullbackCompIso f g).hom.app (ofRepresentation z (E.ρ.comp Ψ'')) =
    φ.ofRepresentationMapOver Ψ Ψ' hf hφ ξ ≫
      (pullback f).map (ψ.ofRepresentationMapOver Ψ' Ψ'' hg hψ ζ) := by
  apply TauCeti.Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom (FundamentalGroupoid.mk x))
  subst y
  simp only [NatTrans.comp_app, pullbackCompIso_hom_app_app, pullback_map_app]
  -- The image of the base point under the fundamental groupoid functor is the base
  -- point at f x. Restriction leaves the underlying linear map of ζ unchanged.
  erw [Category.comp_id, ofRepresentationMapOver_app_mk, ofRepresentationMapOver_app_mk,
    ofRepresentationMapOver_app_mk]
  rfl

end MonoidHom
