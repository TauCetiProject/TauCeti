/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback

/-!
# Pullback on cohomology along the identity

Let `X` be a scheme and `M` a sheaf of modules on `X`. This file proves that the pullback map
`(𝟙 X).cohomologyPullback M n : Hⁿ(X, M) →+ Hⁿ(X, (𝟙 X)^* M)` on cohomology is the map induced
by the canonical isomorphism `M ≅ (𝟙 X)^* M` of `Scheme.Modules.pullbackId`. Together with the
composition law `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_comp_apply`, it makes pullback
on cohomology functorial, so that for instance an automorphism of `X` acts invertibly on cohomology.

On underlying abelian sheaves this is the compatibility of the comparison `g⁻¹ M ⟶ g^* M` of
`AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison` with the identifications of the inverse
images along `𝟙 X` of abelian sheaves and of sheaves of modules with the identity functors. Both
identifications are conjugate to the identifications of the pushforwards along `𝟙 X` with the
identity, which have identity components.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison_id`: the comparison `g⁻¹ M ⟶ g^* M` for
  `g = 𝟙 X`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_id_apply`: pullback on cohomology along `𝟙 X`.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable (X : Scheme.{u})

/-- The comparison `g⁻¹ M ⟶ g^* M` for `g = 𝟙 X` is the identification of the abelian inverse
image along `𝟙 X` with the identity, followed by the identification `M ≅ (𝟙 X)^* M` of module
pullback along `𝟙 X` with the identity. -/
lemma toSheafPullbackComparison_id (M : X.Modules) :
    (toSheafPullbackComparison (𝟙 X)).app M =
      (Functor.sheafPullbackId' (u₀ := Opens.map (𝟙 X : X ⟶ X).base) (Opens.mapId _)
        AddCommGrpCat.{u} (Opens.grothendieckTopology X)).hom.app ((toSheaf X).obj M) ≫
        (toSheaf X).map ((Scheme.Modules.pullbackId X).inv.app M) := by
  -- Compare the adjoints under the abelian adjunction `(𝟙 X)⁻¹ ⊣ (𝟙 X)_*`, that is, the
  -- composites with its unit, which `toSheafPullbackComparison_unit` computes on the left.
  apply ((Opens.map (𝟙 X : X ⟶ X).base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).homEquiv _ _ |>.injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← toSheafPullbackComparison_unit,
    Functor.map_comp]
  -- The unit followed by either identification with the identity is the corresponding
  -- identification of the pushforward along `𝟙 X` with the identity.
  have hab := unit_conjugateEquiv .id
    ((Opens.map (𝟙 X : X ⟶ X).base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology X))
    (Functor.sheafPullbackId' (u₀ := Opens.map (𝟙 X : X ⟶ X).base)
        (Opens.mapId _) AddCommGrpCat.{u} (Opens.grothendieckTopology X)).hom ((toSheaf X).obj M)
  rw [Functor.conjugateEquiv_sheafPullbackId'_hom (u₀ := Opens.map (𝟙 X : X ⟶ X).base)
    (Opens.mapId _) AddCommGrpCat.{u} (Opens.grothendieckTopology X)] at hab
  simp only [Adjunction.id_unit, NatTrans.id_app, Category.id_comp] at hab
  have hmod := unit_conjugateEquiv .id (pullbackPushforwardAdjunction (𝟙 X))
    (pullbackId X).hom M
  simp only [conjugateEquiv_pullbackId_hom, Adjunction.id_unit, NatTrans.id_app,
    Category.id_comp] at hmod
  have hunit : (pullbackPushforwardAdjunction (𝟙 X)).unit.app M =
      (pushforwardId X).inv.app M ≫ (pushforward (𝟙 X)).map ((pullbackId X).inv.app M) := by
    refine Eq.trans ?_
      (congrArg (· ≫ (pushforward (𝟙 X)).map ((pullbackId X).inv.app M)) hmod).symm
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  rw [← reassoc_of% hab, hunit, Functor.map_comp]
  -- Both identifications of pushforwards along `𝟙 X` restrict sections along `U = U`.
  congr 1
  ext U x
  have h := Functor.sheafPushforwardContinuousId'_inv_app_hom_app
    (F'' := Opens.map (𝟙 X : X ⟶ X).base) (Opens.mapId _) AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) ((toSheaf X).obj M) U
  simp only [Opens.mapId_hom_app] at h
  rw [h]
  simp only [Functor.id_obj, toSheaf_map_hom, mapPresheaf_app, pushforwardId_inv_app_app,
    Opposite.op_unop, id_base, eqToHom_op]
  -- The remaining restriction is along `eqToHom` of `(Opens.map (𝟙 X).base).obj U = U`. Since
  -- `(𝟙 X).base` is the identity map, `(Opens.map (𝟙 X).base).obj U` is definitionally `U`
  -- (this is `Opens.map_id_obj`), so this `eqToHom` is definitionally `𝟙 U` and the restriction
  -- is the identity by `map_id`.
  exact (congrArg (fun f ↦ AddCommGrpCat.Hom.hom f x) (((toSheaf X).obj M).obj.map_id _)).symm

/-- **Pullback on cohomology along the identity.** Pulling back a class along `𝟙 X` is applying
the canonical isomorphism `M ≅ (𝟙 X)^* M` to it. -/
@[simp]
theorem cohomologyPullback_id_apply (M : X.Modules) (n : ℕ) (x : Cohomology M n) :
    (𝟙 X : X ⟶ X).cohomologyPullback M n x =
      cohomologyMap ((Scheme.Modules.pullbackId X).inv.app M) n x := by
  let τ := Functor.sheafPullbackId' (u₀ := Opens.map (𝟙 X : X ⟶ X).base)
    (Opens.mapId _) AddCommGrpCat.{u} (Opens.grothendieckTopology X)
  let c := ((Opens.map (𝟙 X : X ⟶ X).base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)
    (AddCommGrpCat.of (ULift ℤ))).inv
  -- On the constant sheaf `ℤ`, the identification `τ` inverts the comparison `c` used by the
  -- pullback of sheaf cohomology.
  have hc : c ≫ τ.hom.app _ = 𝟙 _ := by
    refine (congrArg (c ≫ ·) (Functor.sheafPullbackId'_hom_app_constantSheaf
      (u₀ := Opens.map (𝟙 X : X ⟶ X).base) (Opens.mapId _) AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (AddCommGrpCat.of (ULift ℤ)))).trans ?_
    rw [← Functor.sheafPullbackConstantSheafIso_hom]
    exact Iso.inv_hom_id _
  -- Hence the abelian inverse image along `𝟙 X` acts on cohomology through `τ⁻¹`.
  have key := CategoryTheory.Sheaf.H.map_app_pullback _ c τ.hom (G := (toSheaf X).obj M) (n := n) x
  rw [hc] at key
  replace key := key.trans (CategoryTheory.Sheaf.H.pullback_id_apply _ _ x)
  have hx : CategoryTheory.Sheaf.H.pullback _ c ((toSheaf X).obj M) n x =
      CategoryTheory.Sheaf.H.map (τ.inv.app ((toSheaf X).obj M)) n x := by
    refine Eq.trans ?_ (congrArg _ key)
    rw [← CategoryTheory.Sheaf.H.map_comp_apply, Iso.hom_inv_id_app,
      CategoryTheory.Sheaf.H.map_id_apply]
  rw [cohomologyPullback_apply, hx]
  refine (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans ?_
  rw [toSheafPullbackComparison_id, Iso.inv_hom_id_app_assoc, cohomologyMap_eq]
  -- The two sides differ only in how the type of `x` is written.
  rfl

end AlgebraicGeometry.Scheme.Hom
