/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Open immersions: ranges, stalks, and sections

In a cartesian square of schemes, the preimage of an open immersion's range is the
range of the base-changed immersion.

An open immersion `j : U ⟶ X` identifies the stalk of `U` at `u` with the stalk of `X` at `j u`,
so the former is factorial whenever the latter is
(`AlgebraicGeometry.Scheme.Hom.uniqueFactorizationMonoid_stalk_of_isOpenImmersion`).

For an open immersion `j : U ⟶ X`, a function on an open `W` of `X` pulls back to zero along `j`
exactly when it restricts to zero on the image `j ''ᵁ (j ⁻¹ᵁ W)`
(`AlgebraicGeometry.Scheme.Hom.app_eq_zero_iff`).

An open immersion out of an empty scheme has empty range
(`AlgebraicGeometry.Scheme.Hom.opensRange_eq_bot_of_isEmpty`).

Composing an open immersion with a further morphism gives an isomorphism exactly when the
inclusion of its image gives an isomorphism with the same morphism
(`AlgebraicGeometry.Scheme.Hom.isIso_opensRange_ι_comp_iff`).

The range of a composite `g ≫ x` lies in the range of `x`
(`AlgebraicGeometry.Scheme.Hom.range_comp_subset_range`).

For an open immersion `f : Y ⟶ X` of schemes over `S`, the morphisms `T ⟶ Y` over `S` are the
morphisms `T ⟶ X` over `S` landing in the range of `f`
(`TauCeti.AlgebraicGeometry.overHomEquivOfIsOpenImmersion`).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/-- In a cartesian square, the preimage of an open immersion's range is the range of its
base change. -/
lemma preimage_opensRange_of_isPullback {P X Y S : Scheme.{u}}
    {c : P ⟶ X} {g' : P ⟶ Y} {g : X ⟶ S} {b : Y ⟶ S}
    [IsOpenImmersion g] [IsOpenImmersion g'] (h : IsPullback c g' g b) :
    b ⁻¹ᵁ g.opensRange = g'.opensRange := by
  simpa using (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h ⊤).symm

/-- For an open immersion `j : U ⟶ X`, the stalk of `U` at `u` is a unique factorization monoid
whenever the stalk of `X` at `j u` is. -/
theorem Hom.uniqueFactorizationMonoid_stalk_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (u : U) [UniqueFactorizationMonoid (X.presheaf.stalk (j u))] :
    UniqueFactorizationMonoid (U.presheaf.stalk u) :=
  (asIso (j.stalkMap u)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    inferInstance

/-- For an open immersion `j : U ⟶ X`, a function on an open `W` of `X` pulls back to zero on
`j ⁻¹ᵁ W` exactly when it restricts to zero on the image `j ''ᵁ (j ⁻¹ᵁ W)`. -/
theorem Hom.app_eq_zero_iff {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (W : X.Opens)
    (s : Γ(X, W)) :
    j.app W s = 0 ↔ X.presheaf.map (homOfLE (j.image_preimage_le W)).op s = 0 := by
  rw [← (ConcreteCategory.bijective_of_isIso (j.appIso (j ⁻¹ᵁ W)).inv).injective.eq_iff,
    map_zero, ← ConcreteCategory.comp_apply, Scheme.Hom.app_appIso_inv]
  -- both sides restrict along the inclusion `j ''ᵁ (j ⁻¹ᵁ W) ≤ W`, with different proofs
  rfl

/-- An open immersion out of an empty scheme has empty range. -/
@[simp]
lemma Hom.opensRange_eq_bot_of_isEmpty {U X : Scheme.{u}} [IsEmpty U] (j : U ⟶ X)
    [IsOpenImmersion j] : j.opensRange = ⊥ := by
  ext
  simp [Scheme.Hom.coe_opensRange]

/-- Composing with the inclusion of an open immersion's image gives an isomorphism exactly
when composing with the open immersion does. -/
theorem Hom.isIso_opensRange_ι_comp_iff {U X S : Scheme.{u}} (s : U ⟶ X)
    [IsOpenImmersion s] (f : X ⟶ S) : IsIso (s.opensRange.ι ≫ f) ↔ IsIso (s ≫ f) := by
  rw [← s.isoOpensRange_inv_comp, Category.assoc, isIso_comp_left_iff]

/-- The range of a composite of scheme morphisms lies in the range of the second morphism. -/
theorem Hom.range_comp_subset_range {T Y X : Scheme.{u}} (g : T ⟶ Y) (x : Y ⟶ X) :
    Set.range (g ≫ x) ⊆ Set.range x := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- Morphisms over `S` into the source of an open immersion `f : Y ⟶ X` are the morphisms into `X`
landing in its image. -/
noncomputable def overHomEquivOfIsOpenImmersion
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left] :
    (T ⟶ Y) ≃ { x : T ⟶ X // Set.range x.left ⊆ Set.range f.left } where
  toFun y := ⟨y ≫ f, Scheme.Hom.range_comp_subset_range y.left f.left⟩
  invFun x := Over.homMk (IsOpenImmersion.lift f.left x.val.left x.property) (by
    rw [← Over.w f, IsOpenImmersion.lift_fac_assoc]
    exact Over.w x.val)
  left_inv y := by
    ext1
    exact (IsOpenImmersion.lift_uniq f.left _ _ y.left rfl).symm
  right_inv x := Subtype.ext (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))

@[simp]
theorem overHomEquivOfIsOpenImmersion_apply_coe
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left] (y : T ⟶ Y) :
    (overHomEquivOfIsOpenImmersion f y).val = y ≫ f :=
  (rfl)

@[reassoc (attr := simp)]
theorem overHomEquivOfIsOpenImmersion_symm_comp
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left]
    (x : { x : T ⟶ X // Set.range x.left ⊆ Set.range f.left }) :
    (overHomEquivOfIsOpenImmersion f).symm x ≫ f = x.val :=
  congrArg Subtype.val ((overHomEquivOfIsOpenImmersion f).apply_symm_apply x)

end TauCeti.AlgebraicGeometry
