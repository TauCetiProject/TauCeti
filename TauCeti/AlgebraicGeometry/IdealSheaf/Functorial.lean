/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Morphisms over a base into the source of a closed immersion

For a closed immersion `f : Y ⟶ X` of schemes over `S`, the universal property of closed immersions
(`AlgebraicGeometry.IsClosedImmersion.lift`) identifies the morphisms `T ⟶ Y` over `S` with the
morphisms `T ⟶ X` over `S` whose kernel contains that of `f`.

## Main declarations

* `AlgebraicGeometry.Scheme.overHomEquivOfIsClosedImmersion`: the bijection, by composition with
  `f` (`overHomEquivOfIsClosedImmersion_apply_coe`); its inverse is a lift through `f`
  (`overHomEquivOfIsClosedImmersion_symm_comp`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Morphisms over `S` into the source of a closed immersion `f : Y ⟶ X` are the morphisms into
`X` whose kernel contains that of `f`. -/
@[expose] noncomputable def overHomEquivOfIsClosedImmersion
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left] :
    (T ⟶ Y) ≃ { x : T ⟶ X // f.left.ker ≤ x.left.ker } where
  toFun y := ⟨y ≫ f, Hom.le_ker_comp y.left f.left⟩
  invFun x := Over.homMk (IsClosedImmersion.lift f.left x.val.left x.property) (by
    rw [← Over.w f, IsClosedImmersion.lift_fac_assoc, Over.w x.val])
  left_inv y := by
    ext1
    rw [← cancel_mono f.left]
    exact IsClosedImmersion.lift_fac _ _ _
  right_inv x := Subtype.ext (Over.OverMorphism.ext (IsClosedImmersion.lift_fac _ _ _))

@[simp]
theorem overHomEquivOfIsClosedImmersion_apply_coe
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left] (y : T ⟶ Y) :
    (overHomEquivOfIsClosedImmersion f y).val = y ≫ f :=
  (rfl)

@[reassoc (attr := simp)]
theorem overHomEquivOfIsClosedImmersion_symm_comp
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left]
    (x : { x : T ⟶ X // f.left.ker ≤ x.left.ker }) :
    (overHomEquivOfIsClosedImmersion f).symm x ≫ f = x.val :=
  congrArg Subtype.val ((overHomEquivOfIsClosedImmersion f).apply_symm_apply x)

end AlgebraicGeometry.Scheme
