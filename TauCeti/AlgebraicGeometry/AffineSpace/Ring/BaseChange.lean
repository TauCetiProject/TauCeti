/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Points of a base change of an affine space

For a morphism `g : Y ⟶ X` of schemes, the affine space `𝔸ⁿ_Y` is the base change of `𝔸ⁿ_X`. This
file records the projection as a morphism of schemes over `X` and its effect on points, which are
families of functions.

## Main declarations

* `AlgebraicGeometry.AffineSpace.asOverMap n g`: the projection `𝔸ⁿ_Y ⟶ 𝔸ⁿ_X`.
* `AlgebraicGeometry.AffineSpace.homAsOverEquiv_map_comp_asOverMap`: on points, it does not change
  the functions.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.AffineSpace

universe u

noncomputable section

variable (n : Type u) {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- The projection `𝔸ⁿ_Y ⟶ 𝔸ⁿ_X` of the base change along `g : Y ⟶ X`, as a morphism of schemes over
`X`. -/
def asOverMap : (Over.map g).obj (𝔸(n; Y).asOver Y) ⟶ 𝔸(n; X).asOver X :=
  Over.homMk (map n g) (map_over g)

/-- The underlying morphism of schemes of `asOverMap` is `AffineSpace.map`. -/
@[simp]
lemma asOverMap_left : (asOverMap n g).left = map n g :=
  (rfl)

/-- The points of `𝔸ⁿ_Y` over `T ⟶ Y` are the points of `𝔸ⁿ_X` over `T ⟶ Y ⟶ X`. -/
lemma bijective_map_comp_asOverMap (T : Over Y) :
    Function.Bijective fun t : T ⟶ 𝔸(n; Y).asOver Y ↦ (Over.map g).map t ≫ asOverMap n g :=
  Over.bijective_map_comp_of_isPullback _ (isPullback_map g) T

/-- A point of `𝔸ⁿ_Y` and its image in `𝔸ⁿ_X` are given by the same functions. It is not a `simp`
lemma because `simp` unfolds `homAsOverEquiv`. -/
lemma homAsOverEquiv_map_comp_asOverMap {T : Over Y} (t : T ⟶ 𝔸(n; Y).asOver Y) (i : n) :
    homAsOverEquiv ((Over.map g).obj T) ((Over.map g).map t ≫ asOverMap n g) i =
      homAsOverEquiv T t i := by
  rw [homAsOverEquiv_apply, homAsOverEquiv_apply]
  -- the underlying scheme of `𝔸(n; Y).asOver Y` is `𝔸(n; Y)` by definition
  let t' : T.left ⟶ 𝔸(n; Y) := t.left
  change (t' ≫ map n g).appTop (coord X i) = t'.appTop (coord Y i)
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord]

open scoped CommRingObj in
/-- The projection `𝔸ⁿ_Y ⟶ 𝔸ⁿ_X` maps the zero section to the zero section. -/
@[simp]
lemma map_zero_comp_asOverMap (T : Over Y) :
    (Over.map g).map (0 : T ⟶ 𝔸(n; Y).asOver Y) ≫ asOverMap n g = 0 := by
  apply (homAsOverEquiv _).injective
  ext1 i
  rw [homAsOverEquiv_map_comp_asOverMap, ← homAsOverRingEquiv_apply, ← homAsOverRingEquiv_apply,
    map_zero, map_zero]

end

end AlgebraicGeometry.AffineSpace
