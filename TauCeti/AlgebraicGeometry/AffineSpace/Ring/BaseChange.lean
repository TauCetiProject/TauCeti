/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Ring

/-!
# Points of a base change of an affine space

For a morphism `g : Y ⟶ X` of schemes, the affine space `𝔸ⁿ_Y` is the base change of `𝔸ⁿ_X`. This
file records the projection as a morphism of schemes over `X` and its effect on points, which are
families of functions.

## Main declarations

* `AlgebraicGeometry.AffineSpace.asOverMap n g`: the projection `𝔸ⁿ_Y ⟶ 𝔸ⁿ_X`.
* `AlgebraicGeometry.AffineSpace.homAsOverEquiv_map_comp_asOverMap`: on points, it does not change
  the functions.
* `AlgebraicGeometry.AffineSpace.map_zero_comp_asOverMap`, `map_one_comp_asOverMap`,
  `map_add_comp_asOverMap`, `map_mul_comp_asOverMap`: on points, it is a ring homomorphism.
-/

public section

open CategoryTheory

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

open scoped CommRingObj in
/-- The projection `𝔸ⁿ_Y ⟶ 𝔸ⁿ_X` maps the unit section to the unit section. -/
@[simp]
lemma map_one_comp_asOverMap (T : Over Y) :
    (Over.map g).map (1 : T ⟶ 𝔸(n; Y).asOver Y) ≫ asOverMap n g = 1 := by
  apply (homAsOverEquiv _).injective
  ext1 i
  rw [homAsOverEquiv_map_comp_asOverMap, homAsOverEquiv_one, homAsOverEquiv_one]

open scoped CommRingObj in
/-- The projection `𝔸ⁿ_Y ⟶ 𝔸ⁿ_X` is multiplicative on points. -/
@[simp]
lemma map_mul_comp_asOverMap {T : Over Y} (a b : T ⟶ 𝔸(n; Y).asOver Y) :
    (Over.map g).map (a * b) ≫ asOverMap n g =
      ((Over.map g).map a ≫ asOverMap n g) * ((Over.map g).map b ≫ asOverMap n g) := by
  apply (homAsOverEquiv _).injective
  ext1 i
  rw [homAsOverEquiv_map_comp_asOverMap, homAsOverEquiv_mul, homAsOverEquiv_mul, Pi.mul_apply,
    Pi.mul_apply, homAsOverEquiv_map_comp_asOverMap, homAsOverEquiv_map_comp_asOverMap]

open scoped CommRingObj in
/-- The projection `𝔸ⁿ_Y ⟶ 𝔸ⁿ_X` is additive on points. -/
@[simp]
lemma map_add_comp_asOverMap {T : Over Y} (a b : T ⟶ 𝔸(n; Y).asOver Y) :
    (Over.map g).map (a + b) ≫ asOverMap n g =
      ((Over.map g).map a ≫ asOverMap n g) + ((Over.map g).map b ≫ asOverMap n g) := by
  apply (homAsOverEquiv _).injective
  ext1 i
  rw [homAsOverEquiv_map_comp_asOverMap, homAsOverEquiv_add, homAsOverEquiv_add, Pi.add_apply,
    Pi.add_apply, homAsOverEquiv_map_comp_asOverMap, homAsOverEquiv_map_comp_asOverMap]

end

end AlgebraicGeometry.AffineSpace
