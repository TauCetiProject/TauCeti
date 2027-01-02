/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Opposite translates of a line bundle with trivial cube

On a group scheme over a base with trivial Picard group, the translate of a line-bundle class by a
point differs from the class by a value of its pairing (`LineBundleClass.pullback_mulRight`). The
product of the translates by a point and its inverse of a class with trivial cube is its square
(`LineBundleClass.pullback_mulRight_mul_pullback_mulRight_inv`).

## References

* D. Mumford, *Abelian Varieties*, §6, the theorem of the square and its corollaries.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- The pullback of a line-bundle class `c` along right translation by a point `q` differs from `c`
by the pairing of the identity with the constant point `q`, provided the Picard group of the base
is trivial. -/
lemma pullback_mulRight {S : Scheme.{u}} [Subsingleton (LineBundleClass S)] {G : Over S}
    [GrpObj G] (c : LineBundleClass G.left) (q : 𝟙_ (Over S) ⟶ G) :
    pullback (mulRight q).hom.left c = c * pairing c (𝟙 G) (toUnit G ≫ q) := by
  have htriv (d : LineBundleClass S) : d = 1 := Subsingleton.elim d 1
  have hu : pullback (1 : G ⟶ G).left c = 1 :=
    pullback_one_point (pullback_one_left_eq_one c)
  have ha : pullback (toUnit G ≫ q).left c = 1 := by
    rw [Over.comp_left, ← pullback_comp, htriv (pullback q.left c), pullback_one]
  have hcomp : (𝟙 G) * (toUnit G ≫ q) = (mulRight q).hom := by
    rw [← comp_mulRight_hom (𝟙 G) q, Category.id_comp]
  simpa only [hcomp, hu, ha, Over.id_left, pullback_id, div_one, _root_.mul_one] using
    div_pullback_one_mul c (𝟙 G) (toUnit G ≫ q)

/-- Pullbacks along right translation by a point and its inverse multiply to the square of a
line-bundle class with trivial cube, provided the Picard group of the base is trivial. -/
lemma pullback_mulRight_mul_pullback_mulRight_inv {S : Scheme.{u}}
    [Subsingleton (LineBundleClass S)] {G : Over S} [GrpObj G]
    {c : LineBundleClass G.left} (hc : cubeClass c = 1) (a : 𝟙_ (Over S) ⟶ G) :
    pullback (mulRight a).hom.left c * pullback (mulRight a⁻¹).hom.left c = c ^ 2 := by
  rw [pullback_mulRight, pullback_mulRight, GrpObj.comp_inv,
    pairing_inv_right_of_cubeClass_eq_one hc,
    _root_.mul_mul_mul_comm, mul_inv_cancel, _root_.mul_one, pow_two]

end TauCeti.AlgebraicGeometry.LineBundleClass
