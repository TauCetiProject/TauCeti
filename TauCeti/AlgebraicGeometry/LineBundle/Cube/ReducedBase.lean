/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.Seesaw

/-!
# The theorem of the cube over a reduced base

Let `S` be a reduced locally Noetherian scheme and `G` a monoid object of `Over S` whose structure
morphism is proper, flat and geometrically integral, for instance an abelian scheme over `S`. For
every line-bundle class `c` on `G`, the cube class of `c` on `G ×ₛ G ×ₛ G` is trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq_one_of_isReduced`). Since the cube class
contains the correcting term for the restriction of `c` to the unit section, this is the relative
theorem of the cube for all line bundles, rigidified or not: on `G ×ₛ G ×ₛ G`,
`m₁₂₃^*c · m₁^*c · m₂^*c · m₃^*c = m₁₂^*c · m₁₃^*c · m₂₃^*c · (e ∘ π)^*c`
(`TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq`), where `m_I` multiplies the coordinates
indexed by `I` and `e ∘ π` is the constant map through the unit section.

Every consequence of a trivial cube class proved for an arbitrary monoid or group object of
`Over S` therefore holds for such `G` without assuming `cubeClass c = 1`. Among them are the
theorem of the square
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mul_mul_mul_pullback_of_cubeClass_eq_one`),
the multiplicativity of the pairing (`TauCeti.AlgebraicGeometry.LineBundleClass.pairingHom`) and,
for a group object such as an abelian scheme, the formula
`[n]^*c = c ^ (n(n+1)/2) · ([−1]^*c) ^ (n(n−1)/2)` for a class trivial along the unit section
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_zpow_id_left_of_cubeClass_eq_one`) and the
torsion bounds for the restriction of such a class to the scheme-theoretic `n`-torsion
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pullback_fst_zpow_two_mul_sq_eq_one`).

The proof combines the theorem of the cube over a field
(`TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq_one`) with the seesaw principle over a
reduced locally Noetherian base
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_of_geometrically_fiberwise_trivial`). The
triple product `G ×ₛ G ×ₛ G` is again proper, flat and geometrically integral over `S`. Cube classes
commute with base change, so over every geometric point `Spec K ⟶ S` the cube class restricts to
the cube class of the fibre `G_K`, a proper geometrically integral monoid scheme over the field
`K`, where it is trivial. By the seesaw principle the cube class is pulled back from its restriction
along the unit section of the triple product, and that restriction is trivial, since the
eight terms of the cube class all restrict to the restriction of `c` along the unit section of `G`.

Reducedness is what the seesaw principle needs: over a nonreduced base a class can be trivial on
every geometric fibre without being pulled back from the base. Over an arbitrary base the
statement still holds for abelian schemes, but its proof needs deformation theory over Artinian
bases, which this file does not use.

## References

* G. Faltings and C.-L. Chai, *Degeneration of abelian varieties*, Theorem I.1.3 (the theorem of
  the cube over an arbitrary base).
* D. Mumford, *Abelian Varieties*, §5, Corollary 6 (the seesaw theorem) and §10 (the theorem of
  the cube).
* J. S. Milne, *Abelian Varieties* (2008), I, Theorem 5.1 and Corollary 5.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : Scheme.{u}}

-- Rewrite before `Over.tensorObj_left` unfolds the triple product in the type of `cubeClass`.
/-- **The theorem of the cube over a reduced base.** Let `S` be a reduced locally Noetherian
scheme and `G` a monoid object of `Over S` whose structure morphism is proper, flat and
geometrically integral, for instance an abelian scheme over `S`. The cube class of every
line-bundle class on `G` is trivial. -/
@[simp↓]
theorem cubeClass_eq_one_of_isReduced [IsReduced S] [IsLocallyNoetherian S] {G : Over S}
    [MonObj G] [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom]
    (c : LineBundleClass G.left) : cubeClass c = 1 := by
  -- The triple product is proper, flat and geometrically integral over `S`.
  have : IsProper (G ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Flat (G ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : GeometricallyIntegral (G ⊗ G).hom := by
    rw [Over.tensorObj_hom]
    exact GeometricallyIntegral.pullback_fst_comp _ _
  have : IsProper ((G ⊗ G) ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Flat ((G ⊗ G) ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : GeometricallyIntegral ((G ⊗ G) ⊗ G).hom := by
    rw [Over.tensorObj_hom]
    exact GeometricallyIntegral.pullback_fst_comp _ _
  -- The unit section of the triple product.
  have he : (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (1 : 𝟙_ (Over S) ⟶ G) 1) 1).left ≫ ((G ⊗ G) ⊗ G).hom = 𝟙 S := by
    rw [Over.w, Over.tensorUnit_hom]
  -- By the seesaw principle the cube class is pulled back from its restriction to the unit
  -- section, where all eight terms agree.
  rw [eq_pullback_of_geometrically_fiberwise_trivial (S := S) ((G ⊗ G) ⊗ G).hom he (cubeClass c)
    fun K _ _ s ↦ ?_, pullback_cubeClass, _root_.mul_one, pairing_one_left, _root_.mul_one,
    div_one, pullback_one]
  -- On a geometric fibre the cube class is the cube class of the fibre, which is trivial by the
  -- theorem of the cube over a field.
  let H := (Over.pullback s).obj G
  -- The structure map of `H` is `pullback.snd G.hom s`, but instance search does not unfold it.
  have : IsProper H.hom := inferInstanceAs (IsProper (pullback.snd G.hom s))
  have : GeometricallyIntegral H.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd G.hom s))
  have h := cubeClass_pullback_fst s c
  dsimp only at h
  rw [cubeClass_eq_one, ← pullback_comp] at h
  -- The comparison map of triple products is an isomorphism: `Over.pullback s` is monoidal.
  let π₃ := (Functor.LaxMonoidal.μ (Over.pullback s) G G ▷ H) ≫
    Functor.LaxMonoidal.μ (Over.pullback s) (G ⊗ G) G
  -- `π₃.left` is `(Over.forget _).map π₃`, the form in which instance search sees the isomorphism.
  have : IsIso π₃.left := inferInstanceAs (IsIso ((Over.forget _).map π₃))
  rw [← pullback_pullback_of_comp_eq_id (IsIso.inv_hom_id π₃.left)
    (pullback (pullback.fst ((G ⊗ G) ⊗ G).hom s) (cubeClass c)), ← h, pullback_one]

end TauCeti.AlgebraicGeometry.LineBundleClass
