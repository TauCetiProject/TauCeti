/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Base change of sections of a group scheme

A section of a group scheme `G` over `S` pulls back to a section of the base change of `G` along
any `t : T ⟶ S`. This file packages the pull-back as a homomorphism of groups of sections and
records how it interacts with the first projection, with homomorphisms of group schemes and with
`TauCeti.GroupScheme.baseChangeSectionMulEquiv`.

## Main definitions

* `TauCeti.GroupScheme.baseChangeSectionHom`: the homomorphism from sections of `G` over `S` to
  sections of its base change over `T`.

## Main results

* `TauCeti.GroupScheme.baseChangeSectionHom_left_fst`: the pulled-back section lies over the
  section.
* `TauCeti.GroupScheme.baseChangeSectionHom_comp`: pull-back of sections commutes with
  homomorphisms of group schemes.
* `TauCeti.GroupScheme.baseChangeSectionMulEquiv_baseChangeSectionHom`: under the identification
  of sections of the base change with points of `G` over `t`, the pulled-back section is the
  section composed with `t`.

## References

* Adapted from the pull-back of level points in `New.ThetaObject` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

variable {S T : Scheme.{u}}

/-- **Base change of sections.** A section of a group scheme `G` over `S` pulls back to a section
of its base change along `t : T ⟶ S`; this is a homomorphism of groups of sections. -/
noncomputable def baseChangeSectionHom (t : T ⟶ S) (G : Over S) [GrpObj G] :
    (𝟙_ (Over S) ⟶ G) →* (𝟙_ (Over T) ⟶ (Over.pullback t).obj G) where
  toFun x := Functor.LaxMonoidal.ε (Over.pullback t) ≫ (Over.pullback t).map x
  map_one' := by rw [Functor.map_one, MonObj.comp_one]
  map_mul' x y := by rw [Functor.map_mul, MonObj.comp_mul]

variable (t : T ⟶ S) {G : Over S} [GrpObj G]

theorem baseChangeSectionHom_apply (x : 𝟙_ (Over S) ⟶ G) :
    baseChangeSectionHom t G x =
      Functor.LaxMonoidal.ε (Over.pullback t) ≫ (Over.pullback t).map x :=
  (rfl)

/-- The base change of a section lies over the section: its composite with the first projection
is `t` followed by the section. -/
@[reassoc (attr := simp)]
theorem baseChangeSectionHom_left_fst (x : 𝟙_ (Over S) ⟶ G) :
    (baseChangeSectionHom t G x).left ≫ Limits.pullback.fst G.hom t = t ≫ x.left := by
  simp [baseChangeSectionHom_apply]

/-- Base change of sections commutes with postcomposition by a morphism of group schemes. -/
theorem baseChangeSectionHom_comp {G' : Over S} [GrpObj G'] (x : 𝟙_ (Over S) ⟶ G)
    (e : G ⟶ G') :
    baseChangeSectionHom t G' (x ≫ e) = baseChangeSectionHom t G x ≫ (Over.pullback t).map e := by
  simp only [baseChangeSectionHom_apply, Functor.map_comp, Category.assoc]

/-- Under `baseChangeSectionMulEquiv`, the base change of a section `x` is the point `x` composed
with `t`. -/
theorem baseChangeSectionMulEquiv_baseChangeSectionHom (G : Grp (Over S))
    (x : 𝟙_ (Over S) ⟶ G.X) :
    baseChangeSectionMulEquiv t G (baseChangeSectionHom t G.X x) =
      SemiCartesianMonoidalCategory.toUnit (Over.mk t) ≫ x :=
  Over.OverMorphism.ext ((baseChangeSectionMulEquiv_apply_left t G _).trans
    (baseChangeSectionHom_left_fst t x))

end TauCeti.GroupScheme
