/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Base change of sections of group objects

Let `G` be a group object over `S` and `G'` a monoid object over `S'`, and let `g : G' ⟶ G` lie over
`f : S' ⟶ S`, form a pullback square with the structure morphisms and be compatible with the
multiplications, so that `G'` is the base change of `G` along `f`. A section `x` of `G` then has a
base change, the unique section `x'` of `G'` with `x' ≫ g = f ≫ x`, and base change of sections is
a homomorphism (`CategoryTheory.Over.sectionsPullback`).

## Main definitions

* `CategoryTheory.Over.sectionsPullback`: base change of sections of a group object, as a
  homomorphism.

## Main results

* `CategoryTheory.Over.eq_sectionsPullback_iff`: the base change `x'` of `x` is characterised by
  `x' ≫ g = f ≫ x`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.Over

attribute [local instance] Over.cartesianMonoidalCategory

variable {C : Type*} [Category* C] [HasPullbacks C] {S S' : C} {f : S' ⟶ S}
  {G : Over S} {G' : Over S'} {g : G'.left ⟶ G.left} [GrpObj G] [MonObj G']
  (hg : IsPullback g G'.hom G.hom f)
  (hμ : μ[G'].left ≫ g = pullback.map _ _ _ _ g g f hg.w.symm hg.w.symm ≫ μ[G].left)

omit [GrpObj G] [MonObj G'] in
include hg in
/-- A section of a base change is determined by its composite with the projection. -/
theorem section_ext_of_isPullback {x y : 𝟙_ (Over S') ⟶ G'} (h : x.left ≫ g = y.left ≫ g) :
    x = y := by
  ext1
  exact hg.hom_ext h ((Over.w x).trans (Over.w y).symm)

/-- **Base change of sections.** Let `G'` be the base change along `f : S' ⟶ S` of a group object
`G` over `S`, with projection `g : G' ⟶ G`. The base change of a section `x` of `G` is the unique
section `x'` of `G'` with `x' ≫ g = f ≫ x` (`eq_sectionsPullback_iff`), and base change of
sections is a homomorphism. -/
noncomputable def sectionsPullback : (𝟙_ (Over S) ⟶ G) →* (𝟙_ (Over S') ⟶ G') where
  toFun x := Over.homMk (hg.lift (f ≫ x.left) (𝟙 S') (by have := Over.w x; simp_all))
    (hg.lift_snd _ _ _)
  map_one' := section_ext_of_isPullback hg <| by
    simp [Hom.one_def, one_left_comp_of_mul_left_comp hg.w hμ]
  map_mul' x y := section_ext_of_isPullback hg <| by
    rw [mul_left_comp_of_mul_left_comp hg.w hμ]
    simp only [Over.homMk_left, hg.lift_fst, Hom.mul_def, Over.comp_left, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp

/-- The base change `x'` of a section `x` satisfies `x' ≫ g = f ≫ x`. -/
@[reassoc (attr := simp)]
theorem sectionsPullback_left_comp (x : 𝟙_ (Over S) ⟶ G) :
    (sectionsPullback hg hμ x).left ≫ g = f ≫ x.left :=
  hg.lift_fst _ _ _

/-- A section `y` of `G'` is the base change of the section `x` of `G` exactly when
`y ≫ g = f ≫ x`. -/
theorem eq_sectionsPullback_iff {x : 𝟙_ (Over S) ⟶ G} {y : 𝟙_ (Over S') ⟶ G'} :
    y = sectionsPullback hg hμ x ↔ y.left ≫ g = f ≫ x.left :=
  ⟨fun h ↦ h ▸ sectionsPullback_left_comp hg hμ x,
    fun h ↦ section_ext_of_isPullback hg (h.trans (sectionsPullback_left_comp hg hμ x).symm)⟩

end CategoryTheory.Over
