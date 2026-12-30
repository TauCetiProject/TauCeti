/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Base change of sections of monoid objects

Let `G` be a monoid object over `S` and `G'` a monoid object over `S'`, and let `g : G' ⟶ G` lie
over `f : S' ⟶ S`, form a pullback square with the structure morphisms and be compatible with the
multiplications, so that `G'` is the base change of `G` along `f`. A section `x` of `G` then has a
base change, the unique section `x'` of `G'` with `x' ≫ g = f ≫ x`, and base change of sections is
a homomorphism (`CategoryTheory.Over.sectionsPullback`): `x'` is the section that corresponds to the
composite of `S' ⟶ S` with `x` under `CategoryTheory.Over.sectionsMulEquivOfIsPullback`. Base change
of sections is the identity along the identity square, and it is functorial for pasting of pullback
squares. The base change `(Over.pullback t).obj G` with its induced monoid structure is such a
square.

## Main definitions

* `CategoryTheory.Over.sectionsPullback`: base change of sections of a monoid object, as a
  homomorphism.
* `CategoryTheory.Over.sectionsPullbackAlong`: base change of sections of a monoid object `G`
  over `S` along `t : S' ⟶ S`, to sections of `(Over.pullback t).obj G`.

## Main results

* `CategoryTheory.Over.one_left_comp_of_isPullback`: the identity section of `G'` lies over that
  of `G`.
* `CategoryTheory.Over.sectionsMulEquivOfIsPullback_sectionsPullback`: as a point of `G` with values
  in `S'`, the base change of `x` is the composite of `S' ⟶ S` with `x`.
* `CategoryTheory.Over.eq_sectionsPullback_iff`: the base change `x'` of `x` is characterised by
  `x' ≫ g = f ≫ x`.
* `CategoryTheory.Over.sectionsPullback_id`, `CategoryTheory.Over.sectionsPullback_comp`: base
  change of sections along the identity square and along a pasted square.
* `CategoryTheory.Over.mul_left_pullback_fst`: the multiplication of `(Over.pullback t).obj G`
  lies over that of `G`, so `sectionsPullback` applies to the chosen pullback square.
* `CategoryTheory.Over.sectionsPullbackAlong_left_fst`,
  `CategoryTheory.Over.sectionsPullbackAlong_comp`: the base change of a section along `t` lies
  over the section, and base change along `t` commutes with postcomposition.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.Over

attribute [local instance] Over.cartesianMonoidalCategory

variable {C : Type*} [Category* C] {S S' : C} {f : S' ⟶ S}
  {G : Over S} {G' : Over S'} {g : G'.left ⟶ G.left}
  [HasPullbacks C] [MonObj G] [MonObj G'] (hg : IsPullback g G'.hom G.hom f)
  (hμ : μ[G'].left ≫ g = pullback.map _ _ _ _ g g f hg.w.symm hg.w.symm ≫ μ[G].left)

include hμ in
/-- If the monoid object `G'` is the base change of the monoid object `G`, compatibly with the
multiplications, then the identity section of `G'` lies over that of `G`. -/
theorem one_left_comp_of_isPullback : η[G'].left ≫ g = f ≫ η[G].left := by
  have h := sectionsMulEquivOfIsPullback_apply_left hg hμ 1
  rw [map_one] at h
  simpa [Hom.one_def] using h.symm

/-- **Base change of sections.** Let `G'` be the base change along `f : S' ⟶ S` of a monoid object
`G` over `S`, with projection `g : G' ⟶ G`. The base change of a section `x` of `G` is the unique
section `x'` of `G'` with `x' ≫ g = f ≫ x` (`eq_sectionsPullback_iff`), and base change of
sections is a homomorphism. -/
noncomputable def sectionsPullback : (𝟙_ (Over S) ⟶ G) →* (𝟙_ (Over S') ⟶ G') :=
  (sectionsMulEquivOfIsPullback hg hμ).symm.toMonoidHom.comp
    ((yonedaMonObj G).map (toUnit (Over.mk f)).op).hom

/-- The base change of a section `x` of `G` corresponds to the composite of `S' ⟶ S` with `x`. This
is not a `simp` lemma, because `MulEquiv.symm_apply_apply` would no longer apply after the
rewrite. -/
theorem sectionsMulEquivOfIsPullback_sectionsPullback (x : 𝟙_ (Over S) ⟶ G) :
    sectionsMulEquivOfIsPullback hg hμ (sectionsPullback hg hμ x) = toUnit (Over.mk f) ≫ x :=
  -- `sectionsPullback` is by definition a composite whose last map is the inverse isomorphism, and
  -- `yonedaMonObj G` maps `toUnit (Over.mk f)` to precomposition with it
  (MulEquiv.apply_symm_apply _ _).trans (yonedaMonObj_map_hom_apply G _ x)

/-- The base change `x'` of a section `x` satisfies `x' ≫ g = f ≫ x`. -/
@[reassoc (attr := simp)]
theorem sectionsPullback_left_comp (x : 𝟙_ (Over S) ⟶ G) :
    (sectionsPullback hg hμ x).left ≫ g = f ≫ x.left := by
  rw [← sectionsMulEquivOfIsPullback_apply_left hg hμ,
    sectionsMulEquivOfIsPullback_sectionsPullback]
  simp

/-- A section `y` of `G'` is the base change of the section `x` of `G` exactly when
`y ≫ g = f ≫ x`. -/
theorem eq_sectionsPullback_iff {x : 𝟙_ (Over S) ⟶ G} {y : 𝟙_ (Over S') ⟶ G'} :
    y = sectionsPullback hg hμ x ↔ y.left ≫ g = f ≫ x.left := by
  rw [(MulEquiv.eq_symm_apply _).mpr (sectionsMulEquivOfIsPullback_sectionsPullback hg hμ x),
    eq_sectionsMulEquivOfIsPullback_symm_apply_iff]
  simp

/-- **Base change of sections along the identity square** is the identity. -/
@[simp]
theorem sectionsPullback_id (x : 𝟙_ (Over S) ⟶ G) :
    sectionsPullback (.id_horiz G.hom) (by simp) x = x :=
  ((eq_sectionsPullback_iff _ _).mpr (by simp)).symm

/-- **Base change of sections is functorial**: base change of sections along a pasted pullback
square is the composite of the base changes along the two squares. -/
theorem sectionsPullback_comp {S'' : C} {f' : S'' ⟶ S'} {G'' : Over S''} [MonObj G'']
    {g' : G''.left ⟶ G'.left} (hg' : IsPullback g' G''.hom G'.hom f')
    (hμ' : μ[G''].left ≫ g' = pullback.map _ _ _ _ g' g' f' hg'.w.symm hg'.w.symm ≫ μ[G'].left)
    (x : 𝟙_ (Over S) ⟶ G) :
    sectionsPullback (hg'.paste_horiz hg)
        (by rw [reassoc_of% hμ', hμ, pullback.map_comp_assoc]) x =
      sectionsPullback hg' hμ' (sectionsPullback hg hμ x) :=
  ((eq_sectionsPullback_iff _ _).mpr (by simp)).symm

end CategoryTheory.Over

namespace CategoryTheory.Over

attribute [local instance] Over.cartesianMonoidalCategory

open scoped CategoryTheory.Obj

variable {C : Type*} [Category* C] [HasPullbacks C] {S S' : C} (t : S' ⟶ S) (G : Over S)
  [MonObj G]

/-- The multiplication of the base change `(Over.pullback t).obj G` of a monoid object `G` lies over
the multiplication of `G`. -/
@[reassoc]
theorem mul_left_pullback_fst :
    μ[(Over.pullback t).obj G].left ≫ pullback.fst G.hom t =
      pullback.map _ _ _ _ (pullback.fst G.hom t) (pullback.fst G.hom t) t
        pullback.condition.symm pullback.condition.symm ≫ μ[G].left := by
  have h : ((Over.pullback t).map μ[G]).left ≫ pullback.fst G.hom t =
      pullback.fst (G ⊗ G).hom t ≫ μ[G].left := by
    simp
  rw [Functor.obj.μ_def, Over.comp_left, Category.assoc, h, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
  exacts [Over.μ_pullback_left_fst_fst _ _, Over.μ_pullback_left_fst_snd _ _]

/-- **Base change of sections along a morphism.** Base change of sections of a monoid object `G`
over `S` along `t : S' ⟶ S`, to sections of `(Over.pullback t).obj G`: the homomorphism
`sectionsPullback` for the chosen pullback square. -/
noncomputable def sectionsPullbackAlong :
    (𝟙_ (Over S) ⟶ G) →* (𝟙_ (Over S') ⟶ (Over.pullback t).obj G) :=
  sectionsPullback (IsPullback.of_hasPullback G.hom t) (mul_left_pullback_fst t G)

variable {G}

/-- The base change of a section `x` along `t` lies over `x`. -/
@[reassoc (attr := simp)]
theorem sectionsPullbackAlong_left_fst (x : 𝟙_ (Over S) ⟶ G) :
    (sectionsPullbackAlong t G x).left ≫ pullback.fst G.hom t = t ≫ x.left :=
  sectionsPullback_left_comp _ _ x

/-- Base change of sections along `t` commutes with postcomposition by a morphism. -/
theorem sectionsPullbackAlong_comp {G' : Over S} [MonObj G'] (x : 𝟙_ (Over S) ⟶ G)
    (e : G ⟶ G') :
    sectionsPullbackAlong t G' (x ≫ e) = sectionsPullbackAlong t G x ≫ (Over.pullback t).map e :=
  ((eq_sectionsPullback_iff _ _).2 (by simp)).symm

end CategoryTheory.Over
