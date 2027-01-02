/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.CategoryTheory.Aut.CategoricalQuotient
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits
import TauCeti.Data.Set.Image
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent
import TauCeti.Geometry.RingedSpace.OpenImmersion
import TauCeti.Geometry.RingedSpace.PresheafedSpace.GroupQuotient
import TauCeti.Topology.Category.TopCat.GroupQuotient
import TauCeti.Topology.Constructions.Basic

/-!
# Quotients of locally ringed spaces by groups

Let a group `G` act on a locally ringed space `X` by automorphisms, `ρ : G →* Aut X`. A morphism
`q : X ⟶ Y` is a *geometric quotient* of `X` by `G`
(`AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient`) when it is `G`-invariant, presents the
space `Y` as the orbit space `X / G` with the quotient topology, and identifies the structure sheaf
of `Y` with the sheaf of invariants: the sections of `𝒪_Y` over `U` are the `G`-invariant sections
of `𝒪_X` over `q⁻¹ U`. This adapts Mumford's definition of a geometric quotient from schemes to
locally ringed spaces. This file proves that

* a geometric quotient is a categorical quotient: every `G`-invariant morphism from `X` to a locally
  ringed space factors uniquely through `q` (`IsGeometricQuotient.isCategoricalQuotient`);
* geometric quotients exist (`exists_isGeometricQuotient`), and so every categorical quotient is
  geometric (`isGeometricQuotient_iff_isCategoricalQuotient`);
* geometric quotients are compatible with restriction to open subsets of `Y`
  (`IsGeometricQuotient.of_isOpenImmersion`).

There is no condition on the group or on the action.

Spaces modelled on a given class of local models, such as complex analytic spaces, are full
subcategories of the locally ringed spaces over a base, and the quotient of such a space by a finite
group is the locally ringed space here once it is shown to have local models of the same class. By
the compatibility with open subsets this is a local question on `Y`.

Mathlib constructs colimits of locally ringed spaces; the existence theorem uses the description of
the points and the sections of the colimit of an action, in
`TauCeti.Topology.Category.TopCat.GroupQuotient` and
`TauCeti.Geometry.RingedSpace.PresheafedSpace.GroupQuotient`.

## Main definitions

* `AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient ρ q`: `q` is the quotient of `X` by the
  action `ρ`, with the orbit space as underlying space and the sheaf of invariant sections as
  structure sheaf.

## Main results

* `AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient.isCategoricalQuotient`: the universal
  property.
* `AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient.isOpenQuotientMap`: the quotient
  morphism is open.
* `AlgebraicGeometry.LocallyRingedSpace.exists_isGeometricQuotient`: existence.
* `AlgebraicGeometry.LocallyRingedSpace.isGeometricQuotient_iff_isCategoricalQuotient`: geometric
  and categorical quotients agree.
* `AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient.of_isOpenImmersion`: restriction to open
  subsets of the quotient.
* `AlgebraicGeometry.LocallyRingedSpace.isGeometricQuotient_of_isIso`: an isomorphism is the
  quotient by a trivial action.

## References

* H. Cartan, *Quotient d'un espace analytique par un groupe d'automorphismes*, in *Algebraic
  Geometry and Topology*, Princeton University Press (1957), 90–102.
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer (1994),
  Chapter 0, §2: Definition 0.6 for geometric quotients of schemes, and Proposition 0.1 for the fact
  that they are categorical quotients.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open TauCeti.CategoryTheory

universe u w

namespace AlgebraicGeometry.LocallyRingedSpace

variable {G : Type w} [Group G] {X Y : LocallyRingedSpace.{u}}

/-- A morphism `q : X ⟶ Y` of locally ringed spaces is a **geometric quotient** of `X` by an action
`ρ` of a group `G` when it is invariant, `Y` carries the quotient topology, the fibres of `q` are
the orbits of `G`, and the sections of `𝒪_Y` over `U` are the `G`-invariant sections of `𝒪_X` over
`q⁻¹ U`. -/
structure IsGeometricQuotient (ρ : G →* Aut X) (q : X ⟶ Y) : Prop where
  /-- The quotient morphism is invariant. -/
  asIso_hom_comp (g : G) : (ρ g).asIso.hom ≫ q = q
  /-- The quotient carries the quotient topology. -/
  isQuotientMap : IsQuotientMap q.base
  /-- Points with the same image lie in the same orbit. -/
  exists_base_eq {x y : X} : q.base x = q.base y → ∃ g, (ρ g).asIso.hom.base x = y
  /-- Sections of the quotient are determined by their pullbacks. -/
  app_injective (U : Opens Y) : Function.Injective (q.c.app (op U))
  /-- Every invariant section over the preimage of an open of the quotient is a pullback. -/
  exists_app_eq (U : Opens Y) (s : X.presheaf.obj (op ((Opens.map q.base).obj U))) :
    (∀ g e, (ρ g).asIso.hom.toHom.appLE _ _ e s = s) → ∃ t, q.c.app (op U) t = s

/-! ### The universal property -/

namespace IsGeometricQuotient

attribute [reassoc] asIso_hom_comp

variable {ρ : G →* Aut X} {q : X ⟶ Y} (h : IsGeometricQuotient ρ q)
include h

/-- Two points have the same image in the quotient exactly when they lie in the same orbit. -/
theorem base_eq_base_iff {x y : X} :
    q.base x = q.base y ↔ ∃ g, (ρ g).asIso.hom.base x = y := by
  refine ⟨h.exists_base_eq, ?_⟩
  rintro ⟨g, rfl⟩
  exact (base_base_apply_of_comp_eq (h.asIso_hom_comp g) x).symm

/-- **The quotient morphism is open**: the preimage of the image of an open subset is the union of
its translates. -/
theorem isOpenQuotientMap : IsOpenQuotientMap q.base :=
  -- the action of `g` on the underlying space is the map `(ρ g).asIso.hom.base`
  TopCat.isOpenQuotientMap_of_apply_eq_apply_iff
    (σ := (forgetToTop.mapAut X).comp ρ) h.isQuotientMap h.base_eq_base_iff

/-- **The structure sheaf of the quotient is the sheaf of invariants**: a section of `𝒪_X` over
`q⁻¹ U` comes from a section of `𝒪_Y` over `U` exactly when it is invariant. -/
theorem mem_range_app_iff {U : Opens Y} {s : X.presheaf.obj (op ((Opens.map q.base).obj U))} :
    s ∈ (q.c.app (op U)).hom.range ↔ ∀ g e, (ρ g).asIso.hom.toHom.appLE _ _ e s = s := by
  refine ⟨?_, h.exists_app_eq U s⟩
  rintro ⟨t, rfl⟩ g e
  have hg := PresheafedSpace.appLE_comp_appLE_of_comp_eq
    (congrArg Hom.toHom (h.asIso_hom_comp g)) le_rfl e le_rfl
  rw [PresheafedSpace.Hom.appLE_eq_app] at hg
  exact congr($hg t)

/-- **A geometric quotient is a categorical quotient**: every invariant morphism to a locally ringed
space factors uniquely through it. -/
theorem isCategoricalQuotient : IsCategoricalQuotient ρ q :=
  .of_existsUnique_comp_eq h.asIso_hom_comp fun Z f hf ↦
    Hom.existsUnique_comp_eq_of_mem_range q h.isQuotientMap h.app_injective f
      (fun x y e ↦ by
        obtain ⟨g, rfl⟩ := h.exists_base_eq e
        exact (base_base_apply_of_comp_eq (hf g) x).symm)
      fun W V e s ↦ h.exists_app_eq V _ fun g e' ↦
        congr($(PresheafedSpace.appLE_comp_appLE_of_comp_eq (congrArg Hom.toHom (hf g)) e e' e) s)

omit h in
/-- **Geometric quotients only depend on the image of the action.** -/
theorem comp_iff_of_surjective {K : Type*} [Group K] {f : K →* G} (hf : Function.Surjective f) :
    IsGeometricQuotient (ρ.comp f) q ↔ IsGeometricQuotient ρ q := by
  constructor <;> intro h
  · refine ⟨hf.forall.2 h.asIso_hom_comp, h.isQuotientMap, fun e ↦ ?_, h.app_injective,
      fun U s hs ↦ h.exists_app_eq U s fun g ↦ hs (f g)⟩
    obtain ⟨g, hg⟩ := h.exists_base_eq e
    exact ⟨f g, hg⟩
  · exact ⟨fun g ↦ h.asIso_hom_comp (f g), h.isQuotientMap,
      fun e ↦ hf.exists.1 (h.exists_base_eq e), h.app_injective,
      fun U s hs ↦ h.exists_app_eq U s (hf.forall.2 hs)⟩

end IsGeometricQuotient

/-! ### Restriction to open subsets -/

section OpenImmersion

/-- **Geometric quotients restrict to open subsets.** In a commutative square
```
X' --i--> X
|         |
q'        q
v         v
Y' --j--> Y
```
with open immersions `i` and `j`, let `q` be a geometric quotient by `G`, let `i` be equivariant for
an action `ρ'` of `G` on `X'` and let the image of `i` contain the preimage of that of `j`. Then
`q'` is a geometric quotient by `G`. For an open subset `V` of `Y` this applies to
`X|_{q⁻¹ V} ⟶ Y|_V`. -/
theorem IsGeometricQuotient.of_isOpenImmersion {ρ : G →* Aut X} {q : X ⟶ Y}
    (h : IsGeometricQuotient ρ q) {X' Y' : LocallyRingedSpace.{u}} {ρ' : G →* Aut X'}
    {q' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]
    (sq : q' ≫ j = i ≫ q) (hi : ∀ g, (ρ' g).asIso.hom ≫ i = i ≫ (ρ g).asIso.hom)
    (hrange : q.base ⁻¹' Set.range j.base ⊆ Set.range i.base) :
    IsGeometricQuotient ρ' q' := by
  have hio := PresheafedSpace.IsOpenImmersion.base_open (f := i.toHom)
  have hjo := PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)
  have hj : Function.Injective j.base := hjo.injective
  have hsq := base_base_apply_eq_of_comp_eq sq
  have hinv (g : G) : (ρ' g).asIso.hom ≫ q' = q' := by
    rw [← cancel_mono j, Category.assoc, sq, reassoc_of% (hi g), h.asIso_hom_comp]
  -- On sections, the square compares `q'` over `W` with `q` over the image of `W`.
  let J (W : Opens Y') : Opens Y := (PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).obj W
  have hJ (W : Opens Y') : W ≤ (Opens.map j.base).obj (J W) := fun y hy ↦ ⟨y, hy, rfl⟩
  have hI (W : Opens Y') :
      (Opens.map q'.base).obj W ≤ (Opens.map i.base).obj ((Opens.map q.base).obj (J W)) :=
    fun x hx ↦ ⟨q'.base x, hx, hsq x⟩
  have hbj (W : Opens Y') : Function.Bijective (j.toHom.appLE _ _ (hJ W)) :=
    have := PresheafedSpace.IsOpenImmersion.isIso_appLE j.toHom (hJ W) subset_rfl
    ConcreteCategory.bijective_of_isIso _
  have hbi (W : Opens Y') : Function.Bijective (i.toHom.appLE _ _ (hI W)) :=
    have := PresheafedSpace.IsOpenImmersion.isIso_appLE i.toHom (hI W)
      (hj.preimage_image_eq_image_preimage hsq hrange _).subset
    ConcreteCategory.bijective_of_isIso _
  have hsec (W : Opens Y') (t : Y.presheaf.obj (op (J W))) :
      q'.c.app (op W) (j.toHom.appLE _ _ (hJ W) t) =
        i.toHom.appLE _ _ (hI W) (q.c.app (op (J W)) t) := by
    have hW := PresheafedSpace.appLE_comp_appLE_eq_of_comp_eq (congrArg Hom.toHom sq)
      (hJ W) le_rfl le_rfl (hI W)
    rw [PresheafedSpace.Hom.appLE_eq_app, PresheafedSpace.Hom.appLE_eq_app] at hW
    exact congr($hW t)
  refine ⟨hinv, h.isQuotientMap.of_comp_eq_comp_of_isOpenMap q'.base.hom.continuous
    hio.isOpenMap hjo.continuous hj (funext fun x ↦ (hsq x).symm) hrange,
    fun {x y} e ↦ ?_, fun W ↦ ?_, fun W s hs ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_base_eq ((hsq x).symm.trans ((congrArg j.base e).trans (hsq y)))
    exact ⟨g, hio.injective ((base_base_apply_eq_of_comp_eq (hi g) x).trans hg)⟩
  · intro t₁ t₂ ht
    obtain ⟨t₁, rfl⟩ := (hbj W).surjective t₁
    obtain ⟨t₂, rfl⟩ := (hbj W).surjective t₂
    rw [hsec, hsec] at ht
    rw [h.app_injective _ ((hbi W).injective ht)]
  · obtain ⟨s, rfl⟩ := (hbi W).surjective s
    suffices ∀ g e, (ρ g).asIso.hom.toHom.appLE _ _ e s = s by
      obtain ⟨t, rfl⟩ := h.exists_app_eq (J W) s this
      exact ⟨_, hsec W t⟩
    refine fun g e ↦ (hbi W).injective ?_
    have e' : (Opens.map q'.base).obj W ≤
        (Opens.map (ρ' g).asIso.hom.base).obj ((Opens.map q'.base).obj W) :=
      PresheafedSpace.map_base_obj_le_of_comp_eq (φ := (ρ' g).asIso.hom.toHom) (q := q'.toHom)
        ((Category.id_comp _).trans (congrArg Hom.toHom (hinv g)).symm) W
    exact congr($(PresheafedSpace.appLE_comp_appLE_eq_of_comp_eq
      (congrArg Hom.toHom (hi g).symm) e (hI W) (hI W) e') s).trans (hs g e')

end OpenImmersion

/-! ### Existence -/

section Existence

variable {ρ : G →* Aut X} {q : X ⟶ Y}

/-- **The geometric quotients of locally ringed spaces are the categorical quotients.** -/
theorem isGeometricQuotient_iff_isCategoricalQuotient :
    IsGeometricQuotient ρ q ↔ IsCategoricalQuotient ρ q := by
  refine ⟨IsGeometricQuotient.isCategoricalQuotient, fun h ↦ ?_⟩
  -- Replace `G` by its image in `Aut X`, which lies in the universe of `X`.
  have hsurj := ρ.rangeRestrict_surjective
  have hρ : ρ.range.subtype.comp ρ.rangeRestrict = ρ := ρ.subtype_comp_rangeRestrict
  rw [← hρ, IsGeometricQuotient.comp_iff_of_surjective hsurj]
  rw [← hρ, IsCategoricalQuotient.comp_iff_of_surjective hsurj] at h
  have : PreservesColimitsOfSize.{u, 0} forgetToSheafedSpace.{u} :=
    preservesColimitsOfSize_shrink.{0, u, u, u} _
  let F := forgetToSheafedSpace.{u} ⋙ SheafedSpace.forgetToPresheafedSpace
  have hP := h.map F
  have hT := hP.map (PresheafedSpace.forget CommRingCat.{u})
  -- The functors forget structure: `F.map f` is `f.toHom` and its image in `TopCat` is `f.base`, by
  -- definition. So the facts about the images of `q` and of the action are about `q` and `ρ`.
  have hbase : IsQuotientMap q.base := TopCat.isQuotientMap_of_isCategoricalQuotient hT
  have hfib {x y : X} : q.base x = q.base y ↔
      ∃ g, (ρ.range.subtype g).asIso.hom.base x = y :=
    TopCat.apply_eq_apply_iff_of_isCategoricalQuotient hT
  have hinj (U : Opens Y) : Function.Injective (q.c.app (op U)) :=
    PresheafedSpace.c_app_injective_of_isCategoricalQuotient (C := CommRingCat.{u}) hP U
  have hsec (U : Opens Y) (s : X.presheaf.obj (op ((Opens.map q.base).obj U))) :
      (∃ t, q.c.app (op U) t = s) ↔
        ∀ g e, (ρ.range.subtype g).asIso.hom.toHom.appLE _ _ e s = s :=
    PresheafedSpace.exists_c_app_eq_iff_of_isCategoricalQuotient (C := CommRingCat.{u}) hP
  exact ⟨h.asIso_hom_comp, hbase, hfib.1, hinj, fun U s ↦ (hsec U s).2⟩

/-- An isomorphism is a geometric quotient by a trivial action. There is no condition on `X`, which
may for instance have nilpotent sections. -/
theorem isGeometricQuotient_of_isIso [IsIso q] (hρ : ∀ g, ρ g = 1) : IsGeometricQuotient ρ q :=
  isGeometricQuotient_iff_isCategoricalQuotient.2 (.of_isIso hρ)

/-- **Quotients of locally ringed spaces by groups exist**: for every action of a group on a locally
ringed space `X`, the orbit space with the sheaf of invariant sections is a locally ringed space,
and a geometric quotient of `X`. -/
theorem exists_isGeometricQuotient (ρ : G →* Aut X) :
    ∃ (Y : LocallyRingedSpace.{u}) (q : X ⟶ Y), IsGeometricQuotient ρ q := by
  have : HasColimitsOfSize.{u, 0} LocallyRingedSpace.{u} := hasColimitsOfSizeShrink.{u, 0, u, u} _
  obtain ⟨Y, q, h⟩ := exists_isCategoricalQuotient ρ.range.subtype
  refine ⟨Y, q, isGeometricQuotient_iff_isCategoricalQuotient.2 ?_⟩
  rw [← ρ.subtype_comp_rangeRestrict]
  exact (IsCategoricalQuotient.comp_iff_of_surjective ρ.rangeRestrict_surjective).2 h

end Existence

end AlgebraicGeometry.LocallyRingedSpace
