/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Geometric setups

A six-functor formalism on a category `C` has the functors `f_!` only for the morphisms `f` of
some class `E`. The pair `(C, E)` is a *geometric setup* if `E` contains the identities, is
stable under composition, has all pullbacks along arbitrary morphisms of `C`, is stable under
these pullbacks, and contains the diagonal of each of its morphisms. The category `C` need not
have all pullbacks. This file treats ordinary categories; the comparison with geometric setups on
quasicategories is `CategoryTheory.nerve.isGeometricSetup_iff`.

## Main definitions

* `CategoryTheory.MorphismProperty.IsGeometricSetup`: the class `E` is a geometric setup on `C`.

## Main results

* `CategoryTheory.MorphismProperty.IsGeometricSetup.of_hasOfPostcompProperty`: right cancellation
  can replace the condition on the diagonals. Conversely, a geometric setup has right cancellation.
* `CategoryTheory.MorphismProperty.IsGeometricSetup.of_le`: a smaller class than one with
  pullbacks is a geometric setup if it is multiplicative, stable under base change and contains the
  diagonals of its morphisms.
* `CategoryTheory.MorphismProperty.IsGeometricSetup.inf`: the intersection of a geometric setup with
  a multiplicative class that is stable under base change and contains the diagonals of its
  morphisms is a geometric setup.
* `CategoryTheory.MorphismProperty.isGeometricSetup_top_iff`: all morphisms of `C` form a geometric
  setup exactly when `C` has pullbacks.

The diagonal condition does not follow from the other ones: the surjective maps of types are not a
geometric setup (`CategoryTheory.MorphismProperty.not_isGeometricSetup_epimorphisms_type`).

* For a multiplicative class with right cancellation, if pullbacks of two arrows in the
  class exist and both projections belong to the class, the wide subcategory has pullbacks.
  The inclusion preserves them (`hasPullbacks_wideSubcategory` and
  `preservesLimitsOfShape_wideSubcategoryInclusion`).

## References

* C. Heyer, L. Mann, *6-functor formalisms and smooth representations*,
  [arXiv:2410.13038](https://arxiv.org/abs/2410.13038), Definition 2.1.1 and Lemma 2.1.5.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- A class `E` of morphisms of `C` is a geometric setup if it is multiplicative, the pullbacks of
its morphisms along arbitrary morphisms of `C` exist and are in `E`, and the diagonal of each of its
morphisms is in `E`. -/
class IsGeometricSetup (E : MorphismProperty C) : Prop extends
    E.IsMultiplicative, E.IsStableUnderBaseChange, E.HasPullbacks where
  /-- The diagonal of a morphism of `E` is in `E`. -/
  diagonal_mem ⦃X Y : C⦄ (f : X ⟶ Y) [HasPullback f f] (hf : E f) : E (pullback.diagonal f)

variable {E : MorphismProperty C}

/-- A geometric setup has right cancellation. -/
instance [E.IsGeometricSetup] : E.HasOfPostcompProperty E :=
  (hasOfPostcompProperty_iff_forall_diagonal fun _ _ f hf ↦ E.hasPullback f hf).mpr
    IsGeometricSetup.diagonal_mem

/-- In the definition of a geometric setup, right cancellation can replace the condition on the
diagonals. -/
theorem IsGeometricSetup.of_hasOfPostcompProperty [E.IsMultiplicative] [E.IsStableUnderBaseChange]
    [E.HasPullbacks] [E.HasOfPostcompProperty E] : E.IsGeometricSetup where
  diagonal_mem _ _ f _ hf := diagonal_mem_of_hasOfPostcompProperty f hf

/-! ### Pullbacks in the wide subcategory -/

section

variable [E.IsMultiplicative] [E.HasPullbacksAgainst E] [E.IsStableUnderBaseChangeAgainst E]
  [E.HasOfPostcompProperty E]

/-- A cospan of admissible arrows has a common pullback in both categories. -/
private theorem exists_isPullback_hom {X Y S : WideSubcategory E}
    (f : X ⟶ S) (g : Y ⟶ S) :
    ∃ (P : WideSubcategory E) (p : P ⟶ X) (q : P ⟶ Y),
      IsPullback p q f g ∧ IsPullback p.hom q.hom f.hom g.hom := by
  have := hasPullback_ofHasPullbacksAgainst f.property g.property
  have : E.IsStableUnderBaseChangeAlong f.hom :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong f.hom f.property
  have : E.IsStableUnderBaseChangeAlong g.hom :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong g.hom g.property
  let P : WideSubcategory E := ⟨pullback f.hom g.hom⟩
  let p : P ⟶ X := ⟨_, E.pullback_fst f.hom g.hom g.property⟩
  let q : P ⟶ Y := ⟨_, E.pullback_snd f.hom g.hom f.property⟩
  have h : IsPullback p.hom q.hom f.hom g.hom := .of_hasPullback _ _
  refine ⟨P, p, q, IsPullback.mk' (WideSubcategory.hom_ext E h.w) ?_ ?_, h⟩
  · intro T a b hp hq
    exact WideSubcategory.hom_ext E (h.hom_ext (congrArg (·.hom) hp) (congrArg (·.hom) hq))
  · intro T a b w
    obtain ⟨l, hl, hr⟩ := h.exists_lift a.hom b.hom (congrArg (·.hom) w)
    have hlE := E.of_postcomp (W' := E) l p.hom p.property (by rw [hl]; exact a.property)
    exact ⟨⟨l, hlE⟩, WideSubcategory.hom_ext E hl, WideSubcategory.hom_ext E hr⟩

/-- A multiplicative class with right cancellation and pullbacks stable within the class
forms a wide subcategory with pullbacks. -/
instance hasPullbacks_wideSubcategory :
    HasPullbacks (WideSubcategory E) := by
  have {X Y S : WideSubcategory E} {f : X ⟶ S} {g : Y ⟶ S} : HasLimit (cospan f g) := by
    obtain ⟨_, _, _, h, _⟩ := exists_isPullback_hom f g
    exact h.hasPullback
  exact hasPullbacks_of_hasLimit_cospan _

/-- For a multiplicative class with right cancellation and pullbacks stable within the class,
the inclusion of the wide subcategory preserves pullbacks. -/
instance preservesLimitsOfShape_wideSubcategoryInclusion :
    PreservesLimitsOfShape WalkingCospan (wideSubcategoryInclusion E) :=
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ ↦
    exists_isPullback_hom f g

end

/-! ### Examples and smaller classes -/

/-- The isomorphisms of a category form a geometric setup. -/
instance : (isomorphisms C).IsGeometricSetup :=
  .of_hasOfPostcompProperty

/-- If `C` has pullbacks, all its morphisms form a geometric setup. -/
instance [HasPullbacks C] : (⊤ : MorphismProperty C).IsGeometricSetup :=
  .of_hasOfPostcompProperty

/-- All morphisms of a category form a geometric setup if and only if the category has
pullbacks. -/
theorem isGeometricSetup_top_iff : (⊤ : MorphismProperty C).IsGeometricSetup ↔ HasPullbacks C :=
  ⟨fun _ ↦
    have {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} : HasLimit (cospan f g) :=
      have hf : (⊤ : MorphismProperty C) f := trivial
      (⊤ : MorphismProperty C).hasPullback g hf
    hasPullbacks_of_hasLimit_cospan C, fun _ ↦ inferInstance⟩

/-- Let the pullbacks of the morphisms of `E` exist. A smaller class is a geometric setup if it is
multiplicative, stable under base change, and contains the diagonals of its morphisms. -/
theorem IsGeometricSetup.of_le {E₀ : MorphismProperty C} [E.HasPullbacks] [E₀.IsMultiplicative]
    [E₀.IsStableUnderBaseChange] (hle : E₀ ≤ E)
    (diagonal_mem : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [HasPullback f f], E₀ f → E₀ (pullback.diagonal f)) :
    E₀.IsGeometricSetup where
  hasPullback g hf := E.hasPullback g (hle _ hf)
  diagonal_mem := diagonal_mem

/-- The intersection of a geometric setup with a multiplicative class that is stable under base
change and contains the diagonals of its morphisms is a geometric setup. The pullbacks of morphisms
of the second class need not exist: the condition concerns only the diagonals that exist. -/
theorem IsGeometricSetup.inf {E₀ : MorphismProperty C} [E.IsGeometricSetup] [E₀.IsMultiplicative]
    [E₀.IsStableUnderBaseChange]
    (diagonal_mem : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [HasPullback f f], E₀ f → E₀ (pullback.diagonal f)) :
    (E ⊓ E₀).IsGeometricSetup :=
  .of_le (E := E) inf_le_left fun _ _ f _ hf ↦
    ⟨IsGeometricSetup.diagonal_mem f hf.1, diagonal_mem f hf.2⟩

/-- The intersection of a geometric setup with a multiplicative class that is stable under base
change and has right cancellation is a geometric setup. -/
instance {E₀ : MorphismProperty C} [E.IsGeometricSetup] [E₀.IsMultiplicative]
    [E₀.IsStableUnderBaseChange] [E₀.HasOfPostcompProperty E₀] : (E ⊓ E₀).IsGeometricSetup :=
  .inf fun _ _ f _ hf ↦ diagonal_mem_of_hasOfPostcompProperty f hf

/-- The surjective maps of types are not a geometric setup: they are stable under composition and
base change, but the diagonal of `Bool ⟶ PUnit` is not surjective. -/
theorem not_isGeometricSetup_epimorphisms_type :
    ¬ (epimorphisms (Type u)).IsGeometricSetup := fun _ ↦ by
  let f : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ ↦ ⟨true⟩
  let g : ULift.{u} Bool ⟶ PUnit.{u + 1} := ↾fun _ ↦ ⟨⟩
  have hg : epimorphisms _ g := (epi_iff_surjective g).mpr fun _ ↦ ⟨⟨true⟩, Subsingleton.elim _ _⟩
  have hfg : epimorphisms _ (f ≫ g) :=
    (epi_iff_surjective _).mpr fun _ ↦ ⟨⟨⟩, Subsingleton.elim _ _⟩
  have hf := (epimorphisms (Type u)).of_postcomp (W' := epimorphisms (Type u)) f g hg hfg
  obtain ⟨_, hx⟩ := (epi_iff_surjective f).mp hf ⟨false⟩
  simp [f] at hx

end CategoryTheory.MorphismProperty
