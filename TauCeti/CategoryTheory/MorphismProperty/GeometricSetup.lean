/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.MorphismProperty.Over
public import TauCeti.CategoryTheory.MorphismProperty.WideSubcategory

/-!
# Geometric setups

A six-functor formalism on a category `C` has the functors `f_!` only for the morphisms `f` of
some class `E`. The pair `(C, E)` is a *geometric setup* if `E` contains the identities, is
stable under composition, has all pullbacks along arbitrary morphisms of `C`, is stable under
these pullbacks, and contains the diagonal of each of its morphisms. The category `C` need not
have all pullbacks. This file treats ordinary categories.

## Main definitions

* `CategoryTheory.MorphismProperty.IsGeometricSetup`: the class `E` is a geometric setup on `C`.
* `CategoryTheory.MorphismProperty.IsGeometricSetupHom`: a functor is a morphism of geometric setups
  if it carries `E` into `E'` and preserves the pullbacks along morphisms of `E`.

## Main results

* `CategoryTheory.MorphismProperty.isGeometricSetup_iff_hasPullbacks_and_preservesLimitsOfShape`:
  if `E` is multiplicative and the pullbacks of morphisms of `E` exist and are in `E`, then `E` is a
  geometric setup exactly when the wide subcategory of `E` has pullbacks and its inclusion into `C`
  preserves them.
* `CategoryTheory.MorphismProperty.IsGeometricSetup.of_le`: a smaller class than one with
  pullbacks is a geometric setup if it is multiplicative, stable under base change and contains the
  diagonals of its morphisms.
* `CategoryTheory.MorphismProperty.IsGeometricSetup.inf`: the intersection of a geometric setup with
  a multiplicative class that is stable under base change and contains the diagonals of its
  morphisms is a geometric setup.
* `CategoryTheory.MorphismProperty.isGeometricSetup_top_iff`, with the instance for `⊤`: in
  particular, all morphisms of the slice over `S` of the wide subcategory of `E` form a geometric
  setup, because this slice has pullbacks.
* `CategoryTheory.MorphismProperty.isGeometricSetupHom_overPullback`: base change along a morphism
  `S' ⟶ S` of `C` is a morphism of geometric setups between the slices.
* `CategoryTheory.MorphismProperty.IsGeometricSetupHom.preservesLimitsOfShape_wideSubcategoryMap`: a
  morphism of geometric setups restricts to a functor of wide subcategories that preserves
  pullbacks.

The diagonal condition does not follow from the other ones: the surjective maps of types are not a
geometric setup (`CategoryTheory.MorphismProperty.not_isGeometricSetup_epimorphisms_type`).

## References

* C. Heyer, L. Mann, *6-functor formalisms and smooth representations*,
  [arXiv:2410.13038](https://arxiv.org/abs/2410.13038), Definition 2.1.1 and Lemma 2.1.5.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {B : Type u₃} [Category.{v₃} B]

/-- A class `E` of morphisms of `C` is a geometric setup if it is multiplicative, the pullbacks of
its morphisms along arbitrary morphisms of `C` exist and are in `E`, and the diagonal of each of its
morphisms is in `E`. -/
class IsGeometricSetup (E : MorphismProperty C) : Prop extends
    E.IsMultiplicative, E.IsStableUnderBaseChange, E.HasPullbacks where
  /-- The diagonal of a morphism of `E` is in `E`. -/
  diagonal_mem ⦃X Y : C⦄ (f : X ⟶ Y) [HasPullback f f] (hf : E f) : E (pullback.diagonal f)

variable {E : MorphismProperty C} {E' : MorphismProperty D} {E'' : MorphismProperty B}

/-- A geometric setup has right cancellation. -/
instance [E.IsGeometricSetup] : E.HasOfPostcompProperty E :=
  hasOfPostcompProperty_iff_forall_diagonal.mpr IsGeometricSetup.diagonal_mem

/-- In the definition of a geometric setup, right cancellation can replace the condition on the
diagonals. -/
theorem IsGeometricSetup.of_hasOfPostcompProperty [E.IsMultiplicative] [E.IsStableUnderBaseChange]
    [E.HasPullbacks] [E.HasOfPostcompProperty E] : E.IsGeometricSetup where
  diagonal_mem _ _ f _ hf := diagonal_mem_of_hasOfPostcompProperty f hf

/-! ### The wide subcategory of a geometric setup -/

section WideSubcategory

/-- Let the pullbacks of the morphisms of a multiplicative class `E` exist and be in `E`. Then `E`
is a geometric setup if and only if its wide subcategory has pullbacks and the inclusion into `C`
preserves them. -/
theorem isGeometricSetup_iff_hasPullbacks_and_preservesLimitsOfShape [E.IsMultiplicative]
    [E.IsStableUnderBaseChange] [E.HasPullbacks] :
    E.IsGeometricSetup ↔ HasPullbacks (WideSubcategory E) ∧
      PreservesLimitsOfShape WalkingCospan (wideSubcategoryInclusion E) := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ⟨fun X Y f _ hf ↦ ?_⟩⟩
  let f' : (⟨X⟩ : WideSubcategory E) ⟶ ⟨Y⟩ := ⟨f, hf⟩
  -- The inclusion sends a morphism of the wide subcategory to its underlying morphism `.hom`.
  have h : IsPullback (pullback.fst f' f').hom (pullback.snd f' f').hom f f :=
    (IsPullback.of_hasPullback f' f').map (wideSubcategoryInclusion E)
  have h₁ : (pullback.diagonal f').hom ≫ (pullback.fst f' f').hom = 𝟙 X :=
    congr(($(pullback.diagonal_fst f')).hom)
  have h₂ : (pullback.diagonal f').hom ≫ (pullback.snd f' f').hom = 𝟙 X :=
    congr(($(pullback.diagonal_snd f')).hom)
  have : pullback.diagonal f = (pullback.diagonal f').hom ≫ h.isoPullback.hom := by
    ext <;> simp [h₁, h₂]
  rw [this, E.cancel_right_of_respectsIso]
  exact (pullback.diagonal f').property

end WideSubcategory

/-! ### Examples and smaller classes -/

/-- The isomorphisms of a category form a geometric setup. -/
instance : (isomorphisms C).IsGeometricSetup :=
  have : (isomorphisms C).HasPullbacks := ⟨fun {_ _ _ f} g (_ : IsIso f) ↦
    hasPullback_of_left_iso f g⟩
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
    ¬ (epimorphisms (Type u₁)).IsGeometricSetup := fun _ ↦ by
  let f : PUnit.{u₁ + 1} ⟶ ULift.{u₁} Bool := ↾fun _ ↦ ⟨true⟩
  let g : ULift.{u₁} Bool ⟶ PUnit.{u₁ + 1} := ↾fun _ ↦ ⟨⟩
  have hg : epimorphisms _ g := (epi_iff_surjective g).mpr fun _ ↦ ⟨⟨true⟩, Subsingleton.elim _ _⟩
  have hfg : epimorphisms _ (f ≫ g) :=
    (epi_iff_surjective _).mpr fun _ ↦ ⟨⟨⟩, Subsingleton.elim _ _⟩
  have hf := (epimorphisms (Type u₁)).of_postcomp (W' := epimorphisms (Type u₁)) f g hg hfg
  obtain ⟨_, hx⟩ := (epi_iff_surjective f).mp hf ⟨false⟩
  simp [f] at hx

/-! ### Morphisms of geometric setups -/

/-- A functor `F : C ⥤ D` is a morphism of geometric setups from `(C, E)` to `(D, E')` if it carries
`E` into `E'` and preserves the pullbacks along the morphisms of `E`. -/
class IsGeometricSetupHom (E : MorphismProperty C) (E' : MorphismProperty D) (F : C ⥤ D) :
    Prop where
  /-- The functor carries `E` into `E'`. -/
  le_inverseImage : E ≤ E'.inverseImage F
  /-- The functor preserves the pullback of a morphism of `E` along an arbitrary morphism. -/
  preservesLimit_cospan ⦃X Y Z : C⦄ (f : X ⟶ Z) (g : Y ⟶ Z) (hf : E f) :
    PreservesLimit (cospan f g) F

namespace IsGeometricSetupHom

/-- A morphism of geometric setups carries a pullback square with one side in `E` to a pullback
square. -/
theorem map_isPullback (E : MorphismProperty C) (E' : MorphismProperty D) (F : C ⥤ D)
    [IsGeometricSetupHom E E' F] {W X Y Z : C} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hf : E f) :
    IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g) :=
  have := preservesLimit_cospan (E' := E') (F := F) f g hf
  h.map F

/-- The identity functor is a morphism of geometric setups from a class to each larger class. -/
theorem id {E₁ E₂ : MorphismProperty C} (h : E₁ ≤ E₂) : IsGeometricSetupHom E₁ E₂ (𝟭 C) where
  le_inverseImage := h
  preservesLimit_cospan _ _ _ _ _ _ := inferInstance

/-- Morphisms of geometric setups compose. -/
theorem comp (E' : MorphismProperty D) (F : C ⥤ D) (G : D ⥤ B) [hF : IsGeometricSetupHom E E' F]
    [hG : IsGeometricSetupHom E' E'' G] : IsGeometricSetupHom E E'' (F ⋙ G) where
  le_inverseImage _ _ f hf := hG.le_inverseImage _ (hF.le_inverseImage f hf)
  preservesLimit_cospan _ _ _ f g hf :=
    have := hF.preservesLimit_cospan f g hf
    have := hG.preservesLimit_cospan (F.map f) (F.map g) (hF.le_inverseImage f hf)
    have : PreservesLimit (cospan f g ⋙ F) G :=
      preservesLimit_of_iso_diagram G (cospanCompIso F f g).symm
    comp_preservesLimit F G

/-- A morphism of geometric setups restricts to a functor between the wide subcategories that
preserves pullbacks, if the inclusion of the source preserves pullbacks and the inclusion of the
target reflects them. For a geometric setup these conditions hold by the instances of
`CategoryTheory.WideSubcategory`. -/
theorem preservesLimitsOfShape_wideSubcategoryMap [E.IsMultiplicative] [E'.IsMultiplicative]
    [PreservesLimitsOfShape WalkingCospan (wideSubcategoryInclusion E)]
    [ReflectsLimitsOfShape WalkingCospan (wideSubcategoryInclusion E')] (F : C ⥤ D)
    [hF : IsGeometricSetupHom E E' F] :
    PreservesLimitsOfShape WalkingCospan (WideSubcategory.map F hF.le_inverseImage) := by
  suffices h : ∀ {X Y Z : WideSubcategory E} (f : X ⟶ Z) (g : Y ⟶ Z),
      PreservesLimit (cospan f g) (WideSubcategory.map F hF.le_inverseImage) from
    ⟨fun {K} ↦ preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm⟩
  intro X Y Z f g
  -- The inclusion sends a morphism of the wide subcategory to its underlying morphism `.hom`.
  have := hF.preservesLimit_cospan ((wideSubcategoryInclusion E).map f)
    ((wideSubcategoryInclusion E).map g) f.property
  have : PreservesLimit (cospan f g ⋙ wideSubcategoryInclusion E) F :=
    preservesLimit_of_iso_diagram F (cospanCompIso (wideSubcategoryInclusion E) f g).symm
  have : PreservesLimit (cospan f g)
      (WideSubcategory.map F hF.le_inverseImage ⋙ wideSubcategoryInclusion E') :=
    preservesLimit_of_natIso _ (WideSubcategory.mapCompInclusion F hF.le_inverseImage).symm
  exact preservesLimit_of_reflects_of_preserves _ (wideSubcategoryInclusion E')

end IsGeometricSetupHom

/-- Every functor is a morphism of geometric setups from the isomorphisms to a class that contains
the isomorphisms. -/
theorem isGeometricSetupHom_isomorphisms [E'.ContainsIdentities] [E'.RespectsIso] (F : C ⥤ D) :
    IsGeometricSetupHom (isomorphisms C) E' F where
  le_inverseImage _ _ f (_ : IsIso f) := E'.of_isIso (F.map f)
  preservesLimit_cospan _ Y _ f g (_ : IsIso f) :=
    have h : IsPullback (g ≫ inv f) (𝟙 Y) f g := .of_vert_isIso ⟨by simp⟩
    h.preservesLimit_cospan_iff.mpr (.of_vert_isIso (h.toCommSq.map F))

/-- A functor is a morphism of geometric setups for the classes of all morphisms if and only if it
preserves pullbacks. -/
theorem isGeometricSetupHom_top_iff (F : C ⥤ D) :
    IsGeometricSetupHom ⊤ ⊤ F ↔ PreservesLimitsOfShape WalkingCospan F :=
  ⟨fun h ↦ ⟨fun {K} ↦
    have := h.preservesLimit_cospan (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr)
      trivial
    preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm⟩,
    fun _ ↦ ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ inferInstance⟩⟩

/-! ### Slices -/

section Slice

variable (E) (S : C)

/-- The functor from the slice over `S` to `C` is a morphism of geometric setups, if `E` has right
cancellation and this functor preserves pullbacks. -/
instance isGeometricSetupHom_overForget [E.HasOfPostcompProperty E]
    [PreservesLimitsOfShape WalkingCospan
      (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S)] :
    IsGeometricSetupHom ⊤ E (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S) where
  le_inverseImage A A' f _ :=
    E.of_postcomp (W' := E) f.left A'.hom A'.prop (by simpa using A.prop)
  preservesLimit_cospan _ _ _ _ _ _ := inferInstance

variable {S} {S' : C} (u : S' ⟶ S) [E.HasPullbacksAlong u] [E.IsStableUnderBaseChangeAlong u]

/-- Let pullbacks of morphisms of `E` along `u : S' ⟶ S` exist and be in `E`, and let the functor
from the slice over `S` to `C` preserve pullbacks. Then base change along `u` is a morphism of
geometric setups from the slice over `S` to the slice over `S'`. A geometric setup satisfies these
conditions for every morphism `u` of `C`. Mathlib's
`CategoryTheory.MorphismProperty.Over.pullbackComp` compares the base change along a composite
with the composite of the base changes. -/
instance isGeometricSetupHom_overPullback [PreservesLimitsOfShape WalkingCospan
      (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S)] :
    IsGeometricSetupHom ⊤ ⊤ (Over.pullback E ⊤ u) := by
  refine (isGeometricSetupHom_top_iff _).mpr ?_
  suffices h : ∀ {X Y Z : E.Over ⊤ S} (f : X ⟶ Z) (g : Y ⟶ Z),
      PreservesLimit (cospan f g) (Over.pullback E ⊤ u) from
    ⟨fun {K} ↦ preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm⟩
  refine fun {X Y Z} f g ↦ ⟨fun {c} hc ↦
    ⟨(PullbackCone.isLimitMapConeEquiv c _).symm (IsPullback.isLimit ?_)⟩⟩
  -- The functors from the slices to `C` send a morphism to its underlying morphism `.left`. The one
  -- over `S` preserves pullbacks, so the given square is a pullback square of `C`.
  have square : IsPullback (PullbackCone.fst c).left (PullbackCone.snd c).left f.left g.left :=
    (IsPullback.of_isLimit hc).map (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S)
  have base (A B : E.Over ⊤ S) (k : A ⟶ B) := (Over.isPullback_pullback_map_left E ⊤ u k).flip
  -- Paste the base change square of `c.snd` with the given square. The result is also the paste
  -- of the base change of the given square with the base change square of `f`.
  have pasted : IsPullback
      (((Over.pullback E ⊤ u).map (PullbackCone.fst c)).left ≫ pullback.fst X.hom u)
      ((Over.pullback E ⊤ u).map (PullbackCone.snd c)).left f.left
      (((Over.pullback E ⊤ u).map g).left ≫ pullback.fst Z.hom u) := by
    simpa only [(base _ _ (PullbackCone.fst c)).w, (base _ _ g).w] using
      (base _ _ (PullbackCone.snd c)).paste_horiz square
  have comm : ((Over.pullback E ⊤ u).map (PullbackCone.fst c)).left ≫
      ((Over.pullback E ⊤ u).map f).left = ((Over.pullback E ⊤ u).map (PullbackCone.snd c)).left ≫
        ((Over.pullback E ⊤ u).map g).left := by
    simp only [← Comma.comp_left, ← Functor.map_comp, PullbackCone.condition c]
  -- Cancel the base change square of `f`. The functor from the slice over `S'` to `C` reflects
  -- pullbacks.
  exact .of_map (Over.forget E ⊤ S' ⋙ CategoryTheory.Over.forget S')
    (by simp only [← Functor.map_comp, PullbackCone.condition c])
    (.of_right pasted comm (base _ _ f))

end Slice

end CategoryTheory.MorphismProperty
