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
* `CategoryTheory.MorphismProperty.isGeometricSetup_top_iff`: all morphisms form a geometric setup
  exactly when `C` has pullbacks.
* `CategoryTheory.MorphismProperty.IsGeometricSetup.of_le`: a smaller class with the same closure
  properties is a geometric setup.
* `CategoryTheory.MorphismProperty.IsGeometricSetup.inf`: the intersection of a geometric setup with
  a multiplicative class that is stable under base change and contains the diagonals of its
  morphisms is a geometric setup.
* `CategoryTheory.MorphismProperty.isGeometricSetup_top_over`: in the slice of the wide subcategory
  of `E` over `S`, all morphisms form a geometric setup.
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
  diagonal_mem := hasOfPostcompProperty_iff_forall_diagonal.mp ‹_›

/-! ### The wide subcategory of a geometric setup -/

section WideSubcategory

/-- In a geometric setup, each cospan of the wide subcategory has a pullback square which is also a
pullback square of `C`. -/
theorem IsGeometricSetup.exists_isPullback [E.IsGeometricSetup] {X Y Z : WideSubcategory E}
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (W : WideSubcategory E) (fst : W ⟶ X) (snd : W ⟶ Y), IsPullback fst snd f g ∧
      IsPullback fst.hom snd.hom f.hom g.hom := by
  have := E.hasPullback g.hom f.property
  have h := IsPullback.of_hasPullback f.hom g.hom
  let fst : (⟨pullback f.hom g.hom⟩ : WideSubcategory E) ⟶ X :=
    ⟨pullback.fst f.hom g.hom, E.pullback_fst _ _ g.property⟩
  let snd : (⟨pullback f.hom g.hom⟩ : WideSubcategory E) ⟶ Y :=
    ⟨pullback.snd f.hom g.hom, E.pullback_snd _ _ f.property⟩
  exact ⟨_, fst, snd, WideSubcategory.isPullback_of_isPullback_hom h, h⟩

/-- The wide subcategory of a geometric setup has pullbacks. -/
instance [E.IsGeometricSetup] : HasPullbacks (WideSubcategory E) :=
  have {X Y Z : WideSubcategory E} {f : X ⟶ Z} {g : Y ⟶ Z} : HasLimit (cospan f g) :=
    have ⟨_, _, _, h, _⟩ := IsGeometricSetup.exists_isPullback f g
    h.hasPullback
  hasPullbacks_of_hasLimit_cospan _

/-- The inclusion of the wide subcategory of a geometric setup preserves pullbacks. -/
instance [E.IsGeometricSetup] :
    PreservesLimitsOfShape WalkingCospan (wideSubcategoryInclusion E) :=
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ ↦
    IsGeometricSetup.exists_isPullback f g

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

/-- All morphisms of a category form a geometric setup if and only if the category has
pullbacks. -/
theorem isGeometricSetup_top_iff : (⊤ : MorphismProperty C).IsGeometricSetup ↔ HasPullbacks C :=
  ⟨fun _ ↦
    have {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} : HasLimit (cospan f g) :=
      have hf : (⊤ : MorphismProperty C) f := trivial
      (⊤ : MorphismProperty C).hasPullback g hf
    hasPullbacks_of_hasLimit_cospan C, fun _ ↦ .of_hasOfPostcompProperty⟩

/-- Let `E` be a geometric setup. A smaller class is a geometric setup if it is multiplicative,
stable under base change, and contains the diagonals of its morphisms. -/
theorem IsGeometricSetup.of_le {E₀ : MorphismProperty C} [E.IsGeometricSetup] [E₀.IsMultiplicative]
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
  .inf fun X _ f _ hf ↦
    E₀.of_postcomp (W' := E₀) _ _ (E₀.pullback_fst f f hf) (by simpa using E₀.id_mem X)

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
preserves pullbacks. -/
theorem preservesLimitsOfShape_wideSubcategoryMap [E.IsGeometricSetup] [E'.IsMultiplicative]
    [E'.HasOfPostcompProperty E'] (F : C ⥤ D) [hF : IsGeometricSetupHom E E' F] :
    PreservesLimitsOfShape WalkingCospan (WideSubcategory.map F hF.le_inverseImage) :=
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ ↦
    have ⟨W, fst, snd, h, h'⟩ := IsGeometricSetup.exists_isPullback f g
    ⟨W, fst, snd, h, WideSubcategory.isPullback_of_isPullback_hom
      (map_isPullback E E' F h' f.property)⟩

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

variable (E) [E.IsGeometricSetup] (S : C)

/-- For a geometric setup `E`, the category `E.Over ⊤ S` has pullbacks. The category `C` need not
have pullbacks. -/
instance : HasPullbacks (E.Over ⊤ S) :=
  Adjunction.hasLimitsOfShape_of_equivalence
    (WideSubcategory.overEquivalence (P := E) ⟨S⟩).functor

/-- For a geometric setup `E`, the functor from `E.Over ⊤ S` to `C` preserves pullbacks. -/
instance : PreservesLimitsOfShape WalkingCospan
    (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S) :=
  preservesLimitsOfShape_of_natIso
    (WideSubcategory.overEquivalenceFunctorCompForget (P := E) ⟨S⟩)

/-- For a geometric setup `E`, the functor from `E.Over ⊤ S` to `C` reflects pullbacks. -/
instance : ReflectsLimitsOfShape WalkingCospan
    (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S) :=
  reflectsLimitsOfShape_of_natIso
    (WideSubcategory.overEquivalenceFunctorCompForget (P := E) ⟨S⟩)

/-- Let `E` be a geometric setup. All morphisms of the slice over `S` of the wide subcategory of `E`
form a geometric setup. By `CategoryTheory.WideSubcategory.overEquivalence`, this slice is
`E.Over ⊤ S`. -/
instance isGeometricSetup_top_over : (⊤ : MorphismProperty (E.Over ⊤ S)).IsGeometricSetup :=
  isGeometricSetup_top_iff.mpr inferInstance

/-- The functor from the slice over `S` to `C` is a morphism of geometric setups. -/
instance isGeometricSetupHom_overForget :
    IsGeometricSetupHom ⊤ E (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S) where
  le_inverseImage A A' f _ :=
    E.of_postcomp (W' := E) f.left A'.hom A'.prop (by simpa using A.prop)
  preservesLimit_cospan _ _ _ _ _ _ := inferInstance

variable {S} {S' : C} (u : S' ⟶ S)

/-- Let `E` be a geometric setup on `C`. Base change along any morphism `u : S' ⟶ S` of `C` is a
morphism of geometric setups from the slice over `S` to the slice over `S'`. Mathlib's
`CategoryTheory.MorphismProperty.Over.pullbackComp` compares the base change along a composite
with the composite of the base changes. -/
instance isGeometricSetupHom_overPullback : IsGeometricSetupHom ⊤ ⊤ (Over.pullback E ⊤ u) := by
  refine (isGeometricSetupHom_top_iff _).mpr
    (preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun X Y Z f g _ ↦
      ⟨_, _, _, .of_hasPullback f g, ?_⟩)
  -- The functors from the slices to `C` send a morphism to its underlying morphism `.left`. The one
  -- over `S` preserves pullbacks, so the given square is a pullback square of `C`.
  have square : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Over.forget E ⊤ S ⋙ CategoryTheory.Over.forget S)
  have base (A B : E.Over ⊤ S) (k : A ⟶ B) := (Over.isPullback_pullback_map_left E ⊤ u k).flip
  -- Paste the base change square of `pullback.snd f g` with the given square. The result is also
  -- the paste of the base change of the given square with the base change square of `f`.
  have pasted : IsPullback
      (((Over.pullback E ⊤ u).map (pullback.fst f g)).left ≫ pullback.fst X.hom u)
      ((Over.pullback E ⊤ u).map (pullback.snd f g)).left f.left
      (((Over.pullback E ⊤ u).map g).left ≫ pullback.fst Z.hom u) := by
    simpa only [(base _ _ (pullback.fst f g)).w, (base _ _ g).w] using
      (base _ _ (pullback.snd f g)).paste_horiz square
  have comm : ((Over.pullback E ⊤ u).map (pullback.fst f g)).left ≫
      ((Over.pullback E ⊤ u).map f).left = ((Over.pullback E ⊤ u).map (pullback.snd f g)).left ≫
        ((Over.pullback E ⊤ u).map g).left := by
    simp only [← Comma.comp_left, ← Functor.map_comp, pullback.condition]
  -- Cancel the base change square of `f`. The functor from the slice over `S'` to `C` reflects
  -- pullbacks.
  exact .of_map (Over.forget E ⊤ S' ⋙ CategoryTheory.Over.forget S')
    (by simp only [← Functor.map_comp, pullback.condition])
    (.of_right pasted comm (base _ _ f))

end Slice

end CategoryTheory.MorphismProperty
