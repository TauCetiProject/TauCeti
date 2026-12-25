/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Localization and saturation of weak equivalences

A model category's weak equivalences are saturated in its localized category: a morphism is a
weak equivalence exactly when every localization at the weak equivalences sends it to an
isomorphism. The converse to the inversion property is proved using cofibrant and fibrant
resolutions, the fundamental lemma for bifibrant objects, and Hovey's retract argument for a
homotopy equivalence between bifibrant objects.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 2.2.19.
* M. Hovey, *Model categories*, Proposition 1.2.8 and Theorem 1.2.10 (iv).
-/

public section

open CategoryTheory

universe v v'' u u''

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- If `Y` is cofibrant and `s : Y ⟶ Z` composed with a fibration `p : Z ⟶ Y` is left homotopic
to `𝟙 Y`, then `s` is left homotopic to a genuine section of `p`. -/
private lemma section_of_fibration_of_leftHomotopyRel {Y Z : C} [IsCofibrant Y]
    (s : Y ⟶ Z) (p : Z ⟶ Y) [Fibration p]
    (h : LeftHomotopyRel (s ≫ p) (𝟙 Y)) :
    ∃ q : Y ⟶ Z, LeftHomotopyRel s q ∧ q ≫ p = 𝟙 Y := by
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_good_cylinder
  let _ : P.IsGood := hP
  obtain ⟨q, h', hlift⟩ := h.covering_homotopy p s
  refine ⟨q, h'.leftHomotopyRel, ?_⟩
  calc
    q ≫ p = (P.i₁ ≫ h'.h) ≫ p := by rw [h'.h₁]
    _ = P.i₁ ≫ h.h := by rw [Category.assoc, hlift]
    _ = 𝟙 Y := h.h₁

/-- A map between bifibrant objects with a two-sided left-homotopy inverse is a weak equivalence.
The proof factors the map into a trivial cofibration and a fibration, constructs a strict section
of the fibration by covering homotopy, and expresses the fibration as a retract of a weak
equivalence. -/
private lemma weakEquivalence_of_leftHomotopy_inverse {X Y : C}
    [IsCofibrant X] [IsCofibrant Y] [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (g : Y ⟶ X)
    (hgf : LeftHomotopyRel (f ≫ g) (𝟙 X))
    (hfg : LeftHomotopyRel (g ≫ f) (𝟙 Y)) : WeakEquivalence f := by
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f
  have : Cofibration d.i := by simpa only [cofibration_iff] using d.hi.1
  have : WeakEquivalence d.i := by simpa only [weakEquivalence_iff] using d.hi.2
  have : Fibration d.p := by simpa only [fibration_iff] using d.hp
  have : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
  have : IsFibrant d.Z := isFibrant_of_fibration d.p
  obtain ⟨j, _, hji⟩ := LeftHomotopyClass.whitehead d.i
  have hsec : LeftHomotopyRel ((g ≫ d.i) ≫ d.p) (𝟙 Y) := by
    simpa only [Category.assoc, d.fac] using hfg
  obtain ⟨q, hgq, hqp⟩ := section_of_fibration_of_leftHomotopyRel (g ≫ d.i) d.p hsec
  have hp : LeftHomotopyRel (j ≫ f) d.p := by
    have h := hji.postcomp d.p
    simpa only [Category.assoc, d.fac, Category.id_comp] using h
  have h₁ : LeftHomotopyRel (d.p ≫ q) (d.p ≫ (g ≫ d.i)) := by
    simpa only [Category.assoc] using (hgq.precomp d.p).symm
  have h₂ : LeftHomotopyRel (d.p ≫ (g ≫ d.i)) ((j ≫ f) ≫ (g ≫ d.i)) := by
    simpa only [Category.assoc] using (hp.postcomp (g ≫ d.i)).symm
  have h₃ : LeftHomotopyRel ((j ≫ f) ≫ (g ≫ d.i)) (j ≫ d.i) := by
    have h := (hgf.precomp j).postcomp d.i
    simpa only [Category.assoc, Category.comp_id] using h
  have hpq : LeftHomotopyRel (d.p ≫ q) (𝟙 d.Z) :=
    (h₁.trans h₂).trans (h₃.trans hji)
  have hpq_we : WeakEquivalence (d.p ≫ q) := by
    obtain ⟨P, ⟨h⟩⟩ := hpq
    exact (h.weakEquivalence_iff).2 inferInstance
  let hr : RetractArrow d.p (d.p ≫ q) :=
    { i := Arrow.homMk' (𝟙 d.Z) q
      r := Arrow.homMk' (𝟙 d.Z) d.p (by simp [Category.assoc, hqp])
      retract := by ext <;> simp [hqp] }
  have hp_we : WeakEquivalence d.p := by
    rw [weakEquivalence_iff]
    exact MorphismProperty.of_retract hr hpq_we.mem
  let _ : WeakEquivalence d.p := hp_we
  rw [← d.fac]
  infer_instance

/-- A localization at weak equivalences detects weak equivalences between bifibrant objects. -/
private lemma weakEquivalence_of_isIso_map_of_bifibrant {H : Type u''} [Category.{v''} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] {X Y : C}
    [IsCofibrant X] [IsCofibrant Y] [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [IsIso (L.map f)] : WeakEquivalence f := by
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L Y X (inv (L.map f))
  apply weakEquivalence_of_leftHomotopy_inverse f g
  · apply (LeftHomotopyRel.iff_map_eq L X X).2
    simp [hg]
  · apply (LeftHomotopyRel.iff_map_eq L Y Y).2
    simp [hg]

/-- Cofibrant resolution transfers invertibility to the resolution of any map. -/
private lemma isIso_map_cofibrantResolutionMap {H : Type u''} [Category.{v''} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] {X Y : C}
    (f : X ⟶ Y) [IsIso (L.map f)] :
    IsIso (L.map (CofibrantObject.HoCat.resolutionMap f)) := by
  let f₀ := CofibrantObject.HoCat.resolutionMap f
  let _ : IsIso (L.map (CofibrantObject.HoCat.pResolutionObj X)) :=
    Localization.inverts L (weakEquivalences C) _ (by
      rw [← weakEquivalence_iff]
      infer_instance)
  let _ : IsIso (L.map (CofibrantObject.HoCat.pResolutionObj Y)) :=
    Localization.inverts L (weakEquivalences C) _ (by
      rw [← weakEquivalence_iff]
      infer_instance)
  let _ : IsIso (L.map f₀) := by
    have h : L.map f₀ ≫ L.map (CofibrantObject.HoCat.pResolutionObj Y) =
        L.map (CofibrantObject.HoCat.pResolutionObj X) ≫ L.map f := by
      simpa only [Functor.map_comp, f₀] using
        L.congr_map (CofibrantObject.HoCat.resolutionMap_fac f)
    have : IsIso (L.map f₀ ≫ L.map (CofibrantObject.HoCat.pResolutionObj Y)) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right (L.map f₀)
      (L.map (CofibrantObject.HoCat.pResolutionObj Y))
  infer_instance

/-- Fibrant resolution transfers invertibility to the resolution of any map. -/
private lemma isIso_map_fibrantResolutionMap {H : Type u''} [Category.{v''} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] {X Y : C}
    (f : X ⟶ Y) [IsIso (L.map f)] :
    IsIso (L.map (FibrantObject.HoCat.resolutionMap f)) := by
  let f₁ := FibrantObject.HoCat.resolutionMap f
  let _ : IsIso (L.map (FibrantObject.HoCat.iResolutionObj X)) :=
    Localization.inverts L (weakEquivalences C) _ (by
      rw [← weakEquivalence_iff]
      infer_instance)
  let _ : IsIso (L.map (FibrantObject.HoCat.iResolutionObj Y)) :=
    Localization.inverts L (weakEquivalences C) _ (by
      rw [← weakEquivalence_iff]
      infer_instance)
  let _ : IsIso (L.map f₁) := by
    have h : L.map (FibrantObject.HoCat.iResolutionObj X) ≫ L.map f₁ =
        L.map f ≫ L.map (FibrantObject.HoCat.iResolutionObj Y) := by
      simpa only [Functor.map_comp, f₁] using
        L.congr_map (FibrantObject.HoCat.resolutionMap_fac f)
    have : IsIso (L.map (FibrantObject.HoCat.iResolutionObj X) ≫ L.map f₁) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (L.map (FibrantObject.HoCat.iResolutionObj X)) (L.map f₁)
  infer_instance

/-- For a model category `C`, a category `H`, and a functor `L : C ⥤ H` localizing the weak
equivalences of `C`, an arbitrary morphism `f` is a weak equivalence if and only if `L.map f` is
an isomorphism. No cofibrancy or fibrancy hypothesis on the source or target of `f` is required. -/
theorem weakEquivalence_iff_isIso_map {H : Type u''} [Category.{v''} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso (L.map f) := by
  constructor
  · intro hf
    exact Localization.inverts L (weakEquivalences C) f (by rwa [← weakEquivalence_iff])
  · intro hf
    let _ : IsIso (L.map f) := hf
    let f₀ := CofibrantObject.HoCat.resolutionMap f
    let f₁ := FibrantObject.HoCat.resolutionMap f₀
    let _ : IsIso (L.map f₀) := isIso_map_cofibrantResolutionMap L f
    let _ : IsIso (L.map f₁) := isIso_map_fibrantResolutionMap L f₀
    have hf₁ : WeakEquivalence f₁ := weakEquivalence_of_isIso_map_of_bifibrant L f₁
    exact (CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff f).1
      ((FibrantObject.HoCat.weakEquivalence_resolutionMap_iff f₀).1 hf₁)

end HomotopicalAlgebra
