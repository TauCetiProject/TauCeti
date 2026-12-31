/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Invariance for functors on quasicategories under a fixed diagram

A functor out of quasicategories equipped with a diagram of shape `K` preserves underlying
categorical equivalences if it sends underlying trivial fibrations to categorical equivalences.
Indeed, naturally equivalent maps factor through a common map followed by two trivial
fibrations. Apply this to both composites with a quasi-inverse and use two out of six.

This reduction is used for invariance of slices under categorical equivalence
(Lurie, *Higher Topos Theory*, Proposition 1.2.9.3).
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory

namespace SSet.QCat

variable {Y Z : QCat.{u}}

/-- Quasicategories with a chosen diagram of shape `K`. -/
abbrev UnderDiagram (K : SSet.{u}) := StructuredArrow K (ObjectProperty.ι Quasicategory)

namespace UnderDiagram

open StructuredArrow (homMk')

variable {K : SSet.{u}} (p : UnderDiagram K)

private abbrev post (f : p.right ⟶ Y) : UnderDiagram K :=
  StructuredArrow.mk (Y := Y) (p.hom ≫ (ObjectProperty.ι Quasicategory).map f)

variable (T : UnderDiagram K ⥤ QCat.{u})

private lemma map_push_iff {q : UnderDiagram K} (f : p ⟶ q) :
    IsCategoricalEquivalence (T.map f) ↔
      IsCategoricalEquivalence (T.map (homMk' p f.right)) := by
  let e : post p f.right ≅ q := StructuredArrow.isoMk (Iso.refl _) (by
    simp only [post, StructuredArrow.mk_hom_eq_self, Iso.refl_hom]
    exact StructuredArrow.w f)
  have he : homMk' p f.right ≫ e.hom = f := StructuredArrow.hom_ext _ _
    (by simp [e])
  have h := IsCategoricalEquivalence.of_isIso (T.map e.hom)
  conv_lhs => rw [← he, T.map_comp]
  exact ⟨h.of_comp_right, fun hf ↦ hf.comp h⟩

private lemma map_comp_push_iff (f : p.right ⟶ Y) (g : Y ⟶ Z) :
    IsCategoricalEquivalence (T.map (homMk' p f) ≫ T.map (homMk' (post p f) g)) ↔
      IsCategoricalEquivalence (T.map (homMk' p (f ≫ g))) := by
  -- Applying the structured-arrow comparison to the composite handles the transport
  -- between the two parenthesizations of the postcomposed diagram.
  have h := map_push_iff p T (homMk' p f ≫ homMk' (post p f) g)
  rw [T.map_comp] at h
  exact h

variable (hT : ∀ ⦃a b : UnderDiagram K⦄ (f : a ⟶ b),
  (monomorphisms SSet.{u}).rlp f.right.hom → IsCategoricalEquivalence (T.map f))

include hT

private lemma map_push_comp_trivial (f : p.right ⟶ Y) (g : Y ⟶ Z)
    (hg : (monomorphisms SSet.{u}).rlp g.hom) :
    IsCategoricalEquivalence (T.map (homMk' p (f ≫ g))) ↔
      IsCategoricalEquivalence (T.map (homMk' p f)) := by
  rw [← map_comp_push_iff]
  have h := hT (homMk' (post p f) g) hg
  exact ⟨h.of_comp_right, fun hf ↦ hf.comp h⟩

private lemma map_push_iso_iff {f g : p.right ⟶ Y} (e : f ≅ g) :
    IsCategoricalEquivalence (T.map (homMk' p f)) ↔
      IsCategoricalEquivalence (T.map (homMk' p g)) := by
  have := Y.property
  obtain ⟨α, hα, -⟩ := exists_isEquivalence_of_iso e
  obtain ⟨H, hf, hg⟩ := exists_isom_factorization_of_isEquivalence α hα
  rw [Equiv.apply_symm_apply] at hf hg
  let I : QCat.{u} := ⟨(isom Y.obj : SSet), inferInstance⟩
  let t : p.right ⟶ I := ObjectProperty.homMk H
  let ev (i : Fin 2) : I ⟶ Y :=
    ObjectProperty.homMk ((isom Y.obj).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y.obj)
  have he (i : Fin 2) : (monomorphisms SSet.{u}).rlp (ev i).hom := isom.rlp_evalAt i
  -- After extensionality, the full subcategory forgets both homMk wrappers and
  -- composition becomes composition of underlying maps. The resulting equations are
  -- precisely the two endpoint equations for H.
  have hf' : f = t ≫ ev 0 := by ext1; exact hf
  have hg' : g = t ≫ ev 1 := by ext1; exact hg
  rw [hf', hg', map_push_comp_trivial p T hT t _ (he 0),
    map_push_comp_trivial p T hT t _ (he 1)]

private lemma map_push_of_iso_id {f : p.right ⟶ p.right} (e : f ≅ 𝟙 p.right) :
    IsCategoricalEquivalence (T.map (homMk' p f)) := by
  rw [map_push_iso_iff p T hT e]
  apply (map_push_iff p T (𝟙 p)).mp
  rw [T.map_id]
  exact .id _

/-- A construction on quasicategories under a fixed diagram that sends trivial
fibrations to categorical equivalences sends every categorical equivalence to one. -/
theorem isCategoricalEquivalence_map_of_isCategoricalEquivalence {q : UnderDiagram K}
    (f : p ⟶ q)
    (hf : IsCategoricalEquivalence f.right) : IsCategoricalEquivalence (T.map f) := by
  rw [map_push_iff]
  obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).mp hf
  rw [← he]
  have h₁ := (map_comp_push_iff p T e.hom e.inv).mpr
    (map_push_of_iso_id p T hT e.unit.symm)
  have h₂ := (map_comp_push_iff (post p e.hom) T e.inv e.hom).mpr
    (map_push_of_iso_id (post p e.hom) T hT e.counit)
  exact (IsCategoricalEquivalence.of_comp_of_comp h₁ h₂).of_comp_right h₁

omit hT

/-- A functor under a fixed diagram preserving trivial fibrations also preserves
categorical equivalences. -/
theorem isCategoricalEquivalence_map_of_preserves_trivialFibrations
    (preserves : ∀ ⦃a b : UnderDiagram K⦄ (g : a ⟶ b),
      (monomorphisms SSet.{u}).rlp g.right.hom → (monomorphisms SSet.{u}).rlp (T.map g).hom)
    {q : UnderDiagram K} (f : p ⟶ q) (hf : IsCategoricalEquivalence f.right) :
    IsCategoricalEquivalence (T.map f) := by
  apply isCategoricalEquivalence_map_of_isCategoricalEquivalence p T _ f hf
  intro a b g hg
  exact IsCategoricalEquivalence.of_rlp_monomorphisms (preserves g hg)

end UnderDiagram

end SSet.QCat
