/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Invariance of slices and coslices under categorical equivalence

Postcomposition with a categorical equivalence induces a categorical equivalence
on the slices and coslices of any fixed diagram. The proof uses the evaluations
from the quasicategory of equivalences, which are trivial fibrations.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory

namespace SSet

namespace QCat

variable {W X Y Z : QCat.{u}}

/-- Two out of six for categorical equivalences, in its middle-map form. -/
lemma IsCategoricalEquivalence.of_comp_of_comp {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    (hfg : IsCategoricalEquivalence (f ≫ g)) (hgh : IsCategoricalEquivalence (g ≫ h)) :
    IsCategoricalEquivalence g := by
  obtain ⟨e₁, h₁⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).mp hfg
  let a := e₁.inv
  have ha : a ≫ (f ≫ g) ≅ 𝟙 Y := Bicategory.whiskerLeftIso _ (eqToIso h₁.symm) ≪≫ e₁.counit
  obtain ⟨e₂, h₂⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).mp hgh
  let b := e₂.inv
  have hb : 𝟙 X ≅ (g ≫ h) ≫ b := e₂.unit ≪≫ Bicategory.whiskerRightIso (eqToIso h₂) _
  have e : (a ≫ f) ≫ g ≅ 𝟙 Y := Bicategory.associator _ _ _ ≪≫ ha
  have d : 𝟙 X ≅ g ≫ h ≫ b := hb ≪≫ Bicategory.associator _ _ _
  have i : a ≫ f ≅ h ≫ b :=
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ d ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e _ ≪≫
        Bicategory.leftUnitor _
  exact (isCategoricalEquivalence_iff_exists_equivalence _).mpr
    ⟨.mkOfAdjointifyCounit (d ≪≫ Bicategory.whiskerLeftIso _ i.symm) e, rfl⟩

/-- Quasicategories with a chosen diagram of shape `K`. -/
abbrev UnderDiagram (K : SSet.{u}) := StructuredArrow K (ObjectProperty.ι Quasicategory)


namespace UnderDiagram

variable {K : SSet.{u}} (p : UnderDiagram K)

/-- The diagram obtained by postcomposing with `f`. -/
abbrev post (f : p.right ⟶ Y) : UnderDiagram K :=
  StructuredArrow.mk (Y := Y) (p.hom ≫ f.hom)

/-- Postcomposition as a morphism of structured arrows. -/
abbrev push (f : p.right ⟶ Y) : p ⟶ post p f :=
  StructuredArrow.homMk f rfl

variable (T : UnderDiagram K ⥤ QCat.{u})

private lemma map_push_iff {q : UnderDiagram K} (f : p ⟶ q) :
    IsCategoricalEquivalence (T.map f) ↔
      IsCategoricalEquivalence (T.map (push p f.right)) := by
  let e : post p f.right ≅ q := StructuredArrow.isoMk (Iso.refl _) (by
    change (p.hom ≫ f.right.hom) ≫ 𝟙 _ = q.hom
    rw [Category.comp_id]; exact StructuredArrow.w f)
  have he : push p f.right ≫ e.hom = f := StructuredArrow.hom_ext _ _
    (show f.right ≫ 𝟙 _ = f.right from Category.comp_id _)
  have h := IsCategoricalEquivalence.of_isIso (T.map e.hom)
  conv_lhs => rw [← he, T.map_comp]
  exact ⟨h.of_comp_right, fun hf ↦ hf.comp h⟩

private lemma map_comp_push_iff (f : p.right ⟶ Y) (g : Y ⟶ Z) :
    IsCategoricalEquivalence (T.map (push p f) ≫ T.map (push (post p f) g)) ↔
      IsCategoricalEquivalence (T.map (push p (f ≫ g))) := by
  erw [← T.map_comp]
  exact map_push_iff p T _

variable (hT : ∀ ⦃a b : UnderDiagram K⦄ (f : a ⟶ b),
  (monomorphisms SSet.{u}).rlp f.right.hom → IsCategoricalEquivalence (T.map f))

include hT

private lemma map_push_comp_trivial (f : p.right ⟶ Y) (g : Y ⟶ Z)
    (hg : (monomorphisms SSet.{u}).rlp g.hom) :
    IsCategoricalEquivalence (T.map (push p (f ≫ g))) ↔
      IsCategoricalEquivalence (T.map (push p f)) := by
  rw [← map_comp_push_iff]
  have h := hT (push (post p f) g) hg
  exact ⟨h.of_comp_right, fun hf ↦ hf.comp h⟩

private lemma map_push_iso_iff {f g : p.right ⟶ Y} (e : f ≅ g) :
    IsCategoricalEquivalence (T.map (push p f)) ↔
      IsCategoricalEquivalence (T.map (push p g)) := by
  have := Y.property
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  obtain ⟨H, hf, hg⟩ := exists_isom_factorization_of_isEquivalence α hα
  rw [Equiv.apply_symm_apply] at hf hg
  let I : QCat.{u} := ⟨(isom Y.obj : SSet), inferInstance⟩
  let t : p.right ⟶ I := ObjectProperty.homMk H
  let ev (i : Fin 2) : I ⟶ Y :=
    ObjectProperty.homMk ((isom Y.obj).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y.obj)
  have he (i : Fin 2) : (monomorphisms SSet.{u}).rlp (ev i).hom := isom.rlp_evalAt i
  have hf' : f = t ≫ ev 0 := by ext1; exact hf
  have hg' : g = t ≫ ev 1 := by ext1; exact hg
  rw [hf', hg', map_push_comp_trivial p T hT t _ (he 0),
    map_push_comp_trivial p T hT t _ (he 1)]

private lemma map_push_of_iso_id {f : p.right ⟶ p.right} (e : f ≅ 𝟙 p.right) :
    IsCategoricalEquivalence (T.map (push p f)) := by
  rw [map_push_iso_iff p T hT e]
  apply (map_push_iff p T (𝟙 p)).mp
  rw [T.map_id]
  exact .id _

/-- A construction on quasicategories under a fixed diagram that sends trivial
fibrations to categorical equivalences sends every categorical equivalence to one. -/
theorem map_of_isCategoricalEquivalence {q : UnderDiagram K} (f : p ⟶ q)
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

end UnderDiagram

end QCat

open QCat

variable {K : SSet.{u}}

namespace slice

/-- Slices are covariant in the ambient quasicategory under a fixed diagram. -/
noncomputable def underDiagramFunctor (K : SSet.{u}) : UnderDiagram K ⥤ QCat.{u} where
  obj p := ⟨slice p.hom, by
    have : Quasicategory ((ObjectProperty.ι Quasicategory).obj p.right) := p.right.property
    exact quasicategory _⟩
  map {p q} f := ObjectProperty.homMk
    (map (𝟙 K) f.right.hom (by rw [Category.id_comp]; exact StructuredArrow.w f))
  map_id p := by
    ext1
    exact map_id _
  map_comp f g := by
    ext1
    dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    symm
    rw [map_comp]
    simp

/-- Postcomposition with a trivial fibration induces a trivial fibration of slices,
for arbitrary simplicial sets and any fixed diagram shape. -/
lemma rlp_postcomp {X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y)
    (hf : (monomorphisms SSet.{u}).rlp f) {q : K ⟶ Y} (h : 𝟙 K ≫ p ≫ f = q) :
    (monomorphisms SSet.{u}).rlp
      (map (𝟙 K) f h : slice p ⟶ slice q) := by
  rw [Category.id_comp] at h
  subst q
  intro A B i hi
  have : Mono i := hi
  exact (forall_hasLiftingProperty_map_id_iff i f).mpr
    (hf _ (monomorphisms.infer_property _)) p

/-- Postcomposition by a categorical equivalence of quasicategories induces
a categorical equivalence on slices over every fixed diagram. -/
theorem isCategoricalEquivalence_postcomp {X Y : QCat.{u}} (p : K ⟶ X.obj) (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence
      (X := ⟨slice p, by have := X.property; infer_instance⟩)
      (Y := ⟨slice (p ≫ f.hom), by have := Y.property; infer_instance⟩)
      (ObjectProperty.homMk (map (𝟙 K) f.hom (Category.id_comp _))) := by
  let a : UnderDiagram K := StructuredArrow.mk (Y := X) p
  refine UnderDiagram.map_of_isCategoricalEquivalence a (underDiagramFunctor K) ?_
    (UnderDiagram.push a f) hf
  intro u v g hg
  apply IsCategoricalEquivalence.of_rlp_monomorphisms
  change (monomorphisms SSet.{_}).rlp
    (map (𝟙 K) g.right.hom (p := u.hom) (q := v.hom)
      (by rw [Category.id_comp]; exact StructuredArrow.w g))
  exact rlp_postcomp _ _ hg _

end slice
namespace coslice

/-- Coslices are covariant in the ambient quasicategory under a fixed diagram. -/
noncomputable def underDiagramFunctor (K : SSet.{u}) : UnderDiagram K ⥤ QCat.{u} where
  obj p := ⟨coslice p.hom, by
    have : Quasicategory ((ObjectProperty.ι Quasicategory).obj p.right) := p.right.property
    exact quasicategory _⟩
  map {p q} f := ObjectProperty.homMk
    (map (𝟙 K) f.right.hom (by rw [Category.id_comp]; exact StructuredArrow.w f))
  map_id p := by
    ext1
    exact map_id _
  map_comp f g := by
    ext1
    dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    symm
    rw [map_comp]
    simp

/-- Postcomposition with a trivial fibration induces a trivial fibration of coslices,
for arbitrary simplicial sets and any fixed diagram shape. -/
lemma rlp_postcomp {X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y)
    (hf : (monomorphisms SSet.{u}).rlp f) {q : K ⟶ Y} (h : 𝟙 K ≫ p ≫ f = q) :
    (monomorphisms SSet.{u}).rlp
      (map (𝟙 K) f h : coslice p ⟶ coslice q) := by
  rw [Category.id_comp] at h
  subst q
  intro A B i hi
  have : Mono i := hi
  exact (forall_hasLiftingProperty_map_id_iff i f).mpr
    (hf _ (monomorphisms.infer_property _)) p

/-- Postcomposition by a categorical equivalence of quasicategories induces
a categorical equivalence on coslices over every fixed diagram. -/
theorem isCategoricalEquivalence_postcomp {X Y : QCat.{u}} (p : K ⟶ X.obj) (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence
      (X := ⟨coslice p, by have := X.property; infer_instance⟩)
      (Y := ⟨coslice (p ≫ f.hom), by have := Y.property; infer_instance⟩)
      (ObjectProperty.homMk (map (𝟙 K) f.hom (Category.id_comp _))) := by
  let a : UnderDiagram K := StructuredArrow.mk (Y := X) p
  refine UnderDiagram.map_of_isCategoricalEquivalence a (underDiagramFunctor K) ?_
    (UnderDiagram.push a f) hf
  intro u v g hg
  apply IsCategoricalEquivalence.of_rlp_monomorphisms
  change (monomorphisms SSet.{_}).rlp
    (map (𝟙 K) g.right.hom (p := u.hom) (q := v.hom)
      (by rw [Category.id_comp]; exact StructuredArrow.w g))
  exact rlp_postcomp _ _ hg _

end coslice

end SSet
