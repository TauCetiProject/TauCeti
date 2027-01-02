/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramVertices

/-!
# Reindexing relative diagram anima

Precomposition in the indexing shape changes both the boundary diagram
and the vertex condition. Compatible isomorphisms of shapes induce an
isomorphism of the corresponding anima, with a strict formula on families.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.diagramAnima

variable {A B X Y C K : SSet.{u}} {i : A ⟶ X} {j : B ⟶ Y} {a : A ⟶ C} {b : B ⟶ C}
  {P : (X ⟶ C) → Prop} {Q : (Y ⟶ C) → Prop}

lemma IsFamily.reindex {s : X ⊗ K ⟶ C} (h : IsFamily i a P s)
    (d : Y ⟶ X) (e : B ⟶ A) (w : j ≫ d = e ≫ i) (u : e ≫ a = b)
    (hP : ∀ f, P f → Q (d ≫ f)) : IsFamily j b Q (d ▷ K ≫ s) where
  fixed := by
    rw [← comp_whiskerRight_assoc, w, comp_whiskerRight_assoc, h.fixed, whiskerRight_fst_assoc,
      u]
  objects k := by
    have hk := hP _ (h.objects k)
    rw [comp_lift_assoc, Category.comp_id, comp_const] at hk
    rw [lift_whiskerRight_assoc, Category.id_comp]
    exact hk
  invertible y k := by
    have h' : d.app _ ((const y).app _ k) = (const (d.app _ y)).app _ k :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp (X := K) y d) _) k
    change (Edge.mk' (s.app _ (d.app _ ((const y).app _ k), k))).IsEquivalence
    rw [h']
    exact h.invertible _ _

variable [Quasicategory C]

/-- Change the index simplicial set and its prescribed boundary. -/
noncomputable def reindex (d : Y ⟶ X) (e : B ⟶ A) (w : j ≫ d = e ≫ i) (u : e ≫ a = b)
    (hP : ∀ f, P f → Q (d ≫ f)) : diagramAnima i a P ⟶ diagramAnima j b Q :=
  (homEquiv j b Q).symm ⟨_, (homEquiv i a P (𝟙 _)).property.reindex d e w u hP⟩

lemma homEquiv_reindex (d : Y ⟶ X) (e : B ⟶ A) (w : j ≫ d = e ≫ i) (u : e ≫ a = b)
    (hP : ∀ f, P f → Q (d ≫ f)) (g : K ⟶ diagramAnima i a P) :
    (homEquiv j b Q (g ≫ reindex d e w u hP)).val = d ▷ K ≫ (homEquiv i a P g).val := by
  rw [homEquiv_comp, reindex, Equiv.apply_symm_apply]
  change Y ◁ g ≫ d ▷ _ ≫ _ = _
  rw [whisker_exchange_assoc, ← homEquiv_comp, Category.comp_id]

lemma obj₀Equiv_reindex (d : Y ⟶ X) (e : B ⟶ A) (w : j ≫ d = e ≫ i) (u : e ≫ a = b)
    (hP : ∀ f, P f → Q (d ≫ f)) (z : (diagramAnima i a P) _⦋0⦌) :
    (obj₀Equiv j b Q ((reindex d e w u hP).app _ z)).val = d ≫ (obj₀Equiv i a P z).val := by
  rw [obj₀Equiv_app, ← Category.id_comp (reindex _ _ _ _ _), homEquiv_reindex,
    lift_whiskerRight_assoc, Category.id_comp]
  have hz := obj₀Equiv_app i a P (𝟙 _) z
  rw [NatTrans.id_app, ConcreteCategory.id_apply] at hz
  rw [hz, comp_lift_assoc, Category.comp_id, comp_const]

/-- Compatible isomorphisms of shapes and boundaries induce isomorphic diagram anima. -/
noncomputable def reindexIso (d : Y ≅ X) (e : B ≅ A) (w : j ≫ d.hom = e.hom ≫ i)
    (u : e.hom ≫ a = b) (hP : ∀ f, P f ↔ Q (d.hom ≫ f)) :
    diagramAnima i a P ≅ diagramAnima j b Q where
  hom := reindex d.hom e.hom w u (fun f ↦ (hP f).mp)
  inv := reindex d.inv e.inv (by
    rw [← cancel_epi e.hom, ← Category.assoc, Iso.hom_inv_id_assoc,
      ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (by rw [← u, Iso.inv_hom_id_assoc])
    (fun f hf ↦ (hP _).mpr (by rwa [Iso.hom_inv_id_assoc]))
  hom_inv_id := by
    apply (homEquiv _ _ _).injective
    apply Subtype.ext
    rw [homEquiv_reindex, ← Category.id_comp (reindex _ _ _ _ _), homEquiv_reindex,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  inv_hom_id := by
    apply (homEquiv _ _ _).injective
    apply Subtype.ext
    rw [homEquiv_reindex, ← Category.id_comp (reindex _ _ _ _ _), homEquiv_reindex,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

end SSet.diagramAnima
