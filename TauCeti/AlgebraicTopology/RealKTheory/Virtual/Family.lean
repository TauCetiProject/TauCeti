/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Pair
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# Orthogonal families of pairs

The family category is the full subcategory of the product on tuples which
are pairwise orthogonal in each of the two gradings. The topology on morphisms
is the product topology.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TauCeti.RealKTheory.Virtual

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An orthogonal family of pairs in the common ambient space. -/
structure Fam (n : ℕ) where
  /-- The pairs indexed by the non-basepoint labels. -/
  x : Fin n → Pair E
  /-- In each grading the individual summands are mutually orthogonal. -/
  ortho : ∀ i j, i ≠ j → (x i).p * (x j).p = 0 ∧ (x i).q * (x j).q = 0

variable (n : ℕ)

instance : Category.{0} (Fam E n) where
  Hom X Y := ∀ i, X.x i ⟶ Y.x i
  id X i := 𝟙 (X.x i)
  comp f g i := f i ≫ g i
  id_comp _ := funext fun _ ↦ Category.id_comp _
  comp_id _ := funext fun _ ↦ Category.comp_id _
  assoc _ _ _ := funext fun _ ↦ Category.assoc _ _ _

instance (X Y : Fam E n) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace (∀ i, X.x i ⟶ Y.x i))

instance (X Y : Fin n → Pair E) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace (∀ i, X i ⟶ Y i))

/-- The full inclusion which forgets the orthogonality condition. -/
def forgetFam : Fam E n ⥤ (Fin n → Pair E) where
  obj := Fam.x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forgetFam E n).Full where
  map_surjective f := ⟨f, rfl⟩

instance : (forgetFam E n).Faithful where
  map_injective h := h

lemma forgetFam_continuous (X Y : Fam E n) :
    Continuous fun f : X ⟶ Y ↦ (forgetFam E n).map f :=
  continuous_id

lemma forgetFam_preimage_continuous (X Y : Fam E n) :
    Continuous fun f : (forgetFam E n).obj X ⟶ (forgetFam E n).obj Y ↦
      (forgetFam E n).preimage f := by
  have h (f : (forgetFam E n).obj X ⟶ (forgetFam E n).obj Y) :
      (forgetFam E n).preimage f = (show X ⟶ Y from f) :=
    (forgetFam E n).map_preimage f
  simp only [h]
  exact continuous_id

/-- At one label the orthogonality requirement is vacuous. -/
def evalOne : Fam E 1 ⥤ Pair E where
  obj X := X.x 0
  map f := f 0
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (evalOne E).Full where
  map_surjective {X Y} f := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · exact (Subsingleton.elim (0 : Fin 1) i) ▸ (show X.x 0 ⟶ Y.x 0 from f)
    · rfl

instance : (evalOne E).Faithful where
  map_injective {X Y} f g h := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact h

instance : (evalOne E).EssSurj where
  mem_essImage X :=
    ⟨⟨fun _ ↦ X, fun i j h ↦ False.elim (h (Subsingleton.elim i j))⟩, ⟨Iso.refl X⟩⟩

instance : (evalOne E).IsEquivalence where

lemma evalOne_continuous (X Y : Fam E 1) :
    Continuous fun f : X ⟶ Y ↦ (evalOne E).map f :=
  continuous_apply (A := fun i ↦ X.x i ⟶ Y.x i) 0

lemma evalOne_preimage_continuous (X Y : Fam E 1) :
    Continuous fun f : (evalOne E).obj X ⟶ (evalOne E).obj Y ↦ (evalOne E).preimage f := by
  apply continuous_pi
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  change Continuous fun f : (evalOne E).obj X ⟶ (evalOne E).obj Y ↦
    (evalOne E).map ((evalOne E).preimage f)
  simp only [Functor.map_preimage]
  exact continuous_id

end TauCeti.RealKTheory.Virtual

end

end
