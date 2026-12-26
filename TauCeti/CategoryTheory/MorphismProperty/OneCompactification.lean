/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.TriangularCompactification

/-!
# Triangular compactifications of one arrow

For a chain of length one the only new entry is the intermediate object of a
factorization. Evaluation at this entry gives an equivalence with the ordinary
category of compactifications, without any hypotheses on the two classes.
-/

@[expose] public section

universe u v

namespace CategoryTheory.MorphismProperty.triangularCompactification

open ComposableArrows CompactificationRow

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C) {X Y : C} (f : X ⟶ Y)

/-- Evaluate a one-arrow triangle at its unique off-diagonal entry. -/
def evalOne : (initial (mk₁ f)).Step E₂ E₁ ⥤ MapFactorizationData E₂ E₁ f where
  obj A := ⟨A.data.Z.obj ⟨0⟩, A.data.i.app ⟨0⟩, A.data.p.app ⟨0⟩,
    NatTrans.congr_app A.data.fac ⟨0⟩, A.data.hi ⟨0⟩, A.data.hp ⟨0⟩⟩
  map g := ⟨⟨g.mid.app ⟨0⟩, (NatTrans.congr_app g.i_mid ⟨0⟩).trans (Category.id_comp _),
    (NatTrans.congr_app g.mid_p ⟨0⟩).trans (Category.comp_id _)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map of factorizations uniquely determines a map of triangles. -/
def fullyFaithfulEvalOne : (evalOne E₂ E₁ f).FullyFaithful where
  preimage {A B} g := by
    refine ⟨Discrete.eqToHom (Subsingleton.elim _ _), Discrete.natTrans fun i ↦ ?_,
      NatTrans.ext (funext fun i ↦ ?_), NatTrans.ext (funext fun i ↦ ?_)⟩
    all_goals obtain rfl : i = ⟨0⟩ := Subsingleton.elim (α := Discrete (Fin 1)) _ _
    · exact g.hom.h
    · exact g.hom.ι_h.trans (Category.id_comp _).symm
    · exact g.hom.h_π.trans (Category.comp_id _).symm
  map_preimage _ := rfl
  preimage_map g := by
    apply RelativeCompactification.Hom.ext
    · exact Discrete.hom_eq
    · ext i
      obtain rfl : i = ⟨0⟩ := Subsingleton.elim (α := Discrete (Fin 1)) _ _
      rfl

/-- Place a factorization at the unique off-diagonal position. -/
def ofFactorization : MapFactorizationData E₂ E₁ f ⥤ (initial (mk₁ f)).Step E₂ E₁ where
  obj A := by
    refine ⟨⟨PUnit.unit⟩, Discrete.functor (fun _ ↦ A.Z), Discrete.natTrans fun i ↦ ?_,
      Discrete.natTrans fun i ↦ ?_, NatTrans.ext (funext fun i ↦ ?_), fun i ↦ ?_, fun i ↦ ?_⟩
    all_goals obtain rfl : i = ⟨0⟩ := Subsingleton.elim (α := Discrete (Fin 1)) _ _
    · exact A.i
    · exact A.p
    · exact A.fac
    · exact A.hi
    · exact A.hp
  map g := by
    refine (fullyFaithfulEvalOne E₂ E₁ f).preimage ?_
    exact g
  map_id _ := (fullyFaithfulEvalOne E₂ E₁ f).preimage_id
  map_comp _ _ := by
    apply (fullyFaithfulEvalOne E₂ E₁ f).map_injective
    rfl

/-- Triangular compactifications of one arrow are equivalent to its factorizations. -/
def oneEquivalence :
    triangularCompactification E₂ E₁ (mk₁ f) ≌ MapFactorizationData E₂ E₁ f :=
  Equivalence.mk (evalOne E₂ E₁ f) (ofFactorization E₂ E₁ f)
    (NatIso.ofComponents (fun _ ↦ (fullyFaithfulEvalOne E₂ E₁ f).preimageIso (Iso.refl _))
      (by
        intro A B g
        apply (fullyFaithfulEvalOne E₂ E₁ f).map_injective
        change (evalOne E₂ E₁ f).map g ≫ 𝟙 _ = 𝟙 _ ≫ (evalOne E₂ E₁ f).map g
        rw [Category.id_comp, Category.comp_id]))
    (by exact Iso.refl _)

end CategoryTheory.MorphismProperty.triangularCompactification
