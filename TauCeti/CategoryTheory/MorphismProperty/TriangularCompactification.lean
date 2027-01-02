/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.MorphismProperty.CompactificationRow
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import TauCeti.CategoryTheory.MorphismProperty.DiscreteFactorization

/-!
# The category of triangular compactifications

For a chain of length `n`, factor its `n` consecutive arrows. Then factor the
`n - 1` arrows between the resulting middle objects. Repetition gives an upper
triangle of commuting squares, with the original chain on the diagonal.
Morphisms compare the choices at every position and fix the diagonal.

Each layer preserves cofilteredness of the indexing category. This proves
cofilteredness for a chain of any length, using only admissibility of the
second class and existence of factorizations.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.21.
-/

@[expose] public section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C) {n : ℕ}

namespace CompactificationRow

/-- The indexing category obtained by adjoining all the remaining rows. -/
def compactifications : {k : ℕ} → CompactificationRow C k → Cat.{max u v, max u v}
  | 0, R => Cat.of R.Index
  | _ + 1, R => compactifications (R.nextRow E₂ E₁)

/-- The projection of a completed triangle to the original index. -/
def projection : {k : ℕ} → (R : CompactificationRow C k) →
    R.compactifications E₂ E₁ ⥤ R.Index
  | 0, _ => 𝟭 _
  | _ + 1, R => projection (R.nextRow E₂ E₁) ⋙ R.forget E₂ E₁

/-- The last two legs of a new square have the same composite as the first two. -/
lemma square_commutes (R : CompactificationRow C (n + 2)) (i : Fin (n + 1)) :
    let S := R.nextRow E₂ E₁
    S.horizontal E₂ E₁ i ≫ S.vertical E₂ E₁ i =
      Functor.whiskerLeft (S.forget E₂ E₁)
        (R.vertical E₂ E₁ i.castSucc ≫ R.horizontal E₂ E₁ i.succ) :=
  (R.nextRow E₂ E₁).horizontal_vertical E₂ E₁ i

/-- Condition on the maps of a row used to recognize vertical comparisons. -/
def MapsTo (E : MorphismProperty C) (R : CompactificationRow C n) : Prop :=
  ∀ ⦃a b : R.Index⦄ (f : a ⟶ b) (i : Fin (n + 1)), E ((R.obj i).map f)

lemma initial_mapsTo [E₁.ContainsIdentities] (F : ComposableArrows C n) :
    (initial F).MapsTo E₁ :=
  fun _ _ _ _ ↦ E₁.id_mem _

variable {E₂ E₁} (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z),
    E₁ p → (E₁ (q ≫ p) ↔ E₁ q))

include h₁

/-- If comparisons on the previous row are vertical, all comparisons between
new choices are vertical as well. -/
lemma MapsTo.nextRow (E₂ : MorphismProperty C) {R : CompactificationRow C (n + 1)}
    (hR : R.MapsTo E₁) : (R.nextRow E₂ E₁).MapsTo E₁ := by
  intro a b f i
  change R.Step E₂ E₁ at a b
  change a ⟶ b at f
  exact RelativeCompactification.Hom.mid_mem
    (fun _ _ _ ↦ functorCategory_cancel _ h₁) f
    (fun j ↦ hR f.base j.as.succ) (Discrete.mk i)

variable [HasPullbacks C] [E₁.IsStableUnderBaseChange]
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include hfac

/-- Adjoining a row of compactifications preserves cofilteredness. -/
theorem isCofiltered_step (R : CompactificationRow C (n + 1)) [IsCofiltered R.Index] :
    IsCofiltered (R.Step E₂ E₁) := by
  exact RelativeCompactification.isCofiltered
    (fun _ _ _ ↦ functorCategory_cancel _ h₁) (fun _ _ ↦ exists_factorization_discrete _ hfac)
    R.arrows

/-- The category obtained after all remaining steps is cofiltered whenever
the initial indexing category is. -/
theorem isCofiltered_compactifications (R : CompactificationRow C n) [IsCofiltered R.Index] :
    IsCofiltered (R.compactifications E₂ E₁) := by
  induction n with
  | zero => exact inferInstanceAs (IsCofiltered R.Index)
  | succ n ih =>
    have : IsCofiltered (R.nextRow E₂ E₁).Index := isCofiltered_step h₁ hfac R
    exact ih (R.nextRow E₂ E₁)

end CompactificationRow

/-- The category of triangular compactifications of a prescribed chain. -/
def triangularCompactification (F : ComposableArrows C n) : Cat.{max u v, max u v} :=
  (CompactificationRow.initial F).compactifications E₂ E₁

variable {E₂ E₁} [HasPullbacks C] [E₁.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ hfac in
/-- The category of triangular compactifications of any finite chain is cofiltered. -/
theorem isCofiltered_triangularCompactification (F : ComposableArrows C n) :
    IsCofiltered (triangularCompactification E₂ E₁ F) := by
  have : IsCofiltered (CompactificationRow.initial F).Index := by
    change IsCofiltered (Discrete (PUnit.{max u v + 1}))
    infer_instance
  exact CompactificationRow.isCofiltered_compactifications h₁ hfac _

end CategoryTheory.MorphismProperty
