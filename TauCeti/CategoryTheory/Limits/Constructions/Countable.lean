/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.Logic.Equiv.List

/-!
# Countable coproducts from sequential colimits

Finite partial coproducts form a diagram indexed by finite subsets of the index type.
For a countable index type this diagram admits a final sequence.

Conversely, the colimit of a sequence `F 0 ⟶ F 1 ⟶ ⋯` in which every term is the coproduct of the
previous one and an object `T (n + 1)`, starting with `T 0 ≅ F 0`, is the coproduct of the objects
`T n` (`CategoryTheory.Limits.IsColimit.isColimitCofanOfSequence`). For instance, an exhaustive
filtration with split inclusions is the coproduct of its graded pieces.
-/

public section

namespace CategoryTheory.Limits

/-- Finite coproducts and sequential colimits suffice for countable coproducts. -/
theorem hasCountableCoproducts_of_hasFiniteCoproducts_and_hasSequentialColimits
    (C : Type*) [Category* C] [HasFiniteCoproducts C] [HasColimitsOfShape ℕ C] :
    HasCountableCoproducts C :=
  ⟨fun J _ ↦
    have : HasColimitsOfShape (Finset (Discrete J)) C :=
      Functor.Final.hasColimitsOfShape_of_final (IsFiltered.sequentialFunctor _)
    ⟨fun F ↦ HasColimit.mk (CoproductsFromFiniteFiltered.liftToFinsetColimitCocone F)⟩⟩

section Sequence

variable {C : Type*} [Category* C] {F : ℕ ⥤ C} {T : ℕ → C} (t : ∀ n, T n ⟶ F.obj n) [IsIso (t 0)]
  (h : ∀ n, IsColimit (BinaryCofan.mk (F.map (homOfLE n.le_succ)) (t (n + 1))))

/-- The morphism out of the `n`-th term of a sequence of coproducts given by morphisms out of the
summands, by recursion on `n`. -/
private noncomputable def sequenceDesc {Z : C} (φ : ∀ n, T n ⟶ Z) : ∀ n, F.obj n ⟶ Z
  | 0 => inv (t 0) ≫ φ 0
  | n + 1 => (h n).desc (BinaryCofan.mk (sequenceDesc φ n) (φ (n + 1)))

private theorem map_comp_sequenceDesc {Z : C} (φ : ∀ n, T n ⟶ Z) (n : ℕ) :
    F.map (homOfLE n.le_succ) ≫ sequenceDesc t h φ (n + 1) = sequenceDesc t h φ n :=
  (h n).fac _ ⟨.left⟩

private theorem comp_sequenceDesc {Z : C} (φ : ∀ n, T n ⟶ Z) (n : ℕ) :
    t n ≫ sequenceDesc t h φ n = φ n := by
  cases n with
  | zero => exact IsIso.hom_inv_id_assoc _ _
  | succ n => exact (h n).fac _ ⟨.right⟩

/-- The cocone on a sequence of coproducts given by morphisms out of the summands. -/
private noncomputable abbrev sequenceCocone {Z : C} (φ : ∀ n, T n ⟶ Z) : Cocone F where
  pt := Z
  ι := NatTrans.ofSequence (sequenceDesc t h φ) fun n ↦
    (map_comp_sequenceDesc t h φ n).trans (Category.comp_id _).symm

private theorem sequenceCocone_ι_app {Z : C} (φ : ∀ n, T n ⟶ Z) (n : ℕ) :
    (sequenceCocone t h φ).ι.app n = sequenceDesc t h φ n :=
  NatTrans.ofSequence_app (G := (Functor.const ℕ).obj Z) (sequenceDesc t h φ) (fun n ↦
    (map_comp_sequenceDesc t h φ n).trans (Category.comp_id _).symm) n

include h in
/-- **The colimit of a sequence of coproducts.** Let `F 0 ⟶ F 1 ⟶ ⋯` be a sequence with morphisms
`t n : T n ⟶ F n` such that `t 0` is an isomorphism and `F (n + 1)` is the coproduct of `F n` and
`T (n + 1)` through the transition map and `t (n + 1)`. Then the colimit of `F` is the coproduct of
the objects `T n`. -/
noncomputable def IsColimit.isColimitCofanOfSequence {c : Cocone F} (hc : IsColimit c) :
    IsColimit (Cofan.mk c.pt fun n ↦ t n ≫ c.ι.app n) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ hc.desc (sequenceCocone t h s.inj)) (fun s n ↦ ?_)
    fun s m hm ↦ hc.uniq (sequenceCocone t h s.inj) m fun n ↦ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (t n ≫ ·) ((hc.fac _ n).trans
      (sequenceCocone_ι_app t h s.inj n))).trans (comp_sequenceDesc t h s.inj n))
  · have hm (n : ℕ) : t n ≫ c.ι.app n ≫ m = s.inj n := (Category.assoc _ _ _).symm.trans (hm n)
    rw [sequenceCocone_ι_app]
    induction n with
    | zero => rw [← cancel_epi (t 0), hm, comp_sequenceDesc]
    | succ n ih =>
      refine BinaryCofan.IsColimit.hom_ext (h n) ?_ ?_
      · exact (c.w_assoc (homOfLE n.le_succ) m).trans
          (ih.trans (map_comp_sequenceDesc t h s.inj n).symm)
      · exact (hm (n + 1)).trans (comp_sequenceDesc t h s.inj (n + 1)).symm

end Sequence

end CategoryTheory.Limits
