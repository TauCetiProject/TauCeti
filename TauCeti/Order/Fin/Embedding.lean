/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Embedding finite families of labels into a finite ordinal

Two finite families of labels in a linear order can be sorted together. Although the labels need
not be distinct, neither within one family nor between the two, sorting them with a fixed choice of
which family comes first among equal labels places the index types injectively in one `Fin M`, where
the order between the two families is the weak order of the labels
(`Fin.exists_embedding_le_iff`).
-/

public section

namespace Fin

/-- For finite families of labels `r : ι → α` and `c : κ → α` in a linear order, the index types
embed into a common `Fin M` in which `j : κ` weakly precedes `i : ι` exactly when `c j ≤ r i`. The
labels need not be distinct. -/
theorem exists_embedding_le_iff {ι κ α : Type*} [Finite ι] [Finite κ] [LinearOrder α]
    (r : ι → α) (c : κ → α) :
    ∃ (M : ℕ) (e₁ : ι ↪ Fin M) (e₂ : κ ↪ Fin M), ∀ i j, e₂ j ≤ e₁ i ↔ c j ≤ r i := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  -- Sort both families together by their labels, with `κ` first among equal labels.
  let key : κ ⊕ ι → α ×ₗ Fin (Fintype.card κ + Fintype.card ι) := fun z ↦
    toLex (Sum.elim c r z, finSumFinEquiv (z.map (Fintype.equivFin κ) (Fintype.equivFin ι)))
  have hkey : Function.Injective key := fun z w h ↦
    ((Fintype.equivFin κ).injective.sumMap (Fintype.equivFin ι).injective)
      (finSumFinEquiv.injective (congrArg (fun t ↦ (ofLex t).2) h))
  let := LinearOrder.lift' key hkey
  let e := Fintype.orderIsoFinOfCardEq (κ ⊕ ι) rfl
  refine ⟨_, .trans .inr e.symm.toEmbedding, .trans .inl e.symm.toEmbedding, fun i j ↦ ?_⟩
  have hle : key (.inl j) ≤ key (.inr i) ↔ c j ≤ r i := by
    have hlt : (Fintype.equivFin κ j).castAdd (Fintype.card ι) ≤
        (Fintype.equivFin ι i).natAdd (Fintype.card κ) :=
      Fin.le_def.2 ((Fintype.equivFin κ j).is_lt.le.trans (Nat.le_add_right _ _))
    simp only [key, Prod.Lex.toLex_le_toLex, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
      Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hlt, and_true,
      ← le_iff_lt_or_eq]
  exact e.symm.le_iff_le.trans hle

end Fin
