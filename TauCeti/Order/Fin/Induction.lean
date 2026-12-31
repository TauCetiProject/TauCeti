/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
import TauCeti.Data.Fin.SuccAbove

/-!
# Induction on ordered pairs, tuples and monotone maps indexed by `Fin`

`Fin.le_induction_castSucc` proves a property of all pairs `i ≤ j` in `Fin (n + 1)` from the
reflexive pairs `i ≤ i` and the step from `i ≤ k.castSucc` to `i ≤ k.succ`, which adds one
consecutive step to the right end. It is the shape of induction used for the arrows `i ⟶ j` of a
string of `n` composable arrows, built up one consecutive arrow at a time. In such a proof
`Fin.filter_le_castSucc_lt_succ_eq_insert` splits off the last term of a sum or product over the
steps between `i` and `j`.

`Fin.tail_init_induction_on` proves a property of nonempty tuples by treating tuples with equal
endpoints directly and otherwise dropping the first or the last entry.

`Fin.orderHom_induction` proves a property of monotone maps `Fin (n + 1) →o α` from the order
embeddings and the step from `θ` to `θ ∘ i.predAbove`, since every monotone map is a composite of
maps `Fin.predAbove` followed by an order embedding.
-/

public section

namespace Fin

/-- Induction over the pairs `i ≤ j` in `Fin (n + 1)`: a property of the reflexive pairs that
passes from `i ≤ k.castSucc` to `i ≤ k.succ` holds for every pair `i ≤ j`. -/
theorem le_induction_castSucc {n : ℕ} {P : ∀ i j : Fin (n + 1), i ≤ j → Prop}
    (refl : ∀ i, P i i le_rfl)
    (succ : ∀ i (k : Fin n) (hik : i ≤ k.castSucc), P i k.castSucc hik →
      P i k.succ (hik.trans k.castSucc_le_succ))
    (i j : Fin (n + 1)) (hij : i ≤ j) : P i j hij := by
  induction j using Fin.induction with
  | zero => obtain rfl := Fin.le_zero_iff.1 hij; exact refl 0
  | succ k ih =>
    by_cases hik : i ≤ k.castSucc
    · exact succ i k hik (ih hik)
    · obtain rfl : i = k.succ := le_antisymm hij (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hik))
      exact refl _

/-- The steps `l` with `i ≤ l < k + 1` are the step `k` and those with `i ≤ l < k`. This splits off
the last term of a sum or product over the steps between two elements of `Fin (n + 1)`, in a proof
by `Fin.le_induction_castSucc`. -/
theorem filter_le_castSucc_lt_succ_eq_insert {n : ℕ} {i : Fin (n + 1)} {k : Fin n}
    (hik : i ≤ k.castSucc) :
    Finset.univ.filter (fun l : Fin n ↦ i ≤ l.castSucc ∧ l.castSucc < k.succ) =
      insert k (Finset.univ.filter fun l ↦ i ≤ l.castSucc ∧ l.castSucc < k.castSucc) := by
  ext l
  simp only [Finset.mem_filter_univ, Finset.mem_insert, Fin.lt_def, Fin.le_def, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc] at hik ⊢
  omega

/-- Induction on nonempty tuples. The case of equal first and last entries includes singletons.
When the entries at the two ends differ, the induction hypotheses apply to both `Fin.tail x`
and `Fin.init x`. -/
@[elab_as_elim] theorem tail_init_induction_on {α : Type*}
    {motive : (m : ℕ) → (Fin (m + 1) → α) → Prop} (m : ℕ) (x : Fin (m + 1) → α)
    (same : ∀ m (x : Fin (m + 1) → α), x (Fin.last m) = x 0 → motive m x)
    (step : ∀ m (x : Fin (m + 2) → α), x 0 ≠ x (Fin.last (m + 1)) →
      motive m (Fin.tail x) → motive m (Fin.init x) → motive (m + 1) x) :
    motive m x := by
  induction m with
  | zero => exact same 0 x (congrArg x Fin.last_zero)
  | succ m ih =>
    by_cases h : x 0 = x (Fin.last (m + 1))
    · exact same _ x h.symm
    · exact step m x h (ih _) (ih _)

/-- **Induction on monotone maps.** A property of the monotone maps `Fin (n + 1) →o α`, for all `n`,
holds for every such map if it holds for the order embeddings and passes from `θ` to
`θ ∘ i.predAbove`. -/
@[elab_as_elim]
theorem orderHom_induction {α : Type*} [PartialOrder α] {P : ∀ {n : ℕ}, (Fin (n + 1) →o α) → Prop}
    (orderEmbedding : ∀ {n : ℕ} (φ : Fin (n + 1) ↪o α), P φ.toOrderHom)
    (comp_predAbove : ∀ {n : ℕ} (i : Fin (n + 1)) (θ : Fin (n + 1) →o α), P θ →
      P (θ.comp i.predAboveOrderHom)) {n : ℕ} (φ : Fin (n + 1) →o α) : P φ := by
  induction n with
  | zero => exact orderEmbedding (.ofStrictMono φ (Subsingleton.strictMono (α := Fin 1) φ))
  | succ n ih =>
    by_cases hφ : Function.Injective φ
    · exact orderEmbedding (.ofStrictMono φ (φ.monotone.strictMono_of_injective hφ))
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), φ i.castSucc = φ i.succ := by
      simpa [orderHom_injective_iff] using hφ
    -- Restricting `φ` to the indices different from `i.succ` loses nothing.
    have h : φ = (φ.comp i.succ.succAboveOrderEmb.toOrderHom).comp i.predAboveOrderHom :=
      OrderHom.ext _ _ (comp_succ_succAbove_comp_predAbove hi).symm
    rw [h]
    exact comp_predAbove i _ (ih _)

end Fin
