/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Face maps and insertion in finite ordinal types

This file collects facts about the embeddings `Fin.succAbove`, their retractions `Fin.predAbove`,
and the insertion of an entry into a tuple with `Fin.insertNth`, including insertion into a tuple
indexed by a sum of two blocks.

## Main results

* `Fin.exists_orderHom_succAbove_eq`: each face map `l.succAbove : Fin (m + 1) → Fin (m + 2)` has
  a monotone retraction on the indices different from `l`.
* `Fin.insertNth_insertNth`: two insertions into a tuple commute, up to reindexing by `succAbove`
  and `predAbove`; the dual of Mathlib's `Fin.removeNth_removeNth_eq_swap`.
* `Fin.insertNth_append_castAdd` and `Fin.insertNth_append_natAdd`: insertion into either block
  of an appended tuple, used to compute faces of cross products of cubes.
* `Fin.predAbove_succ_succAbove`: `Fin.predAbove p` inverts `p.succ.succAbove`, the
  counterpart of Mathlib's `Fin.predAbove_succAbove` for `p.castSucc.succAbove`.
* `Fin.val_succAbove`: the value of `p.succAbove i`, read off the comparison of `i` with `p`.
* `Fin.castSucc_le_succAbove`: `p.succAbove i` lies weakly above `i.castSucc`.
* `Fin.val_predAbove`: the value of `p.predAbove i`, read off the comparison of `i` with `p`.
* `Fin.predAbove_eq_iff_of_lt` and `Fin.predAbove_eq_iff_of_gt`: the only preimage under
  `p.predAbove` of an index different from `p`.
* `Fin.comp_succ_succAbove_comp_predAbove`: when adjacent entries at `p.castSucc` and `p.succ`
  agree, deleting `p.succ` via `p.succ.succAbove` and pulling back along `p.predAbove` recovers the
  tuple.
* `Fin.orderHom_induction`: an induction principle for monotone maps on `Fin (n + 1)`, by
  factorization into maps `Fin.predAbove` followed by an order embedding.
* `Fin.natAdd_succAbove_castAdd` and `Fin.natAdd_succAbove_natAdd`: skipping a point of the
  second block of `Fin (n + (m + 1))`, on either block.
* `Fin.eq_succ_or_eq_castSucc_or_eq_succAbove`: every index of `Fin (n + 1)` is `i.succ`,
  `i.castSucc`, or a value `i.succ.succAbove k` with `k ≠ i`.
* `Fin.swap_castSucc_succ_succAbove`: the transposition of `k.castSucc` and `k.succ` exchanges the
  embeddings of `Fin n` skipping either of them.
* `Fin.card_filter_prod_succAbove`: a count of pairs in `Fin (n + 1)` split at a point in each
  coordinate.
* `Fin.insertNth_castAdd_comp_castAdd`, `Fin.insertNth_castAdd_apply_natAdd`,
  `Fin.insertNth_natAdd_apply_castAdd` and `Fin.insertNth_natAdd_comp_natAdd`: the entries of a
  tuple indexed by `Fin ((k + 1) + (l + 1))` after inserting an entry into one of the two blocks.
-/

public section

namespace Fin

/-- Collapsing the hole opened immediately after `p` back onto `p` inverts the embedding
`p.succ.succAbove`. -/
@[simp]
theorem predAbove_succ_succAbove {n : ℕ} (p i : Fin n) : p.predAbove (p.succ.succAbove i) = i := by
  rcases le_or_gt i p with h | h
  · rw [succAbove_succ_of_le _ _ h, predAbove_castSucc_of_le _ _ h]
  · rw [succAbove_succ_of_lt _ _ h, predAbove_succ_of_le _ _ h.le]

/-- The value of `p.succAbove i`: the value of `i` below `p`, and one more from `p` on. -/
theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  unfold succAbove
  split_ifs <;> simp_all [lt_def]

/-- `p.succAbove i` lies weakly above `i.castSucc`. -/
theorem castSucc_le_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    i.castSucc ≤ p.succAbove i := by
  rw [succAbove]
  split_ifs
  · exact le_rfl
  · exact castSucc_le_succ i

/-- The value of `p.predAbove i`: the value of `i` up to `p`, and one less above `p`. -/
theorem val_predAbove {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else (i : ℕ) := by
  rcases lt_or_ge p.castSucc i with h | h
  · rw [predAbove_of_castSucc_lt _ _ h]
    rw [lt_def, val_castSucc] at h
    simp [h]
  · rw [predAbove_of_le_castSucc _ _ h]
    rw [le_def, val_castSucc] at h
    simp [h]

/-- An index `i` below `p` has the single preimage `i.castSucc` under `p.predAbove`. -/
theorem predAbove_eq_iff_of_lt {n : ℕ} {p i : Fin n} (h : i < p) {x : Fin (n + 1)} :
    p.predAbove x = i ↔ x = i.castSucc := by
  simp only [lt_def, Fin.ext_iff, val_predAbove, val_castSucc] at h ⊢
  split_ifs <;> omega

/-- An index `i` above `p` has the single preimage `i.succ` under `p.predAbove`. -/
theorem predAbove_eq_iff_of_gt {n : ℕ} {p i : Fin n} (h : p < i) {x : Fin (n + 1)} :
    p.predAbove x = i ↔ x = i.succ := by
  simp only [lt_def, Fin.ext_iff, val_predAbove, val_succ] at h ⊢
  split_ifs <;> omega

/-- When `f` takes equal values at the adjacent indices `p.castSucc` and `p.succ`, deleting
`p.succ` via `p.succ.succAbove` and pulling back along `p.predAbove` recovers `f`. -/
theorem comp_succ_succAbove_comp_predAbove {α : Type*} {n : ℕ} {f : Fin (n + 1) → α} {p : Fin n}
    (hf : f p.castSucc = f p.succ) :
    (f ∘ p.succ.succAbove) ∘ p.predAbove = f := by
  funext i
  by_cases hi : i = p.succ
  · subst hi
    simp [hf]
  · simp [Function.comp_apply, Fin.succ_succAbove_predAbove hi]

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

/-- Skipping a point of the second block of `Fin (n + (m + 1))` fixes the first block. -/
@[simp]
theorem natAdd_succAbove_castAdd {n m : ℕ} (j : Fin (m + 1)) (k : Fin n) :
    (natAdd n j).succAbove (castAdd m k) = castAdd (m + 1) k := by
  ext
  simp only [val_succAbove, val_castAdd, val_natAdd]
  have := k.isLt
  split_ifs <;> omega

/-- Skipping a point of the second block of `Fin (n + (m + 1))` is skipping it in that block. -/
@[simp]
theorem natAdd_succAbove_natAdd {n m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (natAdd n j).succAbove (natAdd n i) = natAdd n (j.succAbove i) := by
  ext
  simp only [val_succAbove, val_natAdd]
  split_ifs <;> omega

/-- An index of `Fin (n + 1)` is `i.succ`, `i.castSucc`, or `i.succ.succAbove k` for some
`k ≠ i`: the skipped index `i.succ`, its predecessor `i.castSucc = i.succ.succAbove i`, and the
values of `i.succ.succAbove` away from `i`. -/
theorem eq_succ_or_eq_castSucc_or_eq_succAbove {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    j = i.succ ∨ j = i.castSucc ∨ ∃ k, k ≠ i ∧ j = i.succ.succAbove k := by
  obtain rfl | ⟨k, rfl⟩ := eq_self_or_eq_succAbove i.succ j
  · exact .inl rfl
  by_cases hk : k = i
  · exact .inr (.inl (hk ▸ succAbove_succ_self k))
  · exact .inr (.inr ⟨k, hk, rfl⟩)

/-- The transposition of `k.castSucc` and `k.succ` carries the embedding `k.castSucc.succAbove`,
which skips `k.castSucc`, to the embedding `k.succ.succAbove`, which skips `k.succ`. -/
theorem swap_castSucc_succ_succAbove {n : ℕ} (k i : Fin n) :
    Equiv.swap k.castSucc k.succ (k.castSucc.succAbove i) = k.succ.succAbove i := by
  rcases eq_or_ne i k with rfl | hik
  · simp
  have h : k.castSucc.succAbove i = k.succ.succAbove i := by
    ext
    simp only [val_succAbove, val_castSucc, val_succ]
    rw [Ne, Fin.ext_iff] at hik
    split_ifs <;> omega
  rw [h, Equiv.swap_apply_of_ne_of_ne]
  · rw [← succAbove_succ_self]
    exact fun h' ↦ hik (succAbove_right_injective h')
  · rw [← h, ← succAbove_castSucc_self]
    exact fun h' ↦ hik (succAbove_right_injective h')

/-- A count of pairs in `Fin (n + 1)`, split at `a` in the first coordinate and at `b` in the
second: the pair `(a, b)`, the pairs with exactly one coordinate at its split point, and the pairs
embedded by `a.succAbove` and `b.succAbove`. -/
theorem card_filter_prod_succAbove {n : ℕ} (P : Fin (n + 1) × Fin (n + 1) → Prop)
    [DecidablePred P] (a b : Fin (n + 1)) :
    (Finset.univ.filter P).card =
      (if P (a, b) then 1 else 0) +
        (Finset.univ.filter fun j : Fin n => P (a, b.succAbove j)).card +
        (Finset.univ.filter fun i : Fin n => P (a.succAbove i, b)).card +
        (Finset.univ.filter fun p : Fin n × Fin n =>
          P (a.succAbove p.1, b.succAbove p.2)).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [sum_univ_succAbove _ a]
  simp_rw [sum_univ_succAbove _ b]
  rw [Finset.sum_add_distrib, ← add_assoc]

/-- Two insertions into a tuple commute, up to reindexing: inserting `a` at `i` after inserting
`b` at `j` is inserting `b` at `i.succAbove j` after inserting `a` at `j.predAbove i`.  This is the
dual of `Fin.removeNth_removeNth_eq_swap`. -/
theorem insertNth_insertNth {n : ℕ} {β : Sort*} (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : β)
    (x : Fin n → β) :
    @insertNth _ (fun _ ↦ β) i a (@insertNth _ (fun _ ↦ β) j b x) =
      @insertNth _ (fun _ ↦ β) (i.succAbove j) b
        (@insertNth _ (fun _ ↦ β) (j.predAbove i) a x) := by
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  rcases eq_self_or_eq_succAbove (j.predAbove i) k with rfl | ⟨k, rfl⟩
  · simp only [removeNth, succAbove_succAbove_predAbove, insertNth_apply_same]
  · simp only [removeNth, succAbove_succAbove_succAbove_predAbove, insertNth_apply_succAbove]

/-- Inserting in the first block of an appended tuple is insertion in its first factor. -/
theorem insertNth_append_castAdd {n m : ℕ} {β : Sort*} (i : Fin (n + 1)) (a : β)
    (x : Fin n → β) (y : Fin m → β) :
    (Fin.cast (by omega : (n + 1) + m = (n + m) + 1) (i.castAdd m)).insertNth a
        (append x y) =
      append (i.insertNth a x) y ∘ Fin.cast (by omega) := by
  symm
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  induction k using addCases with
  | left k =>
      have hk : Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
          ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.castAdd m)) =
          (i.succAbove k).castAdd m := by
        apply Fin.ext
        simp only [val_cast, val_succAbove, val_castAdd]
      simp [removeNth, Function.comp_apply, hk]
  | right k =>
      have hk : Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
          ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.natAdd n)) =
          k.natAdd (n + 1) := by
        apply Fin.ext
        simp only [val_cast, val_succAbove, val_castAdd, val_natAdd]
        have := i.isLt
        split_ifs <;> omega
      simp [removeNth, Function.comp_apply, hk]

/-- Inserting in the second block of an appended tuple is insertion in its second factor. -/
theorem insertNth_append_natAdd {n m : ℕ} {β : Sort*} (i : Fin (m + 1)) (a : β)
    (x : Fin n → β) (y : Fin m → β) :
    (i.natAdd n).insertNth a (append x y) = append x (i.insertNth a y) := by
  symm
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  induction k using addCases with
  | left k => simp [removeNth, natAdd_succAbove_castAdd]
  | right k => simp [removeNth, natAdd_succAbove_natAdd]

/-! ### Inserting an entry into a tuple indexed by a sum of two blocks -/

/-- Inserting `x` at a slot `i` of the first block of `Fin ((k + 1) + (l + 1))` and restricting to
that block is inserting `x` at `i` into the restriction of `y` to its first `k` entries. -/
theorem insertNth_castAdd_comp_castAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) :
    (fun a : Fin (k + 1) => insertNth (α := fun _ => α)
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y (castAdd (l + 1) a)) =
      insertNth (α := fun _ => α) i x
        (fun b : Fin k => y (Fin.cast (show k + (l + 1) = k + 1 + l by omega)
          (castAdd (l + 1) b))) := by
  rw [eq_insertNth_iff]
  refine ⟨insertNth_apply_same _ _ _, funext fun b => ?_⟩
  have : (castAdd (l + 1) (i.succAbove b) : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (castAdd (l + 1) b)) := by
    ext
    simp only [val_castAdd, val_succAbove, val_cast]
  simp only [removeNth, this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the first block of `Fin ((k + 1) + (l + 1))` leaves the entries of
the second block as the corresponding entries of `y`, shifted down by one. -/
@[simp]
theorem insertNth_castAdd_apply_natAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) (b : Fin (l + 1)) :
    insertNth (α := fun _ => α) (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y
      (natAdd (k + 1) b) =
      y (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
  have : (natAdd (k + 1) b : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove, val_cast]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the second block of `Fin (k + (l + 1))` leaves the entries of the
first block as the corresponding entries of `y`. -/
@[simp]
theorem insertNth_natAdd_apply_castAdd {α : Type*} {k l : ℕ} (i : Fin (l + 1)) (x : α)
    (y : Fin (k + l) → α) (a : Fin k) :
    insertNth (α := fun _ => α) (natAdd k i : Fin (k + l + 1)) x y
      (castAdd (l + 1) a) = y (castAdd l a) := by
  have : (castAdd (l + 1) a : Fin (k + l + 1)) =
      (natAdd k i : Fin (k + l + 1)).succAbove (castAdd l a) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot `i` of the second block of `Fin (k + (l + 1))` and restricting to that
block is inserting `x` at `i` into the restriction of `y` to its last `l` entries. -/
theorem insertNth_natAdd_comp_natAdd {α : Type*} {k l : ℕ} (i : Fin (l + 1)) (x : α)
    (y : Fin (k + l) → α) :
    (fun b : Fin (l + 1) => insertNth (α := fun _ => α)
      (natAdd k i : Fin (k + l + 1)) x y (natAdd k b)) =
      insertNth (α := fun _ => α) i x (fun c : Fin l => y (natAdd k c)) := by
  rw [eq_insertNth_iff]
  refine ⟨insertNth_apply_same _ _ _, funext fun c => ?_⟩
  have : (natAdd k (i.succAbove c) : Fin (k + l + 1)) =
      (natAdd k i : Fin (k + l + 1)).succAbove (natAdd k c) := by
    ext
    simp only [val_natAdd, val_succAbove]
    split_ifs <;> omega
  simp only [removeNth, this, insertNth_apply_succAbove]

/-- Each face map `l.succAbove : Fin (m + 1) → Fin (m + 2)` has a monotone retraction: there is an
order homomorphism `ρ` with `l.succAbove (ρ v) = v` for every `v ≠ l`. -/
theorem exists_orderHom_succAbove_eq {m : ℕ} (l : Fin (m + 2)) :
    ∃ ρ : Fin (m + 2) →o Fin (m + 1), ∀ v, v ≠ l → l.succAbove (ρ v) = v := by
  by_cases hl : l = last (m + 1)
  · subst hl
    refine ⟨(last m).predAboveOrderHom, fun v hv ↦ ?_⟩
    rw [← succ_last] at hv ⊢
    exact succ_succAbove_predAbove hv
  · refine ⟨(l.castPred hl).predAboveOrderHom, fun v hv ↦ ?_⟩
    have := succAbove_predAbove (p := l.castPred hl) (i := v)
      (by rwa [castSucc_castPred])
    rwa [castSucc_castPred] at this

end Fin
