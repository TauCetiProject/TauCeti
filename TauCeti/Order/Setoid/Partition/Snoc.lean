/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Order.Setoid.Partition.Sizes
import TauCeti.Order.Partition.Fibre

/-!
# Adding a label to a partition of `Fin n`

A partition of `Fin (n + 1)` that restricts to a given partition `p` of `Fin n` either has the new
label `Fin.last n` alone in its block, or is obtained from `p` by letting the new label join one of
the blocks. These choices are the elements of `Option (Quotient p)`, and `Setoid.snoc p c` is the
extension given by the choice `c`. Every extension of `p` arises from exactly one choice
(`Setoid.snocEquiv`).

A new singleton adds an entry `1` to the multiset of block sizes, and joining a block replaces its
size `k` by `k + 1`. Hence a sum over the extensions of `p` of a function of the block sizes is a
sum over the block sizes of `p` (`Setoid.sum_sizes_snoc`). This is the recursion behind the
addition rule of exchangeable partition probability functions.

## Main declarations

* `Setoid.snoc`: the extension of a partition of `Fin n` by one label.
* `Setoid.snocEquiv`: the extensions of `p` correspond to `Option (Quotient p)`.
* `Setoid.sizes_snoc_none`, `Setoid.sizes_snoc_some`: the block sizes of an extension.
* `Setoid.sum_sizes_snoc`: summing a function of the block sizes over all extensions.
-/

public section

namespace Setoid

variable {n : ℕ} (p : Setoid (Fin n))

/-- The extension of a partition `p` of `Fin n` to `Fin (n + 1)` in which the new label
`Fin.last n` forms its own block, for `c = none`, or joins the block `x`, for `c = some x`. -/
def snoc (c : Option (Quotient p)) : Setoid (Fin (n + 1)) :=
  ker (Fin.snoc (α := fun _ => Option (Quotient p)) (fun i => some (Quotient.mk p i)) c)

variable {p}

/-- The old labels are related in an extension as they were before. -/
@[simp]
theorem snoc_castSucc_castSucc (c : Option (Quotient p)) (i j : Fin n) :
    p.snoc c i.castSucc j.castSucc ↔ p i j := by
  rw [snoc, ker_def, Fin.snoc_castSucc, Fin.snoc_castSucc, Option.some_inj, Quotient.eq]

/-- The new label is related to an old one exactly when it joins its block. -/
@[simp]
theorem snoc_last_castSucc (c : Option (Quotient p)) (i : Fin n) :
    p.snoc c (Fin.last n) i.castSucc ↔ c = some (Quotient.mk p i) := by
  rw [snoc, ker_def, Fin.snoc_last, Fin.snoc_castSucc]

/-- An old label is related to the new one exactly when the new one joins its block. -/
@[simp]
theorem snoc_castSucc_last (c : Option (Quotient p)) (i : Fin n) :
    p.snoc c i.castSucc (Fin.last n) ↔ c = some (Quotient.mk p i) := by
  rw [Setoid.comm', snoc_last_castSucc]

/-- Deleting the new label from an extension gives back the partition. -/
@[simp]
theorem comap_castSucc_snoc (c : Option (Quotient p)) : comap Fin.castSucc (p.snoc c) = p :=
  Setoid.ext fun i j => by rw [comap_rel, snoc_castSucc_castSucc]

/-- Different choices for the new label give different extensions. -/
theorem snoc_injective : Function.Injective p.snoc := by
  intro c d h
  refine Option.ext fun x => ?_
  obtain ⟨i, rfl⟩ := Quotient.exists_rep x
  simpa using Setoid.ext_iff.1 h (Fin.last n) i.castSucc

/-- Every partition of `Fin (n + 1)` is an extension of its restriction to `Fin n`. -/
theorem exists_snoc_eq {q : Setoid (Fin (n + 1))} (hq : comap Fin.castSucc q = p) :
    ∃ c, p.snoc c = q := by
  classical
  subst hq
  have hcast (c) (i j : Fin n) :
      (comap Fin.castSucc q).snoc c i.castSucc j.castSucc ↔ q i.castSucc j.castSucc := by
    rw [snoc_castSucc_castSucc, comap_rel]
  -- It suffices to find a choice relating the new label to the same old labels as `q` does.
  suffices h : ∃ c : Option (Quotient (comap Fin.castSucc q)),
      ∀ i, c = some (Quotient.mk _ i) ↔ q (Fin.last n) i.castSucc by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, Setoid.ext fun a b => ?_⟩
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact iff_of_true (Setoid.refl' _ _) (Setoid.refl' _ _)
      | cast j => rw [snoc_last_castSucc, hc]
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [snoc_castSucc_last, hc, Setoid.comm']
      | cast j => exact hcast c i j
  by_cases h : ∃ i : Fin n, q (Fin.last n) i.castSucc
  · obtain ⟨i, hi⟩ := h
    refine ⟨some (Quotient.mk _ i), fun j => ?_⟩
    rw [Option.some_inj, Quotient.eq, comap_rel]
    exact ⟨q.trans' hi, q.trans' (q.symm' hi)⟩
  · exact ⟨none, fun i => iff_of_false (by simp) fun hi => h ⟨i, hi⟩⟩

variable (p) in
/-- The partitions of `Fin (n + 1)` restricting to `p` correspond to the choices of a block of `p`
for the new label, or of no block. -/
noncomputable def snocEquiv :
    Option (Quotient p) ≃ (comap Fin.castSucc ⁻¹' {p} : Set (Setoid (Fin (n + 1)))) :=
  Equiv.ofBijective (fun c => ⟨p.snoc c, comap_castSucc_snoc c⟩)
    ⟨fun _ _ h => snoc_injective (congrArg Subtype.val h), fun ⟨_, hq⟩ =>
      (exists_snoc_eq hq).imp fun _ h => Subtype.ext h⟩

/-- `Setoid.snocEquiv` sends a choice to the extension it gives. -/
@[simp]
theorem coe_snocEquiv_apply (c : Option (Quotient p)) :
    (p.snocEquiv c : Setoid (Fin (n + 1))) = p.snoc c :=
  (rfl)

/-! ### Block sizes of an extension -/

/-- Appending a value `b` to a tuple adds one to the size of the fibre of `b`. -/
private theorem card_snoc_eq {β : Type*} [DecidableEq β] (g : Fin n → β) (b c : β) :
    Nat.card {i // Fin.snoc (α := fun _ => β) g c i = b} =
      Nat.card {i // g i = b} + if c = b then 1 else 0 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- If the new label forms its own block, the block sizes gain an entry `1`. -/
@[simp]
theorem sizes_snoc_none : (p.snoc none).sizes = 1 ::ₘ p.sizes := by
  classical
  let _ := Fintype.ofFinite (Quotient p)
  have hsurj : Function.Surjective (Fin.snoc (α := fun _ => Option (Quotient p))
      (fun i => some (Quotient.mk p i)) none) := by
    rintro (_ | x)
    · exact ⟨Fin.last n, Fin.snoc_last ..⟩
    · obtain ⟨i, rfl⟩ := Quotient.exists_rep x
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩
  have hnone : Nat.card {i : Fin n // some (Quotient.mk p i) = none} = 0 := by simp
  rw [snoc, sizes_ker_of_surjective hsurj, sizes_eq_map_quotient p, univ_option,
    Finset.insertNone, OrderEmbedding.coe_ofMapLEIff, Finset.cons_val, Multiset.map_cons,
    Finset.map_val, Multiset.map_map, card_snoc_eq, hnone, ite_eq_left rfl]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [Function.comp_apply, card_snoc_eq]
  simp

/-- If the new label joins the block of `i`, the size `k` of that block becomes `k + 1`. -/
@[simp]
theorem sizes_snoc_some (i : Fin n) :
    (p.snoc (some (Quotient.mk p i))).sizes =
      (Nat.card {j // p i j} + 1) ::ₘ p.sizes.erase (Nat.card {j // p i j}) := by
  classical
  let _ := Fintype.ofFinite (Quotient p)
  set x := Quotient.mk p i with hx
  let g : Fin (n + 1) → Quotient p := Fin.snoc (α := fun _ => Quotient p) (Quotient.mk p) x
  have hg : p.snoc (some x) = ker g := by
    refine Setoid.ext fun a b => ?_
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [g, ker_def, Quotient.eq, eq_comm]
  have hsurj : Function.Surjective g := fun y => by
    obtain ⟨j, rfl⟩ := Quotient.exists_rep y
    exact ⟨j.castSucc, Fin.snoc_castSucc ..⟩
  have hk : Nat.card {j // p i j} = Nat.card {j // Quotient.mk p j = x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun j => by rw [hx, Quotient.eq, Setoid.comm'])
  have huniv : (Finset.univ : Finset (Quotient p)).val =
      x ::ₘ (Finset.univ.erase x : Finset (Quotient p)).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase x _),
      Finset.insert_erase (Finset.mem_univ x)]
  rw [hg, sizes_ker_of_surjective hsurj, sizes_eq_map_quotient p, hk, huniv, Multiset.map_cons,
    Multiset.map_cons, Multiset.erase_cons_head, card_snoc_eq, ite_eq_left rfl]
  refine congrArg _ (Multiset.map_congr rfl fun y hy => ?_)
  rw [card_snoc_eq, ite_eq_right (Finset.ne_of_mem_erase hy).symm, add_zero]

/-- **Summing over the extensions by one label.** The sum of a function of the block sizes over the
extensions of `p` has one term for the new singleton and one for each block of `p`, whose size `k`
is replaced by `k + 1`. Blocks of the same size contribute separate terms. -/
theorem sum_sizes_snoc {M : Type*} [AddCommMonoid M] [Fintype (Quotient p)]
    (f : Multiset ℕ → M) :
    ∑ c, f (p.snoc c).sizes =
      f (1 ::ₘ p.sizes) + (p.sizes.map fun k => f ((k + 1) ::ₘ p.sizes.erase k)).sum := by
  rw [Fintype.sum_option, sizes_snoc_none]
  congr 1
  conv_rhs => rw [sizes_eq_map_quotient p, Multiset.map_map]
  rw [← sizes_eq_map_quotient p]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨i, rfl⟩ := Quotient.exists_rep x
  have hk : Nat.card {j // Quotient.mk p j = Quotient.mk p i} = Nat.card {j // p i j} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun j => by rw [Quotient.eq, Setoid.comm'])
  rw [sizes_snoc_some, Function.comp_apply, hk]

end Setoid
