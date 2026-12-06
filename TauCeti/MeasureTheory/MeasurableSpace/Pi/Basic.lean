/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Splitting a finite block of coordinates into consecutive subblocks

A function on `Fin (n * m)` carries the same data as `n` consecutive blocks of `m` coordinates:
the flattened index `finProdFinEquiv (r, j) = j + m * r` is position `j` of block `r`. This file
records that reindexing as a measurable equivalence, together with the restriction to one fixed
subblock.

It also records that extending a family along an arbitrary map of index types, with a fixed
default outside the range, is measurable in the family
(`TauCeti.MeasureTheory.measurable_extend`), and that reading a family along an arbitrary map of
index types is measurable in the family (`TauCeti.MeasureTheory.measurable_comp_apply`).
It also records that appending an entry to a tuple with `Fin.snoc` is measurable
(`TauCeti.MeasureTheory.measurable_finSnoc`), and that the length-`n + 1` prefix of a sequence is
its length-`n` prefix with the entry at index `n` appended this way
(`TauCeti.MeasureTheory.prefix_succ_eq_finSnoc_comp`).
At the other end of a tuple, possibly of varying types, `MeasurableEquiv.piFinSuccAbove` at `0` is
`Fin.cons` in the reverse direction (`MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons`), and
composing a measurable function with `Fin.cons` is measurable on the product of the head and the
tail (`Measurable.comp_finCons`).

It also records that recombining a block `z` on a finset `s` with the remaining coordinates of a
point `w` of a dependent product is the finset update of `w` by `z`
(`Finset.measurableEquiv_piEquivPiSubtypeProd_symm_apply_eq_updateFinset`), and that the product of
trivial σ-algebras is trivial (`MeasurableSpace.pi_bot`).

These are general measurable product constructions, independent of any measure or stochastic
process.
The coordinate disagreement event is measurable when singletons in that coordinate are measurable
(`TauCeti.measurableSet_apply_ne`).

## Main definitions

* `TauCeti.MeasureTheory.blockSplitEquiv` -- the measurable equivalence
  `(Fin (n * m) → α) ≃ᵐ (Fin n → Fin m → α)`;
* `TauCeti.MeasureTheory.blockRestriction` -- restriction to the `r`-th subblock of width `m`.
-/

public section

noncomputable section

namespace TauCeti

/-- The event that a coordinate differs from a fixed value is measurable. -/
theorem measurableSet_apply_ne {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (j : ι) [MeasurableSingletonClass (β j)] (b : β j) :
    MeasurableSet {ω : ∀ i, β i | ω j ≠ b} :=
  (measurableSet_singleton b).compl.preimage (measurable_pi_apply j)

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The measurable equivalence that splits a block of width `n * m` into `n` consecutive blocks
of width `m`. The outer coordinate chooses the small block and the inner coordinate chooses a
position within it. -/
def blockSplitEquiv (α : Type*) [MeasurableSpace α] (m n : ℕ) :
    (Fin (n * m) → α) ≃ᵐ (Fin n → Fin m → α) :=
  (MeasurableEquiv.arrowCongr' finProdFinEquiv.symm (.refl α)).trans
    (MeasurableEquiv.curry (Fin n) (Fin m) α)

/-- Splitting a finite block reads its `(r, j)` coordinate at the flattened index
`j + m * r`. -/
@[simp]
theorem blockSplitEquiv_apply (m n : ℕ) (x : Fin (n * m) → α) (r : Fin n) (j : Fin m) :
    blockSplitEquiv α m n x r j = x (finProdFinEquiv (r, j)) :=
  (rfl)

/-- Joining split blocks reads a flattened coordinate from its quotient and remainder. -/
@[simp]
theorem blockSplitEquiv_symm_apply (m n : ℕ) (x : Fin n → Fin m → α) (k : Fin (n * m)) :
    (blockSplitEquiv α m n).symm x k =
      x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  (rfl)

/-- Restriction of a block of width `n * m` to its `r`-th consecutive subblock of width `m`. -/
def blockRestriction (m n : ℕ) (r : Fin n) : (Fin (n * m) → α) → (Fin m → α) :=
  fun x => blockSplitEquiv α m n x r

/-- Restricting a finite block reads the corresponding flattened coordinate. -/
@[simp]
theorem blockRestriction_apply (m n : ℕ) (r : Fin n) (x : Fin (n * m) → α) (j : Fin m) :
    blockRestriction (α := α) m n r x j = x (finProdFinEquiv (r, j)) :=
  (rfl)

/-- Restriction to a fixed subblock is measurable. -/
theorem measurable_blockRestriction (m n : ℕ) (r : Fin n) :
    Measurable (blockRestriction (α := α) m n r) :=
  (measurable_pi_apply r).comp (blockSplitEquiv α m n).measurable

/-- Extending a family `g : ι → α` along a map `f : ι → κ`, with the fixed default `e` off the
range of `f`, is measurable in `g`. For `f = Subtype.val` this is extension of a subfamily by a
default value. -/
theorem measurable_extend {ι κ : Type*} (f : ι → κ) (e : κ → α) :
    Measurable fun g : ι → α ↦ Function.extend f g e := by
  refine Measurable.of_eval fun k ↦ ?_
  simp only [Function.extend]
  split_ifs <;> fun_prop

/-- Recombining a block `z` on a finset `s` with the coordinates of `w` outside `s` is the update
of `w` on `s` by `z`. -/
theorem _root_.Finset.measurableEquiv_piEquivPiSubtypeProd_symm_apply_eq_updateFinset
    {ι : Type*} [DecidableEq ι] {π : ι → Type*} [∀ i, MeasurableSpace (π i)]
    (s : Finset ι) (w : ∀ i, π i) (z : ∀ i : s, π i) :
    (MeasurableEquiv.piEquivPiSubtypeProd π fun i => i ∈ s).symm
      (z, (MeasurableEquiv.piEquivPiSubtypeProd π (fun i => i ∈ s) w).2) =
      Function.updateFinset w s z := by
  ext i
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_apply, Function.updateFinset_def]

/-- Reading a family `u : κ → α` along a map `e : ι → κ`, that is, precomposing with `e`, is
measurable in `u`. -/
theorem measurable_comp_apply {ι κ : Type*} (e : ι → κ) :
    Measurable fun (u : κ → α) (a : ι) ↦ u (e a) :=
  Measurable.of_eval fun a ↦ measurable_pi_apply (e a)

/-- Appending an entry to a tuple with `Fin.snoc` is measurable. -/
@[fun_prop]
theorem measurable_finSnoc (n : ℕ) :
    Measurable fun p : (Fin n → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α) :=
  measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
    (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i

omit [MeasurableSpace α] in
/-- The prefix of a sequence of length `n + 1` is its prefix of length `n` followed by its entry
at index `n`, appended with `Fin.snoc`. -/
theorem prefix_succ_eq_finSnoc_comp (n : ℕ) :
    (fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x i.val) =
      (fun p : (Fin n → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α)) ∘
        fun x : ℕ → α ↦ ((fun i : Fin n ↦ x i.val), x n) := by
  funext x i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

end MeasureTheory

end TauCeti

/-- The product of trivial σ-algebras is the trivial σ-algebra. -/
@[simp]
theorem MeasurableSpace.pi_bot {ι : Type*} {α : ι → Type*} :
    MeasurableSpace.pi (m := fun _ => ⊥) = (⊥ : MeasurableSpace (∀ i, α i)) := by
  simp [MeasurableSpace.pi, MeasurableSpace.comap_bot]

/-- The inverse of `MeasurableEquiv.piFinSuccAbove` at `0` is `Fin.cons`. The tail `w` has
entries in `α i.succ`; this is the type `α (Fin.succAbove 0 i)` of the entries that
`MeasurableEquiv.piFinSuccAbove` splits off, since `Fin.succAbove 0` is `Fin.succ` by `rfl`, as in
Mathlib's `Fin.insertNthEquiv_zero`. -/
theorem MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ i : Fin n, α i.succ) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) = Fin.cons a w := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  exact Fin.consEquiv_apply α (a, w)

/-- Composing a measurable function on `∀ i : Fin (n + 1), α i` with `Fin.cons` is measurable on
the product of the head and the tail. -/
theorem Measurable.comp_finCons {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] {γ : Type*} [MeasurableSpace γ] {F : (∀ i, α i) → γ}
    (hF : Measurable F) :
    Measurable (fun p : α 0 × (∀ i : Fin n, α i.succ) => F (Fin.cons p.1 p.2)) :=
  hF.comp <| measurable_pi_iff.2 <| Fin.forall_fin_succ.2
    ⟨measurable_fst, fun i => (measurable_pi_apply i).comp measurable_snd⟩
