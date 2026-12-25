/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.UnitResolution

/-!
# Renaming by changes of polarity

A renaming flips every occurrence of each variable assigned `true` and leaves the
variables themselves fixed. The module `TauCeti.Logic.Propositional.RenamableHorn`
characterizes when such a renaming makes every clause Horn.

The same mask acts on assignments by pointwise exclusive or. It transports models in both
directions, and renaming a unit derivation gives a unit derivation from the renamed inputs.

## References

* H. R. Lewis, *Renaming a set of clauses as a Horn set*, J. ACM **25** (1978),
  134–135. We represent a renaming by an involutive permutation of literals.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} {σ τ : V → Bool} {l : Literal V} {C D : Clause V} {S : Set (Clause V)}

namespace Literal

/-- The permutation of literals that flips exactly the polarities selected by `τ`. -/
def rename (τ : V → Bool) : Equiv.Perm (Literal V) :=
  Equiv.prodShear (Equiv.refl V) fun v ↦ (symmDiff_left_involutive (τ v)).toPerm _

/-- Renaming preserves the variable and takes the exclusive or of its sign with the mask. -/
theorem rename_apply (τ : V → Bool) (l : Literal V) :
    rename τ l = (l.1, xor l.2 (τ l.1)) := by
  simp [rename, Bool.symmDiff_eq_xor]

/-- Renaming a literal given by its variable and sign. -/
@[simp]
theorem rename_mk (τ : V → Bool) (v : V) (b : Bool) :
    rename τ (v, b) = (v, xor b (τ v)) :=
  rename_apply τ (v, b)

/-- Renaming leaves the variable of a literal unchanged. -/
@[simp]
theorem rename_fst : (rename τ l).1 = l.1 := by
  rw [rename_apply]

/-- The new sign is the exclusive or of the old sign and the mask bit. -/
@[simp]
theorem rename_snd : (rename τ l).2 = xor l.2 (τ l.1) := by
  rw [rename_apply]

/-- The inverse renaming uses the same mask. -/
@[simp]
theorem rename_symm (τ : V → Bool) : (rename τ).symm = rename τ := by
  ext l <;> simp [rename]

/-- Flipping the same variables twice restores the literal. -/
@[simp, grind =]
theorem rename_rename (τ : V → Bool) (l : Literal V) : rename τ (rename τ l) = l := by
  simpa only [rename_symm] using (rename τ).symm_apply_apply l

/-- Renaming a literal by `τ` and then by `σ` is renaming it by their pointwise exclusive or. -/
theorem rename_rename_eq_xor (σ τ : V → Bool) (l : Literal V) :
    rename σ (rename τ l) = rename (fun v ↦ xor (τ v) (σ v)) l := by
  simp [rename_apply]

/-- The all-false mask fixes every literal. -/
@[simp]
theorem rename_false (l : Literal V) : rename (fun _ ↦ false) l = l := by
  simp [rename_apply]

/-- A renamed literal is positive exactly when the mask falsifies the original literal. -/
theorem rename_snd_eq_true_iff : (rename τ l).2 = true ↔ τ l.1 ≠ l.2 := by
  rw [rename_snd, Bool.xor_iff_ne, ne_comm]

/-- A polarity change commutes with negation. -/
@[simp, grind =]
theorem rename_negate (τ : V → Bool) (l : Literal V) :
    rename τ l.negate = (rename τ l).negate := by
  ext <;> simp

end Literal

namespace Clause

/-- Flip every occurrence in `C` of each variable selected by `τ`. Using the permutation
of literals makes this image independent of any decidable equality on variables. -/
def rename (τ : V → Bool) (C : Clause V) : Clause V :=
  C.map (Literal.rename τ).toEmbedding

/-- Renaming maps the clause along the literal permutation. -/
theorem rename_eq_map : C.rename τ = C.map (Literal.rename τ).toEmbedding := (rfl)

/-- Membership in a renamed clause is tested by reversing the polarity change. -/
@[simp, grind =]
theorem mem_rename : l ∈ C.rename τ ↔ Literal.rename τ l ∈ C := by
  rw [rename_eq_map, Finset.mem_map_equiv, Literal.rename_symm]

/-- Renaming the empty clause gives the empty clause. -/
@[simp]
theorem rename_empty : (∅ : Clause V).rename τ = ∅ := by
  rw [rename_eq_map, Finset.map_empty]

/-- Renaming a unit clause renames its only literal. -/
@[simp]
theorem rename_singleton : ({l} : Clause V).rename τ = {Literal.rename τ l} := by
  rw [rename_eq_map, Finset.map_singleton, Equiv.toEmbedding_apply]

/-- The all-false mask fixes every clause. -/
@[simp]
theorem rename_false : C.rename (fun _ ↦ false) = C := by
  ext
  simp

/-- The same renaming undoes a change of polarities. -/
@[simp]
theorem rename_rename : (C.rename τ).rename τ = C := by
  ext
  simp

/-- Renaming a clause by `τ` and then by `σ` is renaming it by their pointwise exclusive or. -/
theorem rename_rename_eq_xor :
    (C.rename τ).rename σ = C.rename (fun v ↦ xor (τ v) (σ v)) := by
  ext
  simp [Literal.rename_rename_eq_xor, Bool.xor_comm]

/-- Renaming preserves the number of literals of a clause. -/
@[simp]
theorem card_rename : (C.rename τ).card = C.card := by
  rw [rename_eq_map, Finset.card_map]

variable [DecidableEq V]

/-- Renaming leaves the set of variables of a clause unchanged. -/
@[simp]
theorem vars_rename : (C.rename τ).vars = C.vars := by
  ext v
  cases h : τ v <;> simp [h, or_comm]

/-- Renaming acts on each literal of the clause by exclusive or. -/
theorem rename_eq_image :
    C.rename τ = C.image (fun l ↦ (l.1, xor l.2 (τ l.1))) := by
  simp only [rename_eq_map, Finset.map_eq_image, Equiv.coe_toEmbedding,
    funext (Literal.rename_apply τ)]

/-- Renaming distributes over insertion of a literal. -/
@[simp]
theorem rename_insert :
    (insert l C).rename τ = insert (Literal.rename τ l) (C.rename τ) := by
  simp only [rename_eq_map, Finset.map_insert, Equiv.toEmbedding_apply]

/-- Renaming distributes over the union of two clauses. -/
@[simp]
theorem rename_union : (C ∪ D).rename τ = C.rename τ ∪ D.rename τ := by
  simp only [rename_eq_map, Finset.map_union]

/-- Renaming commutes with deletion of the corresponding literal. -/
@[simp]
theorem rename_erase :
    rename τ (C.erase l) = (C.rename τ).erase (Literal.rename τ l) := by
  simp only [rename_eq_map, Finset.map_erase, Equiv.toEmbedding_apply]

end Clause

/-- Satisfaction of the renamed clause is satisfaction of the original clause after
flipping the same bits of the assignment. Simplify before renaming distributes over
the literals of a concrete clause. -/
@[simp↓]
theorem satisfies_rename :
    Satisfies σ (C.rename τ) ↔ Satisfies (fun v ↦ xor (σ v) (τ v)) C := by
  rw [satisfies_iff, satisfies_iff]
  refine (Literal.rename τ).exists_congr' fun l ↦ ?_
  simp only [Literal.rename_symm, Clause.mem_rename, Literal.rename_rename,
    Literal.rename_fst, Literal.rename_snd, ← Bool.symmDiff_eq_xor]
  exact and_congr_right fun _ ↦ (symmDiff_left_involutive (τ l.1)).eq_iff.symm

/-- The models of a renamed clause set correspond to the original models by pointwise
exclusive or with the renaming assignment. Simplify before the image distributes
over insertions. -/
@[simp↓]
theorem models_image_rename :
    Models σ (Clause.rename τ '' S) ↔ Models (fun v ↦ xor (σ v) (τ v)) S := by
  simp [models_iff]

/-- A change of polarities preserves satisfiability in both directions. -/
@[simp↓]
theorem satisfiable_image_rename : Satisfiable (Clause.rename τ '' S) ↔ Satisfiable S := by
  simp only [satisfiable_iff, models_image_rename]
  simpa only [← Bool.symmDiff_eq_xor, ← Pi.symmDiff_apply] using
    ((symmDiff_left_surjective τ).exists (p := fun σ ↦ Models σ S)).symm

variable [DecidableEq V]

/-- Renaming both the inputs and the conclusion preserves unit derivability. -/
theorem UnitDerivable.rename (h : UnitDerivable S C) (τ : V → Bool) :
    UnitDerivable (Clause.rename τ '' S) (C.rename τ) := by
  induction h with
  | of_mem hC => exact .of_mem (Set.mem_image_of_mem _ hC)
  | unit _ _ hn ihl ihD =>
    rw [Clause.rename_singleton] at ihl
    rw [Clause.rename_erase, Literal.rename_negate]
    exact ihl.unit ihD (by simpa using hn)

end TauCeti.Propositional
