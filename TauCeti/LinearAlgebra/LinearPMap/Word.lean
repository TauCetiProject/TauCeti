/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.Restrict

/-!
# Ordered words of partial linear maps

For a family of partial endomorphisms, `LinearPMap.applyWord` evaluates a finite
word with its rightmost letter acting first. It returns `none` if any required
domain admission fails; an undefined value is distinct from the zero vector.
The vectors admitting a word form the submodule `LinearPMap.wordDomain`.

A common invariant submodule contained in all generator domains admits every
word, with the resulting vector still in that submodule. No density, topology,
or everywhere-defined extension of the generators is assumed. Invariance uses
the existing `LinearPMap.IsInvariant` predicate.

This supplies the partial-word domain/action prerequisite in
SmoothBanachRepresentations §0.3 and UnboundedOperators UO-E02–E03.
-/

public section
noncomputable section

namespace LinearPMap

variable {R E I : Type*} [Ring R] [AddCommGroup E] [Module R E]

open Classical in
/-- Evaluate a word of partial endomorphisms, with the rightmost letter acting
first and `none` recording any failed domain admission. -/
def applyWord (S : I → E →ₗ.[R] E) : List I → E → Option E
  | [], x => some x
  | i :: w, x => (applyWord S w x).bind fun y ↦
      if hy : y ∈ (S i).domain then some (S i ⟨y, hy⟩) else none

/-- The empty word acts as the identity on every vector. -/
@[simp]
theorem applyWord_nil (S : I → E →ₗ.[R] E) (x : E) : applyWord S [] x = some x := by
  simp only [applyWord]

/-- A nonempty word admits a vector exactly when its suffix admits it and the
suffix value belongs to the domain of the head operator. -/
theorem applyWord_cons_eq_some {S : I → E →ₗ.[R] E} {i : I} {w : List I} {x y : E} :
    applyWord S (i :: w) x = some y ↔
      ∃ z, applyWord S w x = some z ∧ ∃ hz : z ∈ (S i).domain, S i ⟨z, hz⟩ = y := by
  classical
  cases hw : applyWord S w x with
  | none => simp [applyWord, hw]
  | some z =>
      by_cases hz : z ∈ (S i).domain <;> simp [applyWord, hw, hz]

/-- Every word admits zero and sends it to zero. -/
@[simp]
theorem applyWord_zero (S : I → E →ₗ.[R] E) (w : List I) :
    applyWord S w 0 = some 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      exact applyWord_cons_eq_some.mpr ⟨0, ih, (S i).domain.zero_mem, (S i).map_zero⟩

/-- A word is linear wherever it is defined: admitting two vectors also admits
each linear combination, with the corresponding linear combination of values. -/
theorem applyWord_linear {S : I → E →ₗ.[R] E} {w : List I} {x y u v : E}
    (hx : applyWord S w x = some u) (hy : applyWord S w y = some v) (a b : R) :
    applyWord S w (a • x + b • y) = some (a • u + b • v) := by
  induction w generalizing x y u v with
  | nil =>
      simp only [applyWord_nil, Option.some.injEq] at hx hy
      subst u
      subst v
      rfl
  | cons i w ih =>
      obtain ⟨p, hp, hpD, hpu⟩ := applyWord_cons_eq_some.mp hx
      obtain ⟨q, hq, hqD, hqv⟩ := applyWord_cons_eq_some.mp hy
      have hpq := ih hp hq
      have hD := (S i).domain.add_mem ((S i).domain.smul_mem a hpD)
        ((S i).domain.smul_mem b hqD)
      refine applyWord_cons_eq_some.mpr ⟨a • p + b • q, hpq, hD, ?_⟩
      have heq : (⟨a • p + b • q, hD⟩ : (S i).domain) =
          a • (⟨p, hpD⟩ : (S i).domain) + b • ⟨q, hqD⟩ := Subtype.ext rfl
      rw [heq, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul, hpu, hqv]

/-- The submodule of vectors to which a finite word can actually be applied. -/
def wordDomain (S : I → E →ₗ.[R] E) (w : List I) : Submodule R E where
  carrier := {x | ∃ y, applyWord S w x = some y}
  zero_mem' := ⟨0, applyWord_zero S w⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by simpa using applyWord_linear hu hv (1 : R) 1⟩
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    exact ⟨c • u, by simpa using applyWord_linear hu (applyWord_zero S w) c 0⟩

/-- A vector belongs to the word domain exactly when evaluation returns a value. -/
@[simp]
theorem mem_wordDomain {S : I → E →ₗ.[R] E} {w : List I} {x : E} :
    x ∈ wordDomain S w ↔ ∃ y, applyWord S w x = some y := by
  rfl

/-- A common invariant submodule contained in all generator domains admits every
word, and the word value remains in that submodule. -/
theorem exists_applyWord_mem {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hD : ∀ i, D ≤ (S i).domain) (hinv : ∀ i, (S i).IsInvariant D)
    {x : E} (hx : x ∈ D) (w : List I) :
    ∃ y, applyWord S w x = some y ∧ y ∈ D := by
  induction w with
  | nil => exact ⟨x, rfl, hx⟩
  | cons i w ih =>
      obtain ⟨y, hy, hyD⟩ := ih
      have hyDom := hD i hyD
      exact ⟨S i ⟨y, hyDom⟩, applyWord_cons_eq_some.mpr ⟨y, hy, hyDom, rfl⟩,
        (hinv i).apply_mem ⟨y, hyDom⟩ hyD⟩

end LinearPMap
