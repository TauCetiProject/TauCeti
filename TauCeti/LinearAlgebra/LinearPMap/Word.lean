/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.Restrict
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

/-!
# Ordered words of partial linear maps

For a family of partial endomorphisms, `LinearPMap.applyWord` evaluates a finite
word with its rightmost letter acting first. It returns `none` if any required
domain admission fails; an undefined value is distinct from the zero vector.
The vectors admitting a word form the submodule `LinearPMap.wordDomain`.
For a repeated-letter word, this is exactly the existing `LinearPMap.domainPow`.

A common invariant submodule contained in all generator domains admits every
word, with the resulting vector still in that submodule. No density, topology,
or everywhere-defined extension of the generators is assumed. Invariance uses
the existing `LinearPMap.IsInvariant` predicate.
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

open Classical in
/-- Evaluate a nonempty word by its suffix, then admit the suffix value to the head domain. -/
theorem applyWord_cons (S : I → E →ₗ.[R] E) (i : I) (w : List I) (x : E) :
    applyWord S (i :: w) x = (applyWord S w x).bind fun y ↦
      if hy : y ∈ (S i).domain then some (S i ⟨y, hy⟩) else none := by
  simp only [applyWord]

open Classical in
/-- A single letter acts on its operator's domain and is undefined outside it. -/
@[simp]
theorem applyWord_singleton (S : I → E →ₗ.[R] E) (i : I) (x : E) :
    applyWord S [i] x = if hx : x ∈ (S i).domain then some (S i ⟨x, hx⟩) else none := by
  simp only [applyWord_cons, applyWord_nil, Option.bind_some]

/-- A nonempty word admits a vector exactly when its suffix admits it and the
suffix value belongs to the domain of the head operator. -/
@[simp]
theorem applyWord_cons_eq_some_iff {S : I → E →ₗ.[R] E} {i : I} {w : List I} {x y : E} :
    applyWord S (i :: w) x = some y ↔
      ∃ z, applyWord S w x = some z ∧ ∃ hz : z ∈ (S i).domain, S i ⟨z, hz⟩ = y := by
  classical
  cases hw : applyWord S w x with
  | none => simp [applyWord_cons, hw]
  | some z =>
      by_cases hz : z ∈ (S i).domain <;> simp [applyWord_cons, hw, hz]

/-- Failed evaluation means that the suffix fails or its value is outside the head domain. -/
@[simp]
theorem applyWord_cons_eq_none_iff {S : I → E →ₗ.[R] E} {i : I} {w : List I} {x : E} :
    applyWord S (i :: w) x = none ↔ applyWord S w x = none ∨
      ∃ z, applyWord S w x = some z ∧ z ∉ (S i).domain := by
  classical
  cases hw : applyWord S w x with
  | none => simp [applyWord_cons, hw]
  | some z => by_cases hz : z ∈ (S i).domain <;> simp [applyWord_cons, hw, hz]

/-- Every word admits zero and sends it to zero. -/
@[simp]
theorem applyWord_zero (S : I → E →ₗ.[R] E) (w : List I) :
    applyWord S w 0 = some 0 := by
  induction w with
  | nil => exact applyWord_nil S 0
  | cons i w ih =>
      exact applyWord_cons_eq_some_iff.mpr ⟨0, ih, (S i).domain.zero_mem, (S i).map_zero⟩

/-- A word is linear wherever it is defined: admitting two vectors also admits
each linear combination, with the corresponding linear combination of values. -/
theorem applyWord_smul_add_smul {S : I → E →ₗ.[R] E} {w : List I} {x y u v : E}
    (hx : applyWord S w x = some u) (hy : applyWord S w y = some v) (a b : R) :
    applyWord S w (a • x + b • y) = some (a • u + b • v) := by
  induction w generalizing x y u v with
  | nil =>
      simp only [applyWord_nil, Option.some.injEq] at hx hy
      subst u
      subst v
      exact applyWord_nil S (a • x + b • y)
  | cons i w ih =>
      obtain ⟨p, hp, hpD, hpu⟩ := applyWord_cons_eq_some_iff.mp hx
      obtain ⟨q, hq, hqD, hqv⟩ := applyWord_cons_eq_some_iff.mp hy
      have hpq := ih hp hq
      have hD := (S i).domain.add_mem ((S i).domain.smul_mem a hpD)
        ((S i).domain.smul_mem b hqD)
      refine applyWord_cons_eq_some_iff.mpr ⟨a • p + b • q, hpq, hD, ?_⟩
      have heq : (⟨a • p + b • q, hD⟩ : (S i).domain) =
          a • (⟨p, hpD⟩ : (S i).domain) + b • ⟨q, hqD⟩ := Subtype.ext rfl
      rw [heq, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul, hpu, hqv]

/-- The submodule of vectors to which a finite word can actually be applied. -/
def wordDomain (S : I → E →ₗ.[R] E) (w : List I) : Submodule R E where
  carrier := {x | ∃ y, applyWord S w x = some y}
  zero_mem' := ⟨0, applyWord_zero S w⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by simpa using applyWord_smul_add_smul hu hv (1 : R) 1⟩
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    exact ⟨c • u, by simpa using applyWord_smul_add_smul hu (applyWord_zero S w) c 0⟩

/-- A vector belongs to the word domain exactly when evaluation returns a value. -/
@[simp]
theorem mem_wordDomain {S : I → E →ₗ.[R] E} {w : List I} {x : E} :
    x ∈ wordDomain S w ↔ ∃ y, applyWord S w x = some y := by
  rfl

/-- Every vector lies in the empty word's domain. -/
@[simp]
theorem wordDomain_nil (S : I → E →ₗ.[R] E) : wordDomain S [] = ⊤ := by
  ext x
  simp [mem_wordDomain]

/-- A single letter has exactly the domain of its partial operator. -/
@[simp]
theorem wordDomain_singleton (S : I → E →ₗ.[R] E) (i : I) :
    wordDomain S [i] = (S i).domain := by
  classical
  ext x
  by_cases hx : x ∈ (S i).domain <;> simp [mem_wordDomain, applyWord_singleton, hx]

/-- Domain membership for a nonempty word is suffix admission followed by head admission. -/
theorem mem_wordDomain_cons {S : I → E →ₗ.[R] E} {i : I} {w : List I} {x : E} :
    x ∈ wordDomain S (i :: w) ↔
      ∃ y, applyWord S w x = some y ∧ y ∈ (S i).domain := by
  rw [mem_wordDomain]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, hy, hyD, _⟩ := applyWord_cons_eq_some_iff.mp hu
    exact ⟨y, hy, hyD⟩
  · rintro ⟨y, hy, hyD⟩
    exact ⟨S i ⟨y, hyD⟩, applyWord_cons_eq_some_iff.mpr ⟨y, hy, hyD, rfl⟩⟩

/-- Admitting a nonempty word implies admitting its suffix. -/
theorem wordDomain_cons_le (S : I → E →ₗ.[R] E) (i : I) (w : List I) :
    wordDomain S (i :: w) ≤ wordDomain S w := by
  intro x hx
  obtain ⟨y, hy, _⟩ := mem_wordDomain_cons.mp hx
  exact mem_wordDomain.mpr ⟨y, hy⟩

/-- Concatenation acts by first evaluating the suffix, then the prefix,
with a failed domain admission propagating as `none`. -/
theorem applyWord_append (S : I → E →ₗ.[R] E) (u v : List I) (x : E) :
    applyWord S (u ++ v) x = (applyWord S v x).bind (applyWord S u) := by
  classical
  induction u with
  | nil => simp [applyWord_nil]
  | cons i u ih => simp only [List.cons_append, applyWord_cons, ih, Option.bind_assoc]

/-- Repeating one letter has exactly the native iterated domain of its operator. -/
theorem wordDomain_replicate (S : I → E →ₗ.[R] E) (i : I) (n : ℕ) :
    wordDomain S (List.replicate n i) = (S i).domainPow n := by
  classical
  induction n with
  | zero => simp only [List.replicate_zero, wordDomain_nil, domainPow_zero]
  | succ n ih =>
      ext x
      rw [mem_wordDomain, mem_domainPow_succ, List.replicate_succ', applyWord_append]
      by_cases hx : x ∈ (S i).domain
      · have hstep : applyWord S [i] x = some (S i ⟨x, hx⟩) :=
          applyWord_cons_eq_some_iff.mpr ⟨x, applyWord_nil S x, hx, rfl⟩
        rw [hstep, Option.bind_some, ← mem_wordDomain, ih]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
      · have hstep : applyWord S [i] x = none := by simp [applyWord_singleton, hx]
        simp [hstep, hx]

/-- A common invariant submodule contained in all generator domains admits every
word, and the word value remains in that submodule. -/
theorem exists_applyWord_mem {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hD : ∀ i, D ≤ (S i).domain) (hinv : ∀ i, (S i).IsInvariant D)
    {x : E} (hx : x ∈ D) (w : List I) :
    ∃ y, applyWord S w x = some y ∧ y ∈ D := by
  induction w with
  | nil => exact ⟨x, applyWord_nil S x, hx⟩
  | cons i w ih =>
      obtain ⟨y, hy, hyD⟩ := ih
      have hyDom := hD i hyD
      exact ⟨S i ⟨y, hyDom⟩, applyWord_cons_eq_some_iff.mpr ⟨y, hy, hyDom, rfl⟩,
        (hinv i).apply_mem ⟨y, hyDom⟩ hyD⟩

/-- A common invariant submodule contained in all generator domains lies in every word domain. -/
theorem le_wordDomain {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hD : ∀ i, D ≤ (S i).domain) (hinv : ∀ i, (S i).IsInvariant D) (w : List I) :
    D ≤ wordDomain S w := by
  intro x hx
  obtain ⟨y, hy, _⟩ := exists_applyWord_mem hD hinv hx w
  exact mem_wordDomain.mpr ⟨y, hy⟩

end LinearPMap
