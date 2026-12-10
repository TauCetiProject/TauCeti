/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.Basic
public import TauCeti.LinearAlgebra.LinearPMap.Restrict
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

/-!
# Ordered words of partial linear maps

For a family of partial endomorphisms, `LinearPMap.applyWord` evaluates a finite
word with its rightmost letter acting first. It returns `none` if any required
domain admission fails; an undefined value is distinct from the zero vector.
The vectors admitting a word form the submodule `LinearPMap.wordDomain`.
The bundled partial linear map `LinearPMap.wordPMap` has that domain and action.
For a repeated-letter word, the word domain is exactly `LinearPMap.domainPow`.

A common invariant submodule contains every successfully evaluated word value.
Restriction to that submodule commutes with bundled word formation, including actual domains.
If it is also contained in all generator domains, every word is defined on the submodule.
No density, topology,
or everywhere-defined extension of the generators is assumed. Invariance uses
the `LinearPMap.IsInvariant` predicate.
-/

public section
noncomputable section

namespace LinearPMap

variable {R E I : Type*} [Ring R] [AddCommGroup E] [Module R E]

open Classical in
/-- Evaluate a word of partial endomorphisms, with the rightmost letter acting
first and `none` recording any failed domain admission. -/
def applyWord (S : I → E →ₗ.[R] E) (w : List I) (x : E) : Option E :=
  w.foldrM (fun i y ↦
    if hy : y ∈ (S i).domain then some (S i ⟨y, hy⟩) else none) x

/-- The empty word acts as the identity on every vector. -/
@[simp]
theorem applyWord_nil (S : I → E →ₗ.[R] E) (x : E) : applyWord S [] x = some x := by
  exact List.foldrM_nil

open Classical in
/-- Evaluate a nonempty word by its suffix, then admit the suffix value to the head domain. -/
theorem applyWord_cons (S : I → E →ₗ.[R] E) (i : I) (w : List I) (x : E) :
    applyWord S (i :: w) x = (applyWord S w x).bind fun y ↦
      if hy : y ∈ (S i).domain then some (S i ⟨y, hy⟩) else none := by
  exact List.foldrM_cons

open Classical in
/-- A single letter acts on its operator's domain and is undefined outside it. -/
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

/-- Explicit domain unfolding. Structural word membership is the simp normal form. -/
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

/-- Concatenation acts by first evaluating the suffix, then the prefix,
with a failed domain admission propagating as `none`. -/
theorem applyWord_append (S : I → E →ₗ.[R] E) (u v : List I) (x : E) :
    applyWord S (u ++ v) x = (applyWord S v x).bind (applyWord S u) := by
  classical
  exact List.foldrM_append

/-- A concatenated word admits exactly the suffix vectors whose value admits the prefix. -/
@[simp]
theorem mem_wordDomain_append {S : I → E →ₗ.[R] E} {u v : List I} {x : E} :
    x ∈ wordDomain S (u ++ v) ↔
      ∃ y, applyWord S v x = some y ∧ y ∈ wordDomain S u := by
  rw [mem_wordDomain, applyWord_append]
  cases applyWord S v x with
  | none => simp
  | some y => simp [mem_wordDomain]

/-- Every vector admitted by a concatenated word is admitted by its suffix. -/
theorem wordDomain_append_le (S : I → E →ₗ.[R] E) (u v : List I) :
    wordDomain S (u ++ v) ≤ wordDomain S v := by
  intro x hx
  obtain ⟨y, hy, _⟩ := mem_wordDomain_append.mp hx
  exact mem_wordDomain.mpr ⟨y, hy⟩

/-- Domain membership for a nonempty word is the singleton-prefix case of concatenation. -/
@[simp]
theorem mem_wordDomain_cons {S : I → E →ₗ.[R] E} {i : I} {w : List I} {x : E} :
    x ∈ wordDomain S (i :: w) ↔
      ∃ y, applyWord S w x = some y ∧ y ∈ (S i).domain := by
  simpa only [List.singleton_append, wordDomain_singleton] using
    (mem_wordDomain_append (S := S) (u := [i]) (v := w) (x := x))

/-- Admitting a nonempty word implies admitting its suffix. -/
theorem wordDomain_cons_le (S : I → E →ₗ.[R] E) (i : I) (w : List I) :
    wordDomain S (i :: w) ≤ wordDomain S w :=
  wordDomain_append_le S [i] w

/-- Repeating one letter has exactly the iterated domain of its operator. -/
@[simp]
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

/-- The partial linear map with the actual word domain and the uniquely determined word value. -/
def wordPMap (S : I → E →ₗ.[R] E) (w : List I) : E →ₗ.[R] E where
  domain := wordDomain S w
  toFun :=
    { toFun := fun x : wordDomain S w ↦ Classical.choose (mem_wordDomain.mp x.property)
      map_add' := by
        intro x y
        have h := applyWord_smul_add_smul
          (Classical.choose_spec (mem_wordDomain.mp x.property))
          (Classical.choose_spec (mem_wordDomain.mp y.property)) (1 : R) 1
        apply Option.some.inj
        exact (Classical.choose_spec (mem_wordDomain.mp (x + y).property)).symm.trans
          (by simpa using h)
      map_smul' := by
        intro c x
        have h := applyWord_smul_add_smul
          (Classical.choose_spec (mem_wordDomain.mp x.property)) (applyWord_zero S w) c 0
        apply Option.some.inj
        exact (Classical.choose_spec (mem_wordDomain.mp (c • x).property)).symm.trans
          (by simpa using h) }

/-- The bundled word map has precisely the domain of successful word evaluations. -/
@[simp]
theorem domain_wordPMap (S : I → E →ₗ.[R] E) (w : List I) :
    (wordPMap S w).domain = wordDomain S w := (rfl)

/-- Successful evaluation at a domain vector returns the bundled word-map action. -/
theorem applyWord_eq_some_wordPMap (S : I → E →ₗ.[R] E) (w : List I)
    (x : (wordPMap S w).domain) : applyWord S w x = some (wordPMap S w x) :=
  Classical.choose_spec (mem_wordDomain.mp x.property)

/-- Evaluation agrees with the bundled action after any domain restriction. -/
private theorem applyWord_eq_some_domRestrict_wordPMap (S : I → E →ₗ.[R] E) (w : List I)
    (p : Submodule R E) (x : ((wordPMap S w).domRestrict p).domain) :
    applyWord S w x = some ((wordPMap S w).domRestrict p x) := by
  rw [domRestrict_apply (f := wordPMap S w)
    (x := x) (y := ⟨(x : E), x.property.2⟩) rfl]
  exact applyWord_eq_some_wordPMap S w ⟨x, x.property.2⟩

/-- A successful word evaluation is exactly its bundled action at a vector in the word domain. -/
theorem applyWord_eq_some_iff {S : I → E →ₗ.[R] E} {w : List I} {x y : E} :
    applyWord S w x = some y ↔ ∃ hx : x ∈ (wordPMap S w).domain,
      wordPMap S w ⟨x, hx⟩ = y := by
  constructor
  · intro h
    have hx := mem_wordDomain.mpr ⟨y, h⟩
    refine ⟨hx, ?_⟩
    exact Option.some.inj
      ((applyWord_eq_some_wordPMap S w ⟨x, hx⟩).symm.trans h)
  · rintro ⟨hx, hxy⟩
    exact (applyWord_eq_some_wordPMap S w ⟨x, hx⟩).trans
      (congrArg some hxy)

/-- A word evaluation fails exactly outside its actual word domain. -/
@[simp]
theorem applyWord_eq_none_iff {S : I → E →ₗ.[R] E} {w : List I} {x : E} :
    applyWord S w x = none ↔ x ∉ wordDomain S w := by
  constructor
  · intro h hx
    obtain ⟨y, hy⟩ := mem_wordDomain.mp hx
    rw [h] at hy
    cases hy
  · intro hx
    cases h : applyWord S w x with
    | none => rfl
    | some y => exact (hx (mem_wordDomain.mpr ⟨y, h⟩)).elim

/-- The empty bundled word is the identity on the entire module. -/
@[simp]
theorem wordPMap_nil (S : I → E →ₗ.[R] E) :
    wordPMap S [] = (LinearMap.id : E →ₗ[R] E).toPMap ⊤ := by
  apply LinearPMap.ext (by simp)
  intro x hx hy
  apply Option.some.inj
  simpa using (applyWord_eq_some_wordPMap S [] ⟨x, hx⟩).symm

/-- A singleton bundled word is the original partial operator, with its full domain. -/
@[simp]
theorem wordPMap_singleton (S : I → E →ₗ.[R] E) (i : I) :
    wordPMap S [i] = S i := by
  classical
  apply LinearPMap.ext (by simp)
  intro x hx hy
  apply Option.some.inj
  simpa only [applyWord_singleton, dite_eq_left hy] using
    (applyWord_eq_some_wordPMap S [i] ⟨x, hx⟩).symm

/-- Compute the concatenated domain from the two bundled factors, without its result domain. -/
theorem domain_wordPMap_append (S : I → E →ₗ.[R] E) (u v : List I) :
    (wordPMap S (u ++ v)).domain =
      ((wordPMap S u).domain.comap (wordPMap S v).toFun).map
        (wordPMap S v).domain.subtype := by
  ext x
  rw [domain_wordPMap, Submodule.mem_map]
  constructor
  · intro hx
    obtain ⟨y, hy, hyD⟩ := mem_wordDomain_append.mp hx
    have hxv : x ∈ (wordPMap S v).domain := mem_wordDomain.mpr ⟨y, hy⟩
    refine ⟨⟨x, hxv⟩, ?_, rfl⟩
    rw [Submodule.mem_comap]
    have hvalue : wordPMap S v ⟨x, hxv⟩ = y :=
      Option.some.inj ((applyWord_eq_some_wordPMap S v ⟨x, hxv⟩).symm.trans hy)
    rw [toFun_eq_coe, hvalue]
    exact hyD
  · rintro ⟨z, hz, rfl⟩
    exact mem_wordDomain_append.mpr
      ⟨wordPMap S v z, applyWord_eq_some_wordPMap S v z, hz⟩

/-- Compute a nonempty word's domain from the head and bundled suffix. -/
theorem domain_wordPMap_cons (S : I → E →ₗ.[R] E) (i : I) (w : List I) :
    (wordPMap S (i :: w)).domain =
      ((S i).domain.comap (wordPMap S w).toFun).map (wordPMap S w).domain.subtype := by
  simpa only [List.singleton_append, wordPMap_singleton] using
    domain_wordPMap_append S [i] w

/-- Restricting the suffix to the full concatenated-word domain admits its value to the prefix. -/
theorem wordPMap_append_apply_mem (S : I → E →ₗ.[R] E) (u v : List I)
    (x : ((wordPMap S v).domRestrict (wordDomain S (u ++ v))).domain) :
    (wordPMap S v).domRestrict (wordDomain S (u ++ v)) x ∈ (wordPMap S u).domain := by
  obtain ⟨y, hy, hyD⟩ := mem_wordDomain_append.mp x.property.1
  rw [Option.some.inj
    ((applyWord_eq_some_domRestrict_wordPMap S v _ x).symm.trans hy)]
  exact hyD

/-- Concatenation composes the prefix with the suffix restricted to the full word domain. -/
theorem wordPMap_append (S : I → E →ₗ.[R] E) (u v : List I) :
    wordPMap S (u ++ v) =
      (wordPMap S u).comp ((wordPMap S v).domRestrict (wordDomain S (u ++ v)))
        (wordPMap_append_apply_mem S u v) := by
  apply LinearPMap.ext
  · rw [comp_domain, domRestrict_domain, domain_wordPMap, domain_wordPMap,
      inf_eq_left.mpr (wordDomain_append_le S u v)]
  · intro x hx hy
    rw [comp_apply]
    apply Option.some.inj
    refine (applyWord_eq_some_wordPMap S (u ++ v) ⟨x, hx⟩).symm.trans ?_
    rw [applyWord_append,
      applyWord_eq_some_domRestrict_wordPMap S v (wordDomain S (u ++ v)) ⟨x, hy⟩,
      Option.bind_some]
    exact applyWord_eq_some_wordPMap S u
      ⟨_, wordPMap_append_apply_mem S u v ⟨x, hy⟩⟩

/-- Restricting a suffix to the full word domain admits its value to the head operator. -/
theorem wordPMap_cons_apply_mem (S : I → E →ₗ.[R] E) (i : I) (w : List I)
    (x : ((wordPMap S w).domRestrict (wordDomain S (i :: w))).domain) :
    (wordPMap S w).domRestrict (wordDomain S (i :: w)) x ∈ (S i).domain := by
  simpa only [List.singleton_append, wordPMap_singleton] using
    wordPMap_append_apply_mem S [i] w x

/-- A nonempty word is the singleton-prefix case of bundled concatenation. -/
theorem wordPMap_cons (S : I → E →ₗ.[R] E) (i : I) (w : List I) :
    wordPMap S (i :: w) =
      (S i).comp ((wordPMap S w).domRestrict (wordDomain S (i :: w)))
        (wordPMap_cons_apply_mem S i w) := by
  simpa only [List.singleton_append, wordPMap_singleton] using wordPMap_append S [i] w

/-- A defined word value remains in a common invariant submodule,
without total-domain assumptions. -/
theorem applyWord_mem_of_eq_some {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hinv : ∀ i, (S i).IsInvariant D) {w : List I} {x y : E}
    (hxy : applyWord S w x = some y) (hx : x ∈ D) : y ∈ D := by
  induction w generalizing y with
  | nil =>
      simp only [applyWord_nil, Option.some.injEq] at hxy
      exact hxy ▸ hx
  | cons i w ih =>
      obtain ⟨z, hz, hzDom, hzy⟩ := applyWord_cons_eq_some_iff.mp hxy
      rw [← hzy]
      exact (hinv i).apply_mem ⟨z, hzDom⟩ (ih hz)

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

/-- Every bundled word preserves a common invariant submodule on its actual domain. -/
theorem isInvariant_wordPMap {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hinv : ∀ i, (S i).IsInvariant D) (w : List I) :
    (wordPMap S w).IsInvariant D := by
  rw [isInvariant_iff]
  intro x hx
  exact applyWord_mem_of_eq_some hinv (applyWord_eq_some_wordPMap S w x) hx

/-- If a common invariant submodule lies in every generator domain, the restriction
of each word to it is everywhere defined. -/
theorem wordPMap_restrict_domain_eq_top {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hD : ∀ i, D ≤ (S i).domain) (hinv : ∀ i, (S i).IsInvariant D) (w : List I) :
    ((wordPMap S w).restrict (isInvariant_wordPMap hinv w).apply_mem).domain = ⊤ := by
  apply (restrict_domain_eq_top_iff (isInvariant_wordPMap hinv w).apply_mem).mpr
  exact le_wordDomain hD hinv w

/-- The invariant-submodule restriction evaluates to the original word value in E. -/
private theorem applyWord_eq_some_coe_restrict_wordPMap
    {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hinv : ∀ i, (S i).IsInvariant D) (w : List I)
    (x : ((wordPMap S w).restrict (isInvariant_wordPMap hinv w).apply_mem).domain) :
    applyWord S w (x : D) =
      some (((wordPMap S w).restrict (isInvariant_wordPMap hinv w).apply_mem x : D) : E) := by
  rw [coe_restrict_apply]
  exact applyWord_eq_some_wordPMap S w
    ⟨((x : D) : E), (mem_restrict_domain
      (isInvariant_wordPMap hinv w).apply_mem).mp x.property⟩

/-- Word evaluation on a common invariant submodule agrees with ambient evaluation. -/
theorem applyWord_restrict_eq_some_iff
    {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hinv : ∀ i, (S i).IsInvariant D)
    (w : List I) {x y : D} :
    applyWord (fun i ↦ (S i).restrict (hinv i).apply_mem) w x = some y ↔
      applyWord S w (x : E) = some (y : E) := by
  induction w generalizing x y with
  | nil => simp only [applyWord_nil, Option.some.injEq, Subtype.ext_iff]
  | cons i w ih =>
      rw [applyWord_cons_eq_some_iff, applyWord_cons_eq_some_iff]
      constructor
      · rintro ⟨z, hz, hzDom, hzy⟩
        refine ⟨(z : E), ih.mp hz, (mem_restrict_domain (hinv i).apply_mem).mp hzDom, ?_⟩
        exact (coe_restrict_apply (hinv i).apply_mem ⟨z, hzDom⟩).symm.trans
          (congrArg Subtype.val hzy)
      · rintro ⟨z, hz, hzDom, hzy⟩
        have hzD' : z ∈ D := applyWord_mem_of_eq_some hinv hz x.property
        have hzRestrict : (⟨z, hzD'⟩ : D) ∈ ((S i).restrict (hinv i).apply_mem).domain :=
          (mem_restrict_domain (hinv i).apply_mem).mpr hzDom
        refine ⟨⟨z, hzD'⟩, ih.mpr hz, hzRestrict, ?_⟩
        apply Subtype.ext
        exact (coe_restrict_apply (hinv i).apply_mem ⟨⟨z, hzD'⟩, hzRestrict⟩).trans hzy

/-- Mapping restricted word evaluation into the ambient module preserves successful values
and failures, without a total-domain hypothesis. -/
theorem applyWord_restrict_map
    {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hinv : ∀ i, (S i).IsInvariant D) (w : List I) (x : D) :
    (applyWord (fun i ↦ (S i).restrict (hinv i).apply_mem) w x).map Subtype.val =
      applyWord S w (x : E) := by
  cases hr : applyWord (fun i ↦ (S i).restrict (hinv i).apply_mem) w x with
  | some y =>
      simpa only [Option.map_some] using
        ((applyWord_restrict_eq_some_iff hinv w).mp hr).symm
  | none =>
      cases ha : applyWord S w (x : E) with
      | none => rfl
      | some y =>
          have hyD : y ∈ D := applyWord_mem_of_eq_some hinv ha x.property
          have h := (applyWord_restrict_eq_some_iff hinv w (y := ⟨y, hyD⟩)).mpr ha
          rw [hr] at h
          cases h

/-- Restricting a word equals the full bundled word of the restricted generators. -/
theorem wordPMap_restrict
    {S : I → E →ₗ.[R] E} {D : Submodule R E}
    (hinv : ∀ i, (S i).IsInvariant D) (w : List I) :
    (wordPMap S w).restrict (isInvariant_wordPMap hinv w).apply_mem =
      wordPMap (fun i ↦ (S i).restrict (hinv i).apply_mem) w := by
  apply LinearPMap.ext
  · ext x
    rw [mem_restrict_domain, domain_wordPMap, domain_wordPMap]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := mem_wordDomain.mp hx
      have hyD : y ∈ D := applyWord_mem_of_eq_some hinv hy x.property
      exact mem_wordDomain.mpr
        ⟨⟨y, hyD⟩, (applyWord_restrict_eq_some_iff hinv w).mpr hy⟩
    · intro hx
      obtain ⟨y, hy⟩ := mem_wordDomain.mp hx
      exact mem_wordDomain.mpr
        ⟨(y : E), (applyWord_restrict_eq_some_iff hinv w).mp hy⟩
  · intro x hx hy
    apply Subtype.ext
    apply Option.some.inj
    exact (applyWord_eq_some_coe_restrict_wordPMap hinv w ⟨x, hx⟩).symm.trans
      ((applyWord_restrict_eq_some_iff hinv w).mp
        (applyWord_eq_some_wordPMap (fun i ↦ (S i).restrict (hinv i).apply_mem)
          w ⟨x, hy⟩))

end LinearPMap
