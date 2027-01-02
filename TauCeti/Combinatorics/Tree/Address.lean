/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Monoid
import Mathlib.Data.List.Induction

/-!
# Ulam–Harris addresses and pruning

A degree function `d : List ℕ → ℕ∞` prescribes a finite or infinite number of children at every word
of natural numbers. The words that it reaches from the root, its *addresses*, are the vertices of a
plane tree: the root is `[]` and the children of the vertex `u` are `u ++ [j]` for the natural
numbers `j` with `1 ≤ j ≤ d u`. The degree function is *canonical* when `d (u ++ [j]) = 0` unless
`1 ≤ j ≤ d u`, and pruning replaces a degree function by the canonical one with the same addresses
and the same degrees there.

This file contains the combinatorial rules only. The rules for degree functions with values in `ℕ`
are deduced from these in `TauCeti.Combinatorics.Tree.LocallyFinite`, and the topology of the space
of canonical degree functions is the subject of `TauCeti.Combinatorics.Tree.Extended`.

## Main definitions

* `TauCeti.IsExtendedCanonical d`: `d` vanishes at each child index outside its parent's bounds.
* `TauCeti.ExtendedTree`: the canonical degree functions.
* `TauCeti.IsExtendedAddress d u`: every letter `j` of `u` lies between `1` and the degree of the
  prefix before it.
* `TauCeti.extendedPrune d`: the canonical degree function that agrees with `d` on the addresses of
  `d` and vanishes elsewhere.

## Main statements

* `TauCeti.isExtendedAddress_append` and `TauCeti.isExtendedAddress_append_singleton`: the prefix
  and child rules for addresses.
* `TauCeti.isExtendedAddress_iff_of_forall_prefix_eq`: whether `u` is an address is determined by
  the degrees at the addresses among its proper prefixes.
* `TauCeti.isExtendedAddress_extendedPrune` and `TauCeti.extendedPrune_eq_self`: pruning preserves
  addresses and is the identity on canonical degree functions.
* `TauCeti.extendedPrune_eq_extendedPrune_iff`: two degree functions have the same pruning exactly
  when they agree on the addresses of the first one.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), 103–252, §6.
-/

public section

namespace TauCeti

/-! ### Canonical degree functions and addresses -/

/-- A degree function `d : List ℕ → ℕ∞` is canonical when `d (u ++ [j]) = 0` whenever
`j = 0` or `j > d u`. This condition applies at every word `u`. -/
def IsExtendedCanonical (d : List ℕ → ℕ∞) : Prop :=
  ∀ (u : List ℕ) (j : ℕ), ¬(1 ≤ j ∧ (j : ℕ∞) ≤ d u) → d (u ++ [j]) = 0

/-- A field is canonical exactly when it vanishes at each child index outside its parent's
bounds. -/
theorem isExtendedCanonical_iff {d : List ℕ → ℕ∞} :
    IsExtendedCanonical d ↔
      ∀ (u : List ℕ) (j : ℕ), ¬(1 ≤ j ∧ (j : ℕ∞) ≤ d u) → d (u ++ [j]) = 0 := by
  rw [IsExtendedCanonical]

/-- Plane trees with finite or infinite degrees, as canonical Ulam–Harris degree functions. The
vertex `u` has the children `u ++ [j]` for the natural numbers `j` with `1 ≤ j ≤ d u`, and `d`
vanishes off the vertices. The topology is that of pointwise convergence of degrees, for the order
topology on `ℕ∞`. -/
abbrev ExtendedTree : Type := {d : List ℕ → ℕ∞ // IsExtendedCanonical d}

/-- `u` is the address of a vertex for the degree function `d`: every letter `j` of `u` lies
between `1` and the degree, possibly infinite, of the prefix before it. -/
def IsExtendedAddress (d : List ℕ → ℕ∞) : List ℕ → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ (j : ℕ∞) ≤ d [] ∧ IsExtendedAddress (fun v ↦ d (j :: v)) u

/-- The root `[]` is an address of every degree function. -/
@[simp] theorem isExtendedAddress_nil (d : List ℕ → ℕ∞) : IsExtendedAddress d [] := by
  rw [IsExtendedAddress]
  trivial

/-- `j :: u` is an address of `d` exactly when `1 ≤ j ≤ d []` and `u` is an address of the degree
function of the subtree at `[j]`. -/
@[simp] theorem isExtendedAddress_cons (d : List ℕ → ℕ∞) (j : ℕ) (u : List ℕ) :
    IsExtendedAddress d (j :: u) ↔
      1 ≤ j ∧ (j : ℕ∞) ≤ d [] ∧ IsExtendedAddress (fun v ↦ d (j :: v)) u := by
  rw [IsExtendedAddress]

instance (d : List ℕ → ℕ∞) : ∀ u, Decidable (IsExtendedAddress d u)
  | [] => isTrue (isExtendedAddress_nil d)
  | j :: u =>
    have : Decidable (IsExtendedAddress (fun v ↦ d (j :: v)) u) :=
      instDecidableIsExtendedAddress _ u
    decidable_of_iff' _ (isExtendedAddress_cons d j u)

/-- `u ++ v` is an address of `d` exactly when `u` is an address of `d` and `v` is an address of
the degree function of the subtree at `u`. -/
theorem isExtendedAddress_append (d : List ℕ → ℕ∞) (u v : List ℕ) :
    IsExtendedAddress d (u ++ v) ↔
      IsExtendedAddress d u ∧ IsExtendedAddress (fun w ↦ d (u ++ w)) v := by
  induction u generalizing d with
  | nil => simp
  | cons k u ih => simp only [List.cons_append, isExtendedAddress_cons, ih, and_assoc]

/-- The addresses of a degree function are closed under taking prefixes. -/
theorem IsExtendedAddress.of_append {d : List ℕ → ℕ∞} {u v : List ℕ}
    (h : IsExtendedAddress d (u ++ v)) : IsExtendedAddress d u :=
  ((isExtendedAddress_append d u v).1 h).1

/-- `u ++ [j]` is an address of `d` exactly when `u` is one and `1 ≤ j ≤ d u`: the last letter is
checked against the degree of the prefix before it. -/
@[simp] theorem isExtendedAddress_append_singleton (d : List ℕ → ℕ∞) (u : List ℕ) (j : ℕ) :
    IsExtendedAddress d (u ++ [j]) ↔ IsExtendedAddress d u ∧ 1 ≤ j ∧ (j : ℕ∞) ≤ d u := by
  simp [isExtendedAddress_append]

/-- If `d` has the value of `d'` at every address of `d'` that is a proper prefix of `u`, then `u`
is an address of both degree functions or of neither. -/
theorem isExtendedAddress_iff_of_forall_prefix_eq {d d' : List ℕ → ℕ∞} {u : List ℕ}
    (h : ∀ v, v <+: u → v ≠ u → IsExtendedAddress d' v → d v = d' v) :
    IsExtendedAddress d u ↔ IsExtendedAddress d' u := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u j ih =>
    have hu : u <+: u ++ [j] := List.prefix_append u [j]
    have hprefix : IsExtendedAddress d u ↔ IsExtendedAddress d' u := by
      refine ih fun v hv _ ↦ h v (hv.trans hu) ?_
      intro heq
      simpa [heq] using hv.length_le
    simp only [isExtendedAddress_append_singleton, hprefix]
    by_cases hd : IsExtendedAddress d' u
    · rw [h u hu (by simp) hd]
    · simp [hd]

/-- A canonical degree function vanishes off its addresses. -/
theorem IsExtendedCanonical.eq_zero_of_not_isExtendedAddress {d : List ℕ → ℕ∞}
    (hd : IsExtendedCanonical d) {u : List ℕ} (hu : ¬IsExtendedAddress d u) : d u = 0 := by
  induction u using List.reverseRecOn with
  | nil => exact absurd (isExtendedAddress_nil d) hu
  | append_singleton u j ih =>
    refine hd u j fun hj ↦ hu ?_
    by_cases hu' : IsExtendedAddress d u
    · exact (isExtendedAddress_append_singleton d u j).2 ⟨hu', hj⟩
    · have hj0 : (j : ℕ∞) ≤ 0 := ih hu' ▸ hj.2
      exact (Nat.not_succ_le_zero _ (hj.1.trans (by exact_mod_cast hj0))).elim

/-! ### Pruning -/

/-- Keeping the values of `d` on its addresses and setting it to `0` elsewhere gives a canonical
degree function. -/
theorem isExtendedCanonical_ite_isExtendedAddress (d : List ℕ → ℕ∞) :
    IsExtendedCanonical (fun u ↦ if IsExtendedAddress d u then d u else 0) := by
  intro u j hj
  have h : ¬IsExtendedAddress d (u ++ [j]) := by
    rw [isExtendedAddress_append_singleton]
    rintro ⟨hu, h1, h2⟩
    exact hj ⟨h1, by simpa [hu] using h2⟩
  simp [h]

/-- The tree of the addresses of `d`, with the degrees that `d` gives them: the canonical degree
function that agrees with `d` on the addresses of `d` and vanishes elsewhere. -/
def extendedPrune (d : List ℕ → ℕ∞) : ExtendedTree :=
  ⟨fun u ↦ if IsExtendedAddress d u then d u else 0, isExtendedCanonical_ite_isExtendedAddress d⟩

/-- The degrees of `extendedPrune d` are those of `d` on the addresses of `d`, and `0`
elsewhere. -/
@[simp] theorem val_extendedPrune_apply (d : List ℕ → ℕ∞) (u : List ℕ) :
    (extendedPrune d).val u = if IsExtendedAddress d u then d u else 0 := by
  rw [extendedPrune]

/-- `extendedPrune d` has the same addresses as `d`. -/
@[simp] theorem isExtendedAddress_extendedPrune (d : List ℕ → ℕ∞) (u : List ℕ) :
    IsExtendedAddress (extendedPrune d).val u ↔ IsExtendedAddress d u :=
  isExtendedAddress_iff_of_forall_prefix_eq fun v _ _ hv ↦ by
    rw [val_extendedPrune_apply]
    simp [hv]

/-- `extendedPrune` is the identity on canonical degree functions. -/
@[simp] theorem IsExtendedCanonical.val_extendedPrune {d : List ℕ → ℕ∞}
    (hd : IsExtendedCanonical d) : (extendedPrune d).val = d := by
  funext u
  rw [val_extendedPrune_apply, ite_eq_left_iff]
  exact fun hu ↦ (hd.eq_zero_of_not_isExtendedAddress hu).symm

/-- Pruning an extended tree gives it back. -/
@[simp] theorem extendedPrune_eq_self (T : ExtendedTree) : extendedPrune T.val = T :=
  Subtype.ext T.property.val_extendedPrune

/-- Two degree functions give the same tree exactly when they agree on the addresses of the first
one. They then have the same addresses. -/
theorem extendedPrune_eq_extendedPrune_iff {d d' : List ℕ → ℕ∞} :
    extendedPrune d = extendedPrune d' ↔ ∀ u, IsExtendedAddress d u → d u = d' u := by
  constructor
  · intro h u hu
    have hu' : IsExtendedAddress d' u := by
      rwa [← isExtendedAddress_extendedPrune, ← h, isExtendedAddress_extendedPrune]
    simpa [hu, hu'] using congrArg (fun T : ExtendedTree ↦ T.val u) h
  · intro h
    have haddr (u : List ℕ) : IsExtendedAddress d u ↔ IsExtendedAddress d' u :=
      (isExtendedAddress_iff_of_forall_prefix_eq fun v _ _ hv ↦ (h v hv).symm).symm
    ext u
    simp only [val_extendedPrune_apply]
    exact if_ctx_congr (haddr u) (fun hu ↦ h u ((haddr u).2 hu)) (fun _ ↦ rfl)

end TauCeti
