/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Group.WordMetric
import Mathlib.Data.Set.Finite.List

/-!
# Comparing word lengths

A bound on the lengths of the images of the generators controls a homomorphism on the
whole group. For a finite source family we can take the maximum of those lengths.
Applying this in both directions to the identity compares two finite generating families
(Drutu and Kapovich, *Geometric Group Theory*, Exercise 7.83).

We use Mathlib's signed words throughout. In particular a generator may be the identity,
and a finite family may be empty.
-/

public section

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Group.Generators G ι)

/-- A generator has length at most one, since the identity is allowed as a generator. -/
@[to_additive /-- An additive generator has length at most one. -/]
theorem wordLength_val_le_one (i : ι) : P.wordLength (P.val i) ≤ 1 := by
  simpa [wordProd_singleton] using P.wordLength_wordProd_le [(i, true)]

/-- A product of elements of length at most `M` has length at most `M` times the
number of factors. -/
@[to_additive /-- A sum of elements of length at most `M` has length
at most `M` times the number of summands. -/]
theorem wordLength_prod_le {M : ℕ} {l : List G} (hl : ∀ x ∈ l, P.wordLength x ≤ M) :
    P.wordLength l.prod ≤ M * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.prod_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add hl.1 (ih hl.2))

/-- If `f` maps each generator of `P` to an element of `Q`-length at most `M`, then
`Q.wordLength (f g) ≤ M * P.wordLength g` for every `g`, even for infinite generating families. -/
@[to_additive wordLength_map_le_mul
/-- If `f` maps each additive generator of `P` to an element of `Q`-length at most `M`, then
`Q.wordLength (f g) ≤ M * P.wordLength g` for every `g`, even for infinite generating families. -/]
theorem wordLength_map_le_mul (Q : Group.Generators H κ) (f : G →* H) {M : ℕ}
    (hf : ∀ i, Q.wordLength (f (P.val i)) ≤ M) (g : G) :
    Q.wordLength (f g) ≤ M * P.wordLength g := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
  rw [hl.eq, wordProd, lift, FreeGroup.lift_mk, map_list_prod, List.map_map]
  refine (Q.wordLength_prod_le (M := M) ?_).trans_eq (by rw [List.length_map])
  intro x hx
  obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.mp hx
  cases b <;> simpa using hf i

/-- Change of generators with the maximum length of a source generator as constant.
Only the source family needs to be finite. -/
@[to_additive wordLength_le_iSup_mul_wordLength /-- Change of additive generators with
the maximum length of a source generator as constant. -/]
theorem wordLength_le_iSup_mul_wordLength [Finite ι] (Q : Group.Generators G κ) (g : G) :
    Q.wordLength g ≤ (⨆ i, Q.wordLength (P.val i)) * P.wordLength g :=
  P.wordLength_map_le_mul Q (MonoidHom.id G)
    (fun i => le_ciSup (Set.finite_range (fun j => Q.wordLength (P.val j))).bddAbove i) g

/-- There are only finitely many elements of bounded word length over a finite alphabet. -/
@[to_additive /-- There are only finitely many elements of bounded additive word length
over a finite alphabet. -/]
theorem finite_setOf_wordLength_le [Finite ι] (n : ℕ) :
    {g | P.wordLength g ≤ n}.Finite := by
  simpa only [Set.image, Set.mem_ofPred_eq, wordLength_le_iff] using
    (List.finite_length_le (ι × Bool) n).image P.wordProd

end Group.Generators
