/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.List

/-!
# Comparing word lengths

A bound on the lengths of the images of the generators controls a homomorphism on the
whole group. For a finite source family we take the supremum of those lengths.
It is zero for an empty family and the maximum otherwise.
Applying this in both directions to the identity compares two finite generating families
(Drutu and Kapovich, *Geometric Group Theory*, Exercise 7.83).

We use Mathlib's signed words throughout. In particular a generator may be the identity,
and a finite family may be empty. Successive word prefixes differ by at most one in the
word metric, and finite-index subgroups admit a uniform bound on the distance of group
elements to the subgroup.
-/

public section

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Group.Generators G ι)

/-- A generator has length at most one, since the identity is allowed as a generator. -/
@[to_additive wordLength_val_le_one /-- An additive generator has length at most one. -/]
theorem wordLength_val_le_one (i : ι) : P.wordLength (P.val i) ≤ 1 := by
  simpa [wordProd_singleton] using P.wordLength_wordProd_le [(i, true)]

/-- Distances between successive prefix products of any word are at most one. -/
@[to_additive /-- Distances between successive prefix sums of any word are at most one. -/]
theorem wordLength_inv_wordProd_take_mul_wordProd_take_succ
    (l : List (ι × Bool)) (k : ℕ) :
    P.wordLength ((P.wordProd (l.take k))⁻¹ * P.wordProd (l.take (k + 1))) ≤ 1 := by
  rw [List.take_add_one]
  by_cases hk : k < l.length
  · simp only [List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
      inv_mul_cancel_left]
    exact P.wordLength_wordProd_le [l[k]]
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hk)]

/-- For a finite-index subgroup every element lies within a uniformly bounded word distance
of the subgroup. The bound uses representatives of the left cosets of the inverses. -/
@[to_additive /-- For a finite-index additive subgroup every element lies within a uniformly bounded
word distance of the subgroup. The bound uses representatives of the left cosets of the
negatives. -/]
theorem exists_wordLength_le_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] (g : G) :
    ∃ h ∈ H, P.wordLength (g⁻¹ * h) ≤ ⨆ q : G ⧸ H, P.wordLength q.out := by
  obtain ⟨h, he⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  exact ⟨h, h.property, by
    rw [← he]
    exact Finite.le_ciSup (fun q : G ⧸ H ↦ P.wordLength q.out) (QuotientGroup.mk g⁻¹)⟩

-- List.apply_prod_le_sum_map has no to_additive translation.
/-- A sum of elements of length at most `M` has length at most `M` times the number of summands. -/
theorem _root_.AddGroup.Generators.wordLength_sum_le {A ι : Type*} [AddGroup A]
    (P : AddGroup.Generators A ι) {M : ℕ} {l : List A} (hl : ∀ x ∈ l, P.wordLength x ≤ M) :
    P.wordLength l.sum ≤ M * l.length := by
  refine (List.le_sum_of_subadditive P.wordLength (by simp) P.wordLength_add_le l).trans ?_
  exact (List.sum_le_length_nsmul _ M (by simpa using hl)).trans_eq (by simp [mul_comm])

/-- A product of elements of length at most `M` has length at most `M` times the
number of factors. -/
@[to_additive existing]
theorem wordLength_prod_le {M : ℕ} {l : List G} (hl : ∀ x ∈ l, P.wordLength x ≤ M) :
    P.wordLength l.prod ≤ M * l.length := by
  refine (List.apply_prod_le_sum_map l P.wordLength (by simp) P.wordLength_mul_le).trans ?_
  exact (List.sum_le_length_nsmul _ M (by simpa using hl)).trans_eq (by simp [mul_comm])

/-- If `f` maps each generator of `P` to an element of `Q`-length at most `M`, then
`Q.wordLength (f g) ≤ M * P.wordLength g` for every `g`, even for infinite generating families. -/
@[to_additive wordLength_map_le_mul
/-- If `f` maps each additive generator of `P` to an element of `Q`-length at most `M`, then
`Q.wordLength (f g) ≤ M * P.wordLength g` for every `g`, even for infinite generating families. -/]
theorem wordLength_map_le_mul (Q : Group.Generators H κ) (f : G →* H) {M : ℕ}
    (hf : ∀ i, Q.wordLength (f (P.val i)) ≤ M) (g : G) :
    Q.wordLength (f g) ≤ M * P.wordLength g := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
  -- P.wordProd l is FreeGroup.lift P.val applied to FreeGroup.mk l.
  have heval : P.wordProd l = (l.map fun a => cond a.2 (P.val a.1) (P.val a.1)⁻¹).prod :=
    FreeGroup.lift_mk (f := P.val) (L := l)
  rw [hl.eq, heval, map_list_prod, List.map_map]
  refine (Q.wordLength_prod_le (M := M) ?_).trans_eq (by simp)
  intro x hx
  obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.mp hx
  cases b <;> simpa using hf i

/-- Change of generators with the supremum of the source generator lengths as constant.
Only the source family needs to be finite. The supremum is zero for an empty family
and the maximum otherwise. -/
@[to_additive wordLength_le_iSup_mul_wordLength /-- Change of additive generators with
the supremum of the source generator lengths as constant. It is zero for an empty source
family and the maximum otherwise. -/]
theorem wordLength_le_iSup_mul_wordLength [Finite ι] (Q : Group.Generators G κ) (g : G) :
    Q.wordLength g ≤ (⨆ i, Q.wordLength (P.val i)) * P.wordLength g :=
  P.wordLength_map_le_mul Q (MonoidHom.id G)
    (Finite.le_ciSup (fun j => Q.wordLength (P.val j))) g

/-- There are only finitely many elements of bounded word length over a finite alphabet. -/
@[to_additive /-- There are only finitely many elements of bounded additive word length
over a finite alphabet. -/]
theorem finite_setOf_wordLength_le [Finite ι] (n : ℕ) :
    {g | P.wordLength g ≤ n}.Finite := by
  refine ((List.finite_length_le (ι × Bool) n).image P.wordProd).subset ?_
  intro g hg
  obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).mp hg
  exact ⟨l, hl, rfl⟩

end Group.Generators
