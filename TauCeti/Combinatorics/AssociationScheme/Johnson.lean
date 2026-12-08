/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic
public import Mathlib.Data.Set.PowersetCard
public import TauCeti.Combinatorics.SetFamily.InclusionMatrix
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Combinatorics.SetFamily.ConstantWeight
import TauCeti.Data.Finset.Equiv
import TauCeti.Data.Set.PowersetCard

/-!
# The Johnson association scheme

The Johnson relations on the `k`-element subsets of a ground type classify a pair by
`k - |A ∩ B|`, the number of replacements needed to turn one subset into the other.
If the finite ground type has at least `2 * k` elements, these relations form a symmetric
association scheme with `k` classes. Its class `i` has valency
`k.choose i * (Fintype.card α - k).choose i`.

Permutations of the ground type preserve the relations and act transitively on pairs in
each class; this makes the intersection counts independent of the chosen pair. These
relations provide the adjacency matrices whose spectra are the Eberlein values.

The eigenspaces come from the filtration `U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_k` of the functions on the
`k`-sets, where `U_j` is spanned by the indicators `T.containsVec k` of the `k`-sets containing
a `j`-set `T`. The value of `A_i (T.containsVec k)` at `B` counts the `k`-sets containing `T` in
class `i` from `B`, and by symmetry this count depends only on `#(T ∩ B)`. Expanding a function of
`T ∩ B` over the subsets of `T` shows that every adjacency matrix `A_i` maps each `U_j` into
itself and acts on `U_(j + 1) / U_j` as multiplication by a scalar that depends only on `i` and
`j`.

## Main results

* `TauCeti.isAssocScheme_johnsonRel_iff`: the Johnson relations on the `k`-sets form a scheme
  exactly when the ground type has at least `2 * k` elements.
* `TauCeti.valency_johnsonRel`: the valencies are `C(k, i) C(n - k, i)`.
* `TauCeti.adjMat_johnsonRel_mulVec_mem_span_containsVec`: each `A_i` maps `U_j` into itself.
* `TauCeti.exists_adjMat_johnsonRel_mulVec_sub_smul_mem_span_containsVec`: each `A_i` acts on
  `U_(j + 1) / U_j` as a scalar.

## References

* C. Godsil, *Association Schemes*, lecture notes, 2010, Example 1.1.1.
* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), §4.2.
-/

public section

open Finset Matrix

namespace TauCeti

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}

/-- The Johnson class of two `k`-element subsets is the number of elements to replace,
`k - |A ∩ B|`. The definition makes sense without any bound on the ground type. -/
def johnsonRel (A B : Set.powersetCard α k) : Fin (k + 1) :=
  ⟨k - #(A.val ∩ B.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- The natural-number value of a Johnson class. -/
@[simp]
theorem johnsonRel_val (A B : Set.powersetCard α k) :
    (johnsonRel A B).val = k - #(A.val ∩ B.val) :=
  (rfl)

/-- The Johnson class counts the elements removed from the first subset. -/
theorem johnsonRel_val_eq_card_sdiff (A B : Set.powersetCard α k) :
    (johnsonRel A B).val = #(A.val \ B.val) := by
  have h := card_sdiff_add_card_inter A.val B.val
  rw [A.property] at h
  simp only [johnsonRel_val]
  omega

/-- Johnson classes are symmetric. -/
theorem johnsonRel_comm (A B : Set.powersetCard α k) : johnsonRel A B = johnsonRel B A := by
  apply Fin.ext
  simp only [johnsonRel_val, inter_comm]

/-- The diagonal is exactly Johnson class zero. -/
@[simp]
theorem johnsonRel_eq_zero_iff (A B : Set.powersetCard α k) : johnsonRel A B = 0 ↔ A = B := by
  rw [Fin.ext_iff, johnsonRel_val_eq_card_sdiff, Fin.val_zero, card_eq_zero,
    sdiff_eq_empty_iff_subset]
  exact (Set.powersetCard.eq_iff_subset).symm

/-- The Johnson class of a subset with itself is zero. -/
@[simp]
theorem johnsonRel_self (A : Set.powersetCard α k) : johnsonRel A A = 0 :=
  (johnsonRel_eq_zero_iff A A).mpr rfl

/-- A Johnson class determines the intersection cardinality. -/
theorem johnsonRel_eq_iff_card_inter (A B : Set.powersetCard α k) (i : Fin (k + 1)) :
    johnsonRel A B = i ↔ #(A.val ∩ B.val) = k - i.val := by
  have h : #(A.val ∩ B.val) ≤ #A.val := card_le_card inter_subset_left
  rw [A.property] at h
  rw [Fin.ext_iff, johnsonRel_val]
  have hi := i.isLt
  omega

/-- An embedding of ground types preserves Johnson classes. -/
@[simp]
theorem johnsonRel_map (f : α ↪ β) (A B : Set.powersetCard α k) :
    johnsonRel (Set.powersetCard.map k f A) (Set.powersetCard.map k f B) = johnsonRel A B := by
  apply Fin.ext
  simp only [johnsonRel_val, Set.powersetCard.val_map, ← map_inter, card_map]

/-- Two pairs in the same Johnson class differ by a permutation of the ground type. -/
theorem exists_perm_map_eq_of_johnsonRel_eq
    (A B A' B' : Set.powersetCard α k) (h : johnsonRel A B = johnsonRel A' B') :
    ∃ σ : Equiv.Perm α,
      Set.powersetCard.map k σ.toEmbedding A = A' ∧
      Set.powersetCard.map k σ.toEmbedding B = B' := by
  have hinter : #(A.val ∩ B.val) = #(A'.val ∩ B'.val) := by
    have h₁ := (johnsonRel_eq_iff_card_inter A B (johnsonRel A' B')).mp h
    have h₂ := (johnsonRel_eq_iff_card_inter A' B' (johnsonRel A' B')).mp rfl
    omega
  obtain ⟨σ, hA, hB⟩ := exists_perm_map_eq_and_map_eq
    (A.property.trans A'.property.symm) (B.property.trans B'.property.symm) hinter
  exact ⟨σ, Subtype.ext hA, Subtype.ext hB⟩

section Finite

variable [Fintype α]

/-- Every Johnson sphere has the usual product of binomial coefficients as its size. -/
theorem card_filter_johnsonRel (A : Set.powersetCard α k) (i : Fin (k + 1)) :
    #{B : Set.powersetCard α k | johnsonRel A B = i} =
      k.choose i.val * (Fintype.card α - k).choose i.val := by
  have hcount : #{B : Set.powersetCard α k | johnsonRel A B = i} =
      #((univ.powersetCard k).filter fun B ↦ #(B \ A.val) = i.val) := by
    refine card_bij (fun B _ ↦ B.val) ?_ ?_ ?_
    · intro B hB
      rw [mem_filter, mem_powersetCard_univ]
      refine ⟨B.property, ?_⟩
      have h := congrArg Fin.val (mem_filter.mp hB).2
      rwa [johnsonRel_comm, johnsonRel_val_eq_card_sdiff] at h
    · intro B _ C _ h
      exact Subtype.ext h
    · intro B hB
      obtain ⟨hBk, hBi⟩ := mem_filter.mp hB
      let C : Set.powersetCard α k := ⟨B, mem_powersetCard_univ.mp hBk⟩
      refine ⟨C, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [johnsonRel_comm, Fin.ext_iff, johnsonRel_val_eq_card_sdiff]
      exact hBi
  rw [hcount, card_filter_powersetCard_card_sdiff_eq_choose_mul_choose
    (subset_univ _) A.property, card_univ]

/-- If there is room for two disjoint `k`-sets, every class occurs in every row. -/
theorem exists_johnsonRel_eq (hn : 2 * k ≤ Fintype.card α)
    (A : Set.powersetCard α k) (i : Fin (k + 1)) : ∃ B, johnsonRel A B = i := by
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hpos : 0 < #{B : Set.powersetCard α k | johnsonRel A B = i} := by
    rw [card_filter_johnsonRel]
    exact Nat.mul_pos (Nat.choose_pos hi) (Nat.choose_pos (by omega))
  obtain ⟨B, hB⟩ := card_pos.mp hpos
  exact ⟨B, (mem_filter.mp hB).2⟩

omit [DecidableEq α] in
/-- Counting `k`-sets is invariant under a permutation of the ground type. -/
private theorem card_filter_map_perm (σ : Equiv.Perm α) (p : Set.powersetCard α k → Prop)
    [DecidablePred p] :
    #{C | p (Set.powersetCard.map k σ.toEmbedding C)} = #{C | p C} := by
  let e : Set.powersetCard α k ≃ Set.powersetCard α k :=
    σ.finsetCongr.subtypeEquiv (by intro s; simp)
  have he (C : Set.powersetCard α k) : e C = Set.powersetCard.map k σ.toEmbedding C :=
    Subtype.ext (by simp only [e, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply,
      Set.powersetCard.val_map])
  exact card_equiv e fun C => by simp [he]

/-- Johnson intersection counts depend only on the class of the pair. -/
theorem card_filter_johnsonRel_and_eq_of_johnsonRel_eq (i j : Fin (k + 1))
    (A B A' B' : Set.powersetCard α k) (h : johnsonRel A B = johnsonRel A' B') :
    #{C | johnsonRel A C = i ∧ johnsonRel C B = j} =
      #{C | johnsonRel A' C = i ∧ johnsonRel C B' = j} := by
  obtain ⟨σ, hA, hB⟩ := exists_perm_map_eq_of_johnsonRel_eq A B A' B' h
  rw [eq_comm, ← card_filter_map_perm σ]
  simp only [← hA, ← hB, johnsonRel_map]

/-- The Johnson relations form a symmetric association scheme whenever `2 * k ≤ |α|`. -/
theorem isAssocScheme_johnsonRel (hn : 2 * k ≤ Fintype.card α) :
    IsAssocScheme (johnsonRel (α := α) (k := k)) where
  rel_eq_zero_iff := johnsonRel_eq_zero_iff
  rel_comm := johnsonRel_comm
  exists_rel_eq i := by
    obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k) (by
      simp only [card_univ]
      omega)
    let A' : Set.powersetCard α k := ⟨A, hA⟩
    obtain ⟨B, hB⟩ := exists_johnsonRel_eq hn A' i
    exact ⟨A', B, hB⟩
  card_eq := card_filter_johnsonRel_and_eq_of_johnsonRel_eq

/-- The Johnson relations form a scheme exactly when the ground type has at least
`2 * k` elements. -/
@[simp]
theorem isAssocScheme_johnsonRel_iff :
    IsAssocScheme (johnsonRel (α := α) (k := k)) ↔ 2 * k ≤ Fintype.card α := by
  refine ⟨fun h ↦ ?_, isAssocScheme_johnsonRel⟩
  obtain ⟨A, B, hAB⟩ := h.exists_rel_eq ⟨k, Nat.lt_succ_self k⟩
  have hinter := (johnsonRel_eq_iff_card_inter A B ⟨k, Nat.lt_succ_self k⟩).mp hAB
  have hunion := card_union_add_card_inter A.val B.val
  have hle := card_le_univ (A.val ∪ B.val)
  rw [A.property, B.property] at hunion
  simp only [Nat.sub_self] at hinter
  omega

/-- The averaged Johnson valencies are the sphere sizes as soon as a `k`-subset exists;
the relation need not have all its classes nonempty. -/
theorem valency_johnsonRel (hk : k ≤ Fintype.card α) (i : Fin (k + 1)) :
    valency (johnsonRel (α := α) (k := k)) i =
      (k.choose i.val * (Fintype.card α - k).choose i.val : ℕ) := by
  have hpos : 0 < Fintype.card (Set.powersetCard α k) := by
    rw [Set.powersetCard.fintypeCard]
    exact Nat.choose_pos hk
  have hne : (Fintype.card (Set.powersetCard α k) : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  apply (mul_left_cancel₀ hne)
  rw [card_mul_valency]
  have hcount : #{p : Set.powersetCard α k × Set.powersetCard α k | johnsonRel p.1 p.2 = i} =
      Fintype.card (Set.powersetCard α k) *
        (k.choose i.val * (Fintype.card α - k).choose i.val) := by
    calc
      _ = ∑ A : Set.powersetCard α k, #{B | johnsonRel A B = i} := by
        simp only [card_filter, Fintype.sum_prod_type]
      _ = _ := by simp [card_filter_johnsonRel]
  exact_mod_cast hcount

/-- The value of `A_i (T.containsVec k)` at `B` is the number of `k`-sets containing `T` in
Johnson class `i` from `B`. -/
theorem adjMat_johnsonRel_mulVec_containsVec_apply (i : Fin (k + 1)) (T : Finset α)
    (B : Set.powersetCard α k) :
    (adjMat johnsonRel i *ᵥ T.containsVec k) B =
      #{C : Set.powersetCard α k | johnsonRel B C = i ∧ T ⊆ C.val} := by
  simp only [mulVec, dotProduct, adjMat_apply, containsVec_apply, ite_zero_mul_ite_zero, mul_one]
  rw [← sum_boole]

/-- The number of `k`-sets containing `T` in a given Johnson class from `B` depends only on `#T`
and `#(T ∩ B)`. -/
theorem card_filter_johnsonRel_and_subset_eq_of_card_inter_eq (i : Fin (k + 1))
    {T T' : Finset α} {B B' : Set.powersetCard α k} (hT : #T = #T')
    (h : #(T ∩ B.val) = #(T' ∩ B'.val)) :
    #{C | johnsonRel B C = i ∧ T ⊆ C.val} = #{C | johnsonRel B' C = i ∧ T' ⊆ C.val} := by
  obtain ⟨σ, hT', hB'⟩ := exists_perm_map_eq_and_map_eq hT
    ((Set.powersetCard.card_eq B).trans (Set.powersetCard.card_eq B').symm) h
  have hB : Set.powersetCard.map k σ.toEmbedding B = B' := Subtype.ext hB'
  rw [eq_comm, ← card_filter_map_perm σ]
  simp only [← hB, johnsonRel_map, ← hT', Set.powersetCard.val_map, map_subset_map]

/-- `A_i (T.containsVec k)` is a function of `#(T ∩ B)` alone, the same function for every
`j`-set `T`. -/
private theorem exists_adjMat_johnsonRel_mulVec_containsVec_eq (i : Fin (k + 1)) (j : ℕ) :
    ∃ f : ℕ → ℝ, ∀ (T : Set.powersetCard α j) (B : Set.powersetCard α k),
      (adjMat johnsonRel i *ᵥ T.val.containsVec k) B = f #(T.val ∩ B.val) := by
  let κ : Set.powersetCard α j × Set.powersetCard α k → ℕ := fun p => #(p.1.val ∩ p.2.val)
  let g : Set.powersetCard α j × Set.powersetCard α k → ℝ := fun p =>
    (adjMat johnsonRel i *ᵥ p.1.val.containsVec k) p.2
  have hg : g.FactorsThrough κ := fun p q h => by
    simp only [g, adjMat_johnsonRel_mulVec_containsVec_apply]
    rw [card_filter_johnsonRel_and_subset_eq_of_card_inter_eq i
      ((Set.powersetCard.card_eq p.1).trans (Set.powersetCard.card_eq q.1).symm) h]
  exact ⟨Function.extend κ g 0, fun T B => (hg.extend_apply 0 (T, B)).symm⟩

/-- `A_i` sends the indicator `T.containsVec k` of a `j`-set `T` to a multiple of itself, the same
multiple for every `T`, plus a combination of the indicators of the proper subsets of `T`. -/
private theorem exists_adjMat_johnsonRel_mulVec_containsVec_sub_smul_mem_span
    (i : Fin (k + 1)) (j : ℕ) :
    ∃ c : ℝ, ∀ T : Set.powersetCard α j,
      adjMat johnsonRel i *ᵥ T.val.containsVec k - c • T.val.containsVec k ∈
        Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ T.val}) := by
  obtain ⟨f, hf⟩ := exists_adjMat_johnsonRel_mulVec_containsVec_eq (α := α) i j
  refine ⟨∑ r ∈ range (j + 1), j.choose r • ((-1) ^ (j - r) * f r), fun T => ?_⟩
  have hc : ∑ R ∈ T.val.powerset, (-1) ^ (#T.val - #R) * f #R =
      ∑ r ∈ range (j + 1), j.choose r • ((-1) ^ (j - r) * f r) := by
    rw [sum_powerset_apply_card (fun r => (-1) ^ (#T.val - r) * f r), Set.powersetCard.card_eq T]
  rw [funext (hf T), ← hc]
  exact apply_inter_sub_smul_containsVec_mem_span (fun R => f #R) T.val k

omit [Fintype α] in
/-- For `j ≤ k`, the indicators `S.containsVec k` of the proper subsets `S` of a set with at most
`j + 1` elements lie in `U_j`. -/
private theorem span_image_containsVec_ssubset_le [Finite α] {T : Finset α} {j : ℕ}
    (hT : #T ≤ j + 1)
    (hj : j ≤ k) :
    Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ T}) ≤
      Submodule.span ℝ (Set.range fun S : Set.powersetCard α j => S.val.containsVec k) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨S, hS : S ⊂ T, rfl⟩
  have hS' : #S ≤ j := by
    have := card_lt_card hS
    omega
  exact span_range_containsVec_mono hS' hj
    (Submodule.subset_span ⟨Set.powersetCard.ofCard rfl, rfl⟩)

/-- **The Johnson matrices preserve the filtration.** Every adjacency matrix `A_i` of the Johnson
relations on the `k`-sets maps `U_j`, the span of the indicators `T.containsVec k` of the `j`-sets
`T`, into itself. -/
theorem adjMat_johnsonRel_mulVec_mem_span_containsVec (i : Fin (k + 1)) {j : ℕ}
    {v : Set.powersetCard α k → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)) :
    adjMat johnsonRel i *ᵥ v ∈
      Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) := by
  obtain ⟨c, hc⟩ := exists_adjMat_johnsonRel_mulVec_containsVec_sub_smul_mem_span (α := α) i j
  have key : Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) ≤
      (Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)).comap
        (adjMat johnsonRel i).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    rcases le_or_gt j k with hjk | hjk
    · have hT : T.val.containsVec k ∈
          Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) :=
        Submodule.subset_span ⟨T, rfl⟩
      simpa using add_mem (span_image_containsVec_ssubset_le
        (by rw [Set.powersetCard.card_eq T]; omega) hjk (hc T)) (Submodule.smul_mem _ c hT)
    · simp [containsVec_eq_zero_of_lt_card ((Set.powersetCard.card_eq T).symm ▸ hjk)]
  simpa using key hv

/-- **The Johnson matrices act on the layers of the filtration by scalars.** For each class `i`
and each `j` there is a real `c` such that `A_i v - c • v ∈ U_j` for every `v ∈ U_(j + 1)`, where
`U_j` is the span of the indicators `T.containsVec k` of the `j`-sets `T`: on `U_(j + 1) / U_j`
the adjacency matrix `A_i` of the Johnson relations is multiplication by `c`. -/
theorem exists_adjMat_johnsonRel_mulVec_sub_smul_mem_span_containsVec (i : Fin (k + 1)) (j : ℕ) :
    ∃ c : ℝ, ∀ v ∈ Submodule.span ℝ
        (Set.range fun T : Set.powersetCard α (j + 1) => T.val.containsVec k),
      adjMat johnsonRel i *ᵥ v - c • v ∈
        Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) := by
  obtain ⟨c, hc⟩ :=
    exists_adjMat_johnsonRel_mulVec_containsVec_sub_smul_mem_span (α := α) i (j + 1)
  have key : Submodule.span ℝ
        (Set.range fun T : Set.powersetCard α (j + 1) => T.val.containsVec k) ≤
      (Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)).comap
        ((adjMat johnsonRel i).mulVecLin - c • LinearMap.id) := by
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    rcases le_or_gt (j + 1) k with hjk | hjk
    · simpa using span_image_containsVec_ssubset_le (Set.powersetCard.card_eq T).le (by omega)
        (hc T)
    · simp [containsVec_eq_zero_of_lt_card ((Set.powersetCard.card_eq T).symm ▸ hjk)]
  exact ⟨c, fun v hv => by simpa using key hv⟩

end Finite

end TauCeti
