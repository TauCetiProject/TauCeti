/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic
public import TauCeti.Combinatorics.AssociationScheme.Design
public import Mathlib.Data.Set.PowersetCard
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
public import TauCeti.Combinatorics.SetFamily.InclusionMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Combinatorics.SetFamily.ConstantWeight
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.Data.Finset.Card
import TauCeti.Data.Finset.Equiv
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.Charpoly.Filtration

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
For class `1`, these values strictly decrease with the layer index
(`TauCeti.eberlein_one_strictAnti`), so this class alone distinguishes the layers.

The eigenspaces come from the filtration `U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_k` of the functions on the
`k`-sets, where `U_j` is spanned by the indicators `T.containsVec k` of the `k`-sets containing
a `j`-set `T`. The value of `A_i (T.containsVec k)` at `B` counts the `k`-sets containing `T` in
class `i` from `B`, and by symmetry this count depends only on `#(T ∩ B)`. Expanding a function of
`T ∩ B` over the subsets of `T` shows that every adjacency matrix `A_i` maps each `U_j` into
itself and acts on `U_(j + 1) / U_j` as multiplication by a scalar that depends only on `i` and
`j`.

That scalar is the Eberlein value
`eberlein n k i j = ∑_(h ≤ i) (-1)^h C(j, h) C(k - j, i - h) C(n - k - j, i - h)` on
`U_j / U_(j - 1)`, for `1 ≤ j ≤ k` and `j + k ≤ n`. To compute it, take `j` pairs
`{a_r, b_r}` of distinct points and the function `w(B) = ∏_r ([a_r ∈ B] - [b_r ∈ B])`, which lies
in `U_j` and is orthogonal to `U_(j - 1)`. As `A_i` is symmetric and preserves `U_(j - 1)`, `w`
is an eigenvector of `A_i`; evaluating `A_i w` at a `k`-set that contains every `a_r` and no
`b_r` counts, with signs, the `k`-sets in class `i` from it by how many points `b_r` they
contain.

As `dim U_j = C(n, j)` for `j ≤ min k (n - k)`, and `U_j` is the whole space for
`j = min k (n - k)`, the scalars on the layers give the characteristic polynomial of `A_i` with all
multiplicities. This needs only `k ≤ n`, not that the relations form a scheme.

## Main results

* `TauCeti.isAssocScheme_johnsonRel_iff`: the Johnson relations on the `k`-sets form a scheme
  exactly when the ground type has at least `2 * k` elements.
* `TauCeti.johnson_eigenmatrix_general`: the eigenmatrix theorem for any finite ground type.
* `TauCeti.johnson_eigenmatrix`: the case of the ground type `Fin n`.
* `TauCeti.valency_johnsonRel`: the valencies are `C(k, i) C(n - k, i)`.
* `TauCeti.adjMat_johnsonRel_mulVec_mem_span_containsVec`: each `A_i` maps `U_j` into itself.
* `TauCeti.exists_adjMat_johnsonRel_mulVec_sub_smul_mem_span_containsVec`: each `A_i` acts on
  `U_(j + 1) / U_j` as a scalar.
* `TauCeti.eberlein`: the Eberlein values, with their values for the classes `0`, `1` and `k`
  and for `j = 0`.
* `TauCeti.adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec`: that scalar on
  `U_(j + 1) / U_j` is `eberlein n k i (j + 1)`.
* `TauCeti.isDesign_johnson_iff`: for `2k ≤ |α|`, `t ≤ k` and primitive idempotents in standard
  order (the column space of `E_0 + ⋯ + E_j` is `U_j`), a family of `k`-subsets is a Delsarte
  `t`-design exactly when every `t`-subset lies in the same number of members of the family.
* `TauCeti.adjMat_johnsonRel_mulVec_one`: the scalar on the constants `U_0` is `eberlein n k i 0`.
* `TauCeti.charpoly_adjMat_johnsonRel`: for `k ≤ n`, the characteristic polynomial of `A_i` has the
  roots `eberlein n k i j` for `0 ≤ j ≤ min k (n - k)`, with multiplicity `1` for `j = 0` and
  `C(n, j) - C(n, j - 1)` for `j ≥ 1`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §12.4.2.
* C. Godsil, *Association Schemes*, lecture notes, 2010, Example 1.1.1.
* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), §4.2.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, §5, Example 5.1.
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

/-- The adjacency matrices of the Johnson relations are symmetric, with no bound on the ground
type; `IsAssocScheme.transpose_adjMat` gives this only when the relations form a scheme. -/
@[simp]
theorem transpose_adjMat_johnsonRel (i : Fin (k + 1)) :
    (adjMat (johnsonRel (α := α) (k := k)) i)ᵀ = adjMat johnsonRel i := by
  ext A B
  rw [transpose_apply, adjMat_apply, adjMat_apply, johnsonRel_comm]

section Finite

variable [Fintype α]

/-- Every Johnson sphere has the usual product of binomial coefficients as its size. -/
theorem card_filter_johnsonRel (A : Set.powersetCard α k) (i : Fin (k + 1)) :
    #{B : Set.powersetCard α k | johnsonRel A B = i} =
      k.choose i.val * (Fintype.card α - k).choose i.val := by
  have hcount : #{B : Set.powersetCard α k | johnsonRel A B = i} =
      #{B : Set.powersetCard α k | #(B.val \ A.val) = i.val} := by
    refine congrArg card (filter_congr fun B _ => ?_)
    rw [johnsonRel_comm, Fin.ext_iff, johnsonRel_val_eq_card_sdiff]
  rw [hcount, Set.powersetCard.card_filter_val k (fun B => #(B \ A.val) = i.val),
    card_filter_powersetCard_card_sdiff_eq_choose_mul_choose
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

/-- Johnson intersection counts depend only on the class of the pair. -/
theorem card_filter_johnsonRel_and_eq_of_johnsonRel_eq (i j : Fin (k + 1))
    (A B A' B' : Set.powersetCard α k) (h : johnsonRel A B = johnsonRel A' B') :
    #{C | johnsonRel A C = i ∧ johnsonRel C B = j} =
      #{C | johnsonRel A' C = i ∧ johnsonRel C B' = j} := by
  obtain ⟨σ, hA, hB⟩ := exists_perm_map_eq_of_johnsonRel_eq A B A' B' h
  rw [eq_comm, ← Set.powersetCard.card_filter_map_equiv k σ]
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
  have : Nonempty (Set.powersetCard α k) := by
    rw [← Fintype.card_pos_iff, Set.powersetCard.fintypeCard]
    exact Nat.choose_pos hk
  exact valency_eq_of_forall_card_filter_eq _ fun A ↦ by simp [card_filter_johnsonRel]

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
  rw [eq_comm, ← Set.powersetCard.card_filter_map_equiv k σ]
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

/-! ### The Eberlein values -/

/-- The **Eberlein value** `∑_(h ≤ i) (-1)^h C(j, h) C(k - j, i - h) C(n - k - j, i - h)`. For
`1 ≤ j ≤ k` and `j + k ≤ n` it is the scalar by which the adjacency matrix of class `i` of the
Johnson relations on the `k`-subsets of an `n`-set acts on `U_j / U_(j - 1)`, where `U_j` is
spanned by the indicators `T.containsVec k` of the `j`-sets `T`
(`TauCeti.adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec`); for `j = 0` it is
the valency `C(k, i) C(n - k, i)` of class `i` (`TauCeti.eberlein_zero_right`). The subtractions
are natural-number subtractions, the true differences for `j ≤ k` and `j + k ≤ n`. -/
def eberlein (n k i j : ℕ) : ℤ :=
  ∑ h ∈ range (i + 1),
    (-1) ^ h * (j.choose h * (k - j).choose (i - h) * (n - k - j).choose (i - h) : ℕ)

/-- The defining sum of the Eberlein value. -/
theorem eberlein_def (n k i j : ℕ) :
    eberlein n k i j = ∑ h ∈ range (i + 1),
      (-1 : ℤ) ^ h * (j.choose h * (k - j).choose (i - h) * (n - k - j).choose (i - h) : ℕ) :=
  (rfl)

/-- Class `0`, the identity matrix, has Eberlein value `1`. -/
@[simp]
theorem eberlein_zero_left (n k j : ℕ) : eberlein n k 0 j = 1 := by
  simp [eberlein_def]

/-- For `j = 0` the Eberlein value is the valency `C(k, i) C(n - k, i)` of class `i`. -/
@[simp]
theorem eberlein_zero_right (n k i : ℕ) :
    eberlein n k i 0 = (k.choose i * (n - k).choose i : ℕ) := by
  rw [eberlein_def, sum_eq_single 0 (fun h _ hh => by simp [Nat.choose_eq_zero_of_lt
    (Nat.pos_of_ne_zero hh)]) (fun h => absurd (mem_range.mpr i.succ_pos) h)]
  simp

/-- The Eberlein values of class `1`, the Johnson graph: `(k - j)(n - k - j) - j`. -/
theorem eberlein_one_left (n k j : ℕ) :
    eberlein n k 1 j = (k - j : ℕ) * (n - k - j : ℕ) - j := by
  rw [eberlein_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self]
  push_cast
  ring

/-- The Eberlein values of class `1` strictly decrease as the layer index grows. -/
theorem eberlein_one_strictAnti (n k : ℕ) : StrictAnti (eberlein n k 1) := fun j l hjl => by
  rw [eberlein_one_left, eberlein_one_left]
  have h : ((k - l : ℕ) : ℤ) * (n - k - l : ℕ) ≤ (k - j : ℕ) * (n - k - j : ℕ) := by gcongr
  linarith [Nat.cast_lt (α := ℤ).2 hjl]

/-- The Eberlein values of class `k`, the Kneser graph: `(-1)^j C(n - k - j, k - j)`. -/
theorem eberlein_self {n k j : ℕ} (hj : j ≤ k) :
    eberlein n k k j = (-1) ^ j * ((n - k - j).choose (k - j) : ℕ) := by
  rw [eberlein_def, sum_eq_single j (fun h _ hh => ?_) (fun h => absurd (mem_range.mpr
    (Nat.lt_succ_of_le hj)) h)]
  · simp
  · rcases lt_or_gt_of_ne hh with hh | hh
    · rw [Nat.choose_eq_zero_of_lt (n := k - j) (by omega)]
      simp
    · rw [Nat.choose_eq_zero_of_lt hh]
      simp

/-! ### The Johnson matrices act on the layers by the Eberlein values

Fix `j` pairs `{a_r, b_r}` of distinct points, given as an embedding `p : ι ⊕ ι ↪ α` with
`a_r = p (inl r)` and `b_r = p (inr r)`, and let `w(B) = ∏_r ([a_r ∈ B] - [b_r ∈ B])` on the
`k`-sets. Expanding the product shows `w ∈ U_j`; exchanging `a_r` and `b_r` for a pair avoided by
a set `T` with fewer than `j` points shows `w ⊥ U_(j - 1)`. As `A_i` is symmetric and preserves
`U_(j - 1)`, the scalar `c` of `exists_adjMat_johnsonRel_mulVec_sub_smul_mem_span_containsVec`
satisfies `A_i w = c • w`. At a `k`-set `B₀` containing every `a_r` and no `b_r`, `w(B₀) = 1`,
while `(A_i w)(B₀)` counts with sign `(-1)^h` the `k`-sets in class `i` from `B₀` that meet the
pairs in `h` points `b_r` and `j - h` points `a_r`; there are
`C(j, h) C(k - j, i - h) C(n - k - j, i - h)` of them. -/

section PairVec

variable {ι : Type*} [Fintype ι]

/-- The function `w(B) = ∏_r ([a_r ∈ B] - [b_r ∈ B])` on the `k`-sets, for the pairs
`a_r = p (inl r)`, `b_r = p (inr r)`. -/
private def pairVec (p : ι ⊕ ι ↪ α) (k : ℕ) : Set.powersetCard α k → ℝ :=
  fun C => ∏ r, ((if p (.inl r) ∈ C.val then 1 else 0) - (if p (.inr r) ∈ C.val then 1 else 0))

/-- The transversal of the pairs of `p` that takes `b_r` for `r ∈ t` and `a_r` otherwise. -/
private def transversal [DecidableEq ι] (p : ι ⊕ ι ↪ α) (t : Finset ι) : Finset α :=
  ((univ \ t).disjSum t).map p

omit [DecidableEq α] in
private theorem card_transversal [DecidableEq ι] (p : ι ⊕ ι ↪ α) (t : Finset ι) :
    #(transversal p t) = Fintype.card ι := by
  rw [transversal, card_map, card_disjSum, card_sdiff_add_card_eq_card (subset_univ t), card_univ]

omit [DecidableEq α] in
private theorem transversal_subset_map [DecidableEq ι] (p : ι ⊕ ι ↪ α) (t : Finset ι) :
    transversal p t ⊆ univ.map p :=
  map_subset_map.mpr (subset_univ _)

/-- Removing the pairs from a set avoiding them, together with a transversal, recovers it. -/
private theorem union_transversal_sdiff_map [DecidableEq ι] (p : ι ⊕ ι ↪ α) (t : Finset ι)
    {C : Finset α} (hC : Disjoint C (univ.map p)) : (C ∪ transversal p t) \ univ.map p = C := by
  rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr (transversal_subset_map p t),
    union_empty, sdiff_eq_self_of_disjoint hC]

/-- `w` is a signed sum of the indicators of the `k`-sets containing a transversal. -/
private theorem pairVec_eq_sum [DecidableEq ι] (p : ι ⊕ ι ↪ α) (k : ℕ) :
    pairVec p k = ∑ t ∈ univ.powerset, (-1 : ℝ) ^ #t • (transversal p t).containsVec k := by
  ext C
  simp only [pairVec, prod_sub, prod_boole, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    containsVec_apply, transversal]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc, ite_zero_mul_ite_zero, mul_one]
  congr 2
  simp [subset_iff, or_imp, forall_and]

private theorem pairVec_mem_span (p : ι ⊕ ι ↪ α) {m : ℕ} (hm : Fintype.card ι = m) :
    pairVec p k ∈
      Submodule.span ℝ (Set.range fun T : Set.powersetCard α m => T.val.containsVec k) := by
  classical
  rw [pairVec_eq_sum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨Set.powersetCard.ofCard ((card_transversal p t).trans hm), rfl⟩)

/-- Exchanging the two points of a pair changes the sign of `w`. -/
private theorem pairVec_map_swap (p : ι ⊕ ι ↪ α) (r : ι) (C : Set.powersetCard α k) :
    pairVec p k (Set.powersetCard.map k (Equiv.swap (p (.inl r)) (p (.inr r))).toEmbedding C) =
      -pairVec p k C := by
  classical
  simp only [pairVec, Set.powersetCard.val_map, mem_map_equiv, Equiv.symm_swap]
  rw [Fintype.prod_eq_mul_prod_compl r, Fintype.prod_eq_mul_prod_compl r,
    Equiv.swap_apply_left, Equiv.swap_apply_right, neg_mul_eq_neg_mul, neg_sub]
  congr 1
  refine prod_congr rfl fun s hs => ?_
  have hsr : s ≠ r := by simpa using hs
  rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne (by simpa using hsr))
      (p.injective.ne (by simp)),
    Equiv.swap_apply_of_ne_of_ne (p.injective.ne (by simp))
      (p.injective.ne (by simpa using hsr))]

/-- `w` is orthogonal to the indicator of the `k`-sets containing a set with fewer points than
there are pairs. -/
private theorem pairVec_dotProduct_containsVec (p : ι ⊕ ι ↪ α) [Fintype α] {T : Finset α}
    (hT : #T < Fintype.card ι) : pairVec p k ⬝ᵥ T.containsVec k = 0 := by
  obtain ⟨r, ha, hb⟩ := exists_inl_notMem_and_inr_notMem_of_card_lt p hT
  have hT' (C : Set.powersetCard α k) : T.containsVec k
      (Set.powersetCard.map k (Equiv.swap (p (.inl r)) (p (.inr r))).toEmbedding C) =
        T.containsVec k C := by
    have : T ⊆ (Set.powersetCard.map k
        (Equiv.swap (p (.inl r)) (p (.inr r))).toEmbedding C).val ↔ T ⊆ C.val := by
      simp only [Set.powersetCard.val_map, subset_iff, mem_map_equiv, Equiv.symm_swap]
      exact forall₂_congr fun x hx => by
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx ha)
          (ne_of_mem_of_not_mem hx hb)]
    simp only [containsVec_apply, this]
  have h : ∑ C, pairVec p k C * T.containsVec k C =
      ∑ C, -(pairVec p k C * T.containsVec k C) :=
    Fintype.sum_bijective _ (Set.powersetCard.map_injective k
      (Equiv.swap (p (.inl r)) (p (.inr r))).toEmbedding).bijective_of_finite _ _ fun C => by
        rw [pairVec_map_swap, hT', neg_mul, neg_neg]
  rw [sum_neg_distrib] at h
  rw [dotProduct]
  linarith

private theorem pairVec_dotProduct_eq_zero_of_mem_span (p : ι ⊕ ι ↪ α) [Fintype α] {j : ℕ}
    (hj : j < Fintype.card ι) {u : Set.powersetCard α k → ℝ}
    (hu : u ∈ Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)) :
    pairVec p k ⬝ᵥ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, rfl⟩ := hx
    exact pairVec_dotProduct_containsVec p (by rwa [Set.powersetCard.card_eq T])
  | zero => simp
  | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
  | smul a x _ hx => simp [dotProduct_smul, hx]

/-- A set meets the pairs in the transversal of `t` exactly when it contains `a_r` and not `b_r`
for `r ∉ t`, and `b_r` and not `a_r` for `r ∈ t`. -/
private theorem inter_map_eq_transversal_iff [DecidableEq ι] (p : ι ⊕ ι ↪ α) (t : Finset ι)
    (E : Finset α) :
    E ∩ univ.map p = transversal p t ↔
      (∀ r, p (.inl r) ∈ E ↔ r ∉ t) ∧ ∀ r, p (.inr r) ∈ E ↔ r ∈ t := by
  have key : E ∩ univ.map p = (univ.filter fun z => p z ∈ E).map p := by
    ext x
    simp only [mem_inter, mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨hx, z, rfl⟩
      exact ⟨z, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z, rfl⟩
  rw [key, transversal, map_inj, Finset.ext_iff, Sum.forall]
  simp

/-- `w(C)` is `(-1)^#t` if `C` meets the pairs in the transversal of `t`, and `0` if `C` meets
some pair in both or in neither of its points. -/
private theorem pairVec_eq_sum_inter [DecidableEq ι] (p : ι ⊕ ι ↪ α) (k : ℕ)
    (C : Set.powersetCard α k) :
    pairVec p k C = ∑ t ∈ univ.powerset,
      (-1 : ℝ) ^ #t * if C.val ∩ univ.map p = transversal p t then 1 else 0 := by
  have hfac (r : ι) : ((if p (.inl r) ∈ C.val then 1 else 0) -
      (if p (.inr r) ∈ C.val then 1 else 0) : ℝ) =
      (if p (.inl r) ∈ C.val ∧ p (.inr r) ∉ C.val then 1 else 0) -
        (if p (.inr r) ∈ C.val ∧ p (.inl r) ∉ C.val then 1 else 0) := by
    split_ifs <;> simp_all
  simp only [pairVec, hfac, prod_sub, prod_boole]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc, ite_zero_mul_ite_zero, mul_one]
  congr 2
  rw [eq_iff_iff, inter_map_eq_transversal_iff]
  simp only [mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun r => ?_, fun r => ?_⟩ <;> by_cases hr : r ∈ t <;> simp_all
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;> simp_all

private theorem pairVec_apply_eq_one (p : ι ⊕ ι ↪ α) {B : Set.powersetCard α k}
    (ha : ∀ r, p (.inl r) ∈ B.val) (hb : ∀ r, p (.inr r) ∉ B.val) : pairVec p k B = 1 :=
  prod_eq_one fun r _ => by simp [ha r, hb r]

/-- If `B` contains every `a_r` and no `b_r`, a set `E` meeting the pairs in the transversal
of `t` has `#t` points outside `B` among the pairs. -/
private theorem card_sdiff_of_inter_map_eq_transversal [DecidableEq ι] (p : ι ⊕ ι ↪ α)
    {B : Finset α} (ha : ∀ r, p (.inl r) ∈ B) (hb : ∀ r, p (.inr r) ∉ B) {t : Finset ι}
    {E : Finset α} (hE : E ∩ univ.map p = transversal p t) :
    #(E \ B) = #t + #((E \ univ.map p) \ (B \ univ.map p)) := by
  have hXP := transversal_subset_map p t
  have hXB : transversal p t \ B = ((∅ : Finset ι).disjSum t).map p := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxB⟩ := mem_sdiff.mp hx
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hxX
      rcases z with r | r
      · exact absurd (ha r) hxB
      · exact mem_map_of_mem p (by simpa [transversal] using hz)
    · intro hx
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
      rcases z with r | r
      · simp at hz
      · exact mem_sdiff.mpr ⟨mem_map_of_mem p (by simpa using hz), hb r⟩
  have hdisj : Disjoint (transversal p t \ B) ((E \ univ.map p) \ (B \ univ.map p)) :=
    disjoint_left.mpr fun x hx hx' =>
      (mem_sdiff.mp (mem_sdiff.mp hx').1).2 (hXP (mem_sdiff.mp hx).1)
  have hcard : #(transversal p t \ B) = #t := by
    rw [hXB, card_map, card_disjSum, card_empty, zero_add]
  rw [← hcard, ← card_union_of_disjoint hdisj]
  congr 1
  ext x
  by_cases hxP : x ∈ univ.map p
  · have : x ∈ E ↔ x ∈ transversal p t := by rw [← hE]; simp [hxP]
    simp [hxP, this]
  · have : x ∉ transversal p t := fun h => hxP (hXP h)
    simp [hxP, this]

/-- The `k`-sets meeting the pairs in the transversal of `t` correspond, by removing the pairs,
to the `(k - j)`-sets avoiding the pairs. -/
private theorem card_filter_inter_map_eq_transversal [Fintype α] [DecidableEq ι] (p : ι ⊕ ι ↪ α)
    (t : Finset ι) (hk : Fintype.card ι ≤ k) (q : Finset α → Prop) [DecidablePred q] :
    #{C : Set.powersetCard α k | C.val ∩ univ.map p = transversal p t ∧
        q (C.val \ univ.map p)} =
      #(((univ.map p)ᶜ.powersetCard (k - Fintype.card ι)).filter q) := by
  have hXP := transversal_subset_map p t
  rw [Set.powersetCard.card_filter_val k fun E =>
    E ∩ univ.map p = transversal p t ∧ q (E \ univ.map p)]
  refine card_nbij' (· \ univ.map p) (· ∪ transversal p t) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hC ⊢
    obtain ⟨hCk, hCP, hCq⟩ := hC
    refine ⟨⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩, hCq⟩
    have := card_sdiff_add_card_inter C (univ.map p)
    rw [hCP, hCk, card_transversal] at this
    omega
  · intro C' hC'
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hC' ⊢
    obtain ⟨⟨hC'P, hC'k⟩, hC'q⟩ := hC'
    have hC'P' : Disjoint C' (univ.map p) := disjoint_left.mpr fun x hx => mem_compl.mp (hC'P hx)
    refine ⟨?_, ?_, by rwa [union_transversal_sdiff_map p t hC'P']⟩
    · rw [card_union_of_disjoint (hC'P'.mono_right hXP), hC'k, card_transversal]
      omega
    · rw [union_inter_distrib_right, inter_eq_left.mpr hXP,
        disjoint_iff_inter_eq_empty.mp hC'P', empty_union]
  · intro C hC
    simp only [coe_filter, Set.mem_ofPred_eq] at hC
    dsimp only
    rw [← hC.2.1, sdiff_union_inter]
  · intro C' hC'
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hC'
    dsimp only
    exact union_transversal_sdiff_map p t
      (disjoint_left.mpr fun x hx => mem_compl.mp (hC'.1.1 hx))

/-- The number of `k`-sets in class `i` from `B` meeting the pairs in the transversal of `t`. -/
private theorem card_filter_johnsonRel_and_inter_eq_transversal [Fintype α] [DecidableEq ι]
    (p : ι ⊕ ι ↪ α) {B : Set.powersetCard α k} (ha : ∀ r, p (.inl r) ∈ B.val)
    (hb : ∀ r, p (.inr r) ∉ B.val) (i : Fin (k + 1)) (t : Finset ι) :
    #{C : Set.powersetCard α k | johnsonRel B C = i ∧ C.val ∩ univ.map p = transversal p t} =
      if #t ≤ i.val then (k - Fintype.card ι).choose (i - #t) *
        (Fintype.card α - k - Fintype.card ι).choose (i - #t) else 0 := by
  set P := univ.map p
  set D := B.val \ P
  have hJ : #(B.val ∩ P) = Fintype.card ι := by
    rw [(inter_map_eq_transversal_iff p ∅ B.val).mpr ⟨by simp [ha], by simp [hb]⟩,
      card_transversal]
  have hDP : D ⊆ Pᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have hD : #D = k - Fintype.card ι := by
    have : #D + #(B.val ∩ P) = #B.val := card_sdiff_add_card_inter B.val P
    rw [Set.powersetCard.card_eq B, hJ] at this
    omega
  have hPc : #Pᶜ = Fintype.card α - 2 * Fintype.card ι := by
    rw [card_compl, card_map, card_univ, Fintype.card_sum, two_mul]
  have hJk : Fintype.card ι ≤ k := by
    have := card_le_card (inter_subset_left (s₁ := B.val) (s₂ := P))
    rwa [hJ, Set.powersetCard.card_eq B] at this
  have hDle := card_le_card hDP
  have hfilter : #{C : Set.powersetCard α k | johnsonRel B C = i ∧ C.val ∩ P = transversal p t} =
      #{C : Set.powersetCard α k | C.val ∩ P = transversal p t ∧
        #t + #((C.val \ P) \ D) = i.val} := by
    refine congrArg card (filter_congr fun C _ => ?_)
    rw [johnsonRel_comm, Fin.ext_iff, johnsonRel_val_eq_card_sdiff]
    exact ⟨fun h => ⟨h.2, by rw [← card_sdiff_of_inter_map_eq_transversal p ha hb h.2, h.1]⟩,
      fun h => ⟨by rw [card_sdiff_of_inter_map_eq_transversal p ha hb h.1, h.2], h.1⟩⟩
  rw [hfilter, card_filter_inter_map_eq_transversal p t hJk (fun C' => #t + #(C' \ D) = i.val)]
  split_ifs with hti
  · rw [filter_congr (q := fun C' => #(C' \ D) = i.val - #t) fun C' _ => by omega,
      card_filter_powersetCard_card_sdiff_eq_choose_mul_choose hDP hD, hPc]
    congr 2
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro C' _
    omega

/-- **The value of `A_i w` at `B`.** If `B` contains every `a_r` and no `b_r`, then
`(A_i w)(B)` is the Eberlein value `eberlein n k i j`, where `j` is the number of pairs. -/
private theorem adjMat_johnsonRel_mulVec_pairVec_apply [Fintype α] (p : ι ⊕ ι ↪ α)
    {B : Set.powersetCard α k} (ha : ∀ r, p (.inl r) ∈ B.val) (hb : ∀ r, p (.inr r) ∉ B.val)
    (i : Fin (k + 1)) :
    (adjMat johnsonRel i *ᵥ pairVec p k) B = eberlein (Fintype.card α) k i (Fintype.card ι) := by
  classical
  -- The contribution of the `k`-sets in class `i` from `B` meeting the pairs in a transversal
  -- with `h` points `b_r`.
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ h, f h = (-1) ^ h * ((if h ≤ i.val then
      (k - Fintype.card ι).choose (i - h) * (Fintype.card α - k - Fintype.card ι).choose (i - h)
      else 0 : ℕ) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have h (t : Finset ι) : ∑ C : Set.powersetCard α k, (if johnsonRel B C = i then 1 else 0) *
      ((-1 : ℝ) ^ #t * if C.val ∩ univ.map p = transversal p t then 1 else 0) = f #t := by
    rw [hf, ← card_filter_johnsonRel_and_inter_eq_transversal p ha hb, natCast_card_filter,
      mul_sum]
    refine sum_congr rfl fun C _ => ?_
    split_ifs <;> simp_all
  simp only [mulVec, dotProduct, adjMat_apply, pairVec_eq_sum_inter, mul_sum]
  rw [sum_comm]
  simp only [h]
  rw [sum_powerset_apply_card f, card_univ]
  simp only [hf, apply_ite (Nat.cast (R := ℝ)), mul_ite, Nat.cast_zero, mul_zero, smul_ite,
    smul_zero, nsmul_eq_mul]
  rw [← sum_filter, eberlein_def]
  push_cast
  -- The terms with `h > i` vanish on the left, and those with `h > j` on the right.
  refine sum_subset (fun h hh => ?_) (fun h hh hh' => ?_) |>.trans (sum_congr rfl fun h _ => ?_)
  · simp only [mem_filter, mem_range] at hh ⊢
    omega
  · -- A term on the right only, with `h ≤ i`, has `j < h`, so `C(j, h) = 0`.
    simp only [mem_filter, mem_range, not_and', not_lt] at hh hh'
    have hjh : Fintype.card ι < h := hh' (by omega)
    rw [Nat.choose_eq_zero_of_lt hjh]
    simp
  · ring

/-- **The pair vector is an eigenvector.** If `A_i` acts on `U_(j + 1) / U_j` as the scalar
`c`, then `A_i w = c • w` for every family of `j + 1` pairs. -/
private theorem adjMat_johnsonRel_mulVec_pairVec [Fintype α] (i : Fin (k + 1)) {j : ℕ} {c : ℝ}
    (hc : ∀ v ∈ Submodule.span ℝ
        (Set.range fun T : Set.powersetCard α (j + 1) => T.val.containsVec k),
      adjMat johnsonRel i *ᵥ v - c • v ∈
        Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k))
    (p : ι ⊕ ι ↪ α) (hι : Fintype.card ι = j + 1) :
    adjMat johnsonRel i *ᵥ pairVec p k = c • pairVec p k := by
  classical
  have hworth {u : Set.powersetCard α k → ℝ} (hu : u ∈ Submodule.span ℝ
      (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)) :
      pairVec p k ⬝ᵥ u = 0 :=
    pairVec_dotProduct_eq_zero_of_mem_span p (by omega) hu
  -- `x = A_i w - c • w` lies in `U_j` and is orthogonal to `U_j`, so it vanishes.
  set x := adjMat johnsonRel i *ᵥ pairVec p k - c • pairVec p k
  have hxU : x ∈ _ := hc _ (pairVec_mem_span p hι)
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero]
  calc x ⬝ᵥ x = x ⬝ᵥ (adjMat johnsonRel i *ᵥ pairVec p k) - c • (x ⬝ᵥ pairVec p k) := by
        rw [← dotProduct_smul, ← dotProduct_sub]
    _ = pairVec p k ⬝ᵥ (adjMat johnsonRel i *ᵥ x) - c • (pairVec p k ⬝ᵥ x) := by
        rw [IsSymm.dotProduct_mulVec_comm (transpose_adjMat_johnsonRel i), dotProduct_comm x]
    _ = 0 := by
        rw [hworth (adjMat_johnsonRel_mulVec_mem_span_containsVec i hxU), hworth hxU, smul_zero,
          sub_zero]

end PairVec

/-- **The Johnson matrices act on the layers of the filtration by the Eberlein values.** The
adjacency matrix `A_i` of the Johnson relations on the `k`-subsets of an `n`-set satisfies
`A_i v - eberlein n k i (j + 1) • v ∈ U_j` for every `v ∈ U_(j + 1)`, where `U_j` is the span of
the indicators `T.containsVec k` of the `j`-sets `T`. The content is the case
`j + 1 ≤ k` and `j + 1 + k ≤ n`: otherwise `U_(j + 1) = 0` or `U_j` is everything. -/
theorem adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec [Fintype α]
    (i : Fin (k + 1)) {j : ℕ} {v : Set.powersetCard α k → ℝ}
    (hv : v ∈ Submodule.span ℝ
      (Set.range fun T : Set.powersetCard α (j + 1) => T.val.containsVec k)) :
    adjMat johnsonRel i *ᵥ v - (eberlein (Fintype.card α) k i (j + 1) : ℝ) • v ∈
      Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) := by
  obtain ⟨c, hc⟩ := exists_adjMat_johnsonRel_mulVec_sub_smul_mem_span_containsVec (α := α) i j
  rcases lt_or_ge k (j + 1) with hjk | hjk
  · -- No `j + 1`-set lies in a `k`-set, so `U_(j + 1) = 0`.
    have : Submodule.span ℝ
        (Set.range fun T : Set.powersetCard α (j + 1) => T.val.containsVec k) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨T, rfl⟩
      exact containsVec_eq_zero_of_lt_card (by rwa [Set.powersetCard.card_eq T])
    rw [this, Submodule.mem_bot] at hv
    simp [hv]
  rcases lt_or_ge (Fintype.card α) (j + 1 + k) with hn | hn
  · -- `U_j` is everything once `n ≤ j + k`.
    rw [span_range_containsVec_eq_top (by omega) (by omega)]
    exact Submodule.mem_top
  obtain ⟨p, B, ha, hb⟩ := Set.powersetCard.exists_embedding_sum_inl_mem_inr_notMem
    (ι := Fin (j + 1)) (by simpa using hjk) (by simpa using hn)
  have hB := congrFun (adjMat_johnsonRel_mulVec_pairVec i hc p (Fintype.card_fin _)) B
  rw [adjMat_johnsonRel_mulVec_pairVec_apply p ha hb, Pi.smul_apply,
    pairVec_apply_eq_one p ha hb, smul_eq_mul, mul_one, Fintype.card_fin] at hB
  exact hB ▸ hc v hv
/-! ### Common eigenvectors and the containment filtration

Let `U_j` be the span of the vectors `T.containsVec k` with `#T = j`. The adjacency matrix `A_i`
preserves the filtration `U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_k` and acts on `U_j / U_(j - 1)` as the scalar
`eberlein n k i j`. A nonzero common eigenvector of all the `A_i` lies in some first layer `U_j`,
so its eigenvalues are the Eberlein values of index `j`. Applied to the column spaces of the
primitive idempotents, this gives every idempotent an index `j`. Two idempotents have different
indices because the first eigenmatrix is invertible, so the indices are a permutation of
`0, …, k`. After reindexing, `E_j` maps every vector into `U_j` and kills `U_m` for `m < j`, which
gives the range and hence the trace of `E_0 + ⋯ + E_j`.
-/

section Eigenmatrix

variable [Fintype α]

/-- The layer `U_j` of the containment filtration: the span of the vectors `T.containsVec k` with
`#T = j`. -/
private abbrev johnsonLayer (α : Type*) [DecidableEq α] (k j : ℕ) :
    Submodule ℝ (Set.powersetCard α k → ℝ) :=
  Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)

/-- The matrix of class `i` acts on `U_0`, the constant functions, as the Eberlein value of index
`0`, the valency. -/
private theorem adjMat_mulVec_of_mem_johnsonLayer_zero (i : Fin (k + 1))
    {v : Set.powersetCard α k → ℝ} (hv : v ∈ johnsonLayer α k 0) :
    adjMat johnsonRel i *ᵥ v = (eberlein (Fintype.card α) k i 0 : ℝ) • v := by
  have key : johnsonLayer α k 0 ≤ LinearMap.eqLocus (adjMat johnsonRel i).mulVecLin
      ((eberlein (Fintype.card α) k i 0 : ℝ) • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, rfl⟩
    ext B
    simp [card_eq_zero.1 (Set.powersetCard.card_eq T), mulVec, dotProduct, card_filter_johnsonRel]
  exact key hv

/-- A nonzero common eigenvector `v ∈ U_j` of the matrices `A_i` lies in a layer `U_m`, `m ≤ j`,
for which its eigenvalues are the Eberlein values of index `m`. -/
private theorem exists_le_mem_johnsonLayer {p : Fin (k + 1) → ℝ}
    {v : Set.powersetCard α k → ℝ} (hv0 : v ≠ 0) (hp : ∀ i, adjMat johnsonRel i *ᵥ v = p i • v)
    {j : ℕ} (hv : v ∈ johnsonLayer α k j) :
    ∃ m ≤ j, v ∈ johnsonLayer α k m ∧
      ∀ i : Fin (k + 1), p i = eberlein (Fintype.card α) k i m := by
  induction j with
  | zero =>
    exact ⟨0, le_rfl, hv, fun i => smul_left_injective ℝ hv0
      ((hp i).symm.trans (adjMat_mulVec_of_mem_johnsonLayer_zero i hv))⟩
  | succ j ih =>
    by_cases hvj : v ∈ johnsonLayer α k j
    · obtain ⟨m, hm, h⟩ := ih hvj
      exact ⟨m, hm.trans j.le_succ, h⟩
    · refine ⟨j + 1, le_rfl, hv, fun i => ?_⟩
      have h := adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec i hv
      rw [hp, ← sub_smul] at h
      by_contra hne
      exact hvj ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h)

/-- The Eberlein values of all the classes determine the index `m ≤ k` of the layer; class `1`
already does. -/
private theorem eq_of_forall_eberlein_eq (n : ℕ) {l m : ℕ} (hl : l ≤ k) (hm : m ≤ k)
    (h : ∀ i : Fin (k + 1), (eberlein n k i l : ℝ) = eberlein n k i m) : l = m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · exact (eberlein_one_strictAnti n k).injective (Int.cast_injective (h ⟨1, by omega⟩))

/-! ### Primitive idempotents acting by Eberlein values -/

variable {E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ}

/-- The matrix `A_i` acts on the vectors `E_l v` as the entry `P_li` of the first eigenmatrix. -/
private theorem adjMat_mulVec_idempotent_mulVec
    (h : IsAssocScheme (johnsonRel (α := α) (k := k)))
    (hE : IsPrimitiveIdempotents johnsonRel E) (l i : Fin (k + 1))
    (v : Set.powersetCard α k → ℝ) :
    adjMat johnsonRel i *ᵥ (E l *ᵥ v) = eigenmatrix johnsonRel E l i • (E l *ᵥ v) := by
  rw [mulVec_mulVec, adjMat_mul_eq_eigenmatrix_smul h hE, smul_mulVec]

/-- Every row of the first eigenmatrix consists of the Eberlein values of some index `j ≤ k`. -/
private theorem exists_eigenmatrix_eq_eberlein
    (h : IsAssocScheme (johnsonRel (α := α) (k := k)))
    (hE : IsPrimitiveIdempotents johnsonRel E) (l : Fin (k + 1)) :
    ∃ j : Fin (k + 1), ∀ i,
      eigenmatrix johnsonRel E l i = eberlein (Fintype.card α) k i j := by
  obtain ⟨v, hv⟩ : ∃ v, E l *ᵥ v ≠ 0 := by
    by_contra! h
    exact hE.ne_zero l (ext_of_mulVec_single fun B => by rw [h, zero_mulVec])
  obtain ⟨m, hm, -, hp⟩ := exists_le_mem_johnsonLayer hv
    (fun i => adjMat_mulVec_idempotent_mulVec h hE l i v)
    ((span_range_containsVec_self_eq_top (α := α) k).ge Submodule.mem_top)
  exact ⟨⟨m, Nat.lt_succ_of_le hm⟩, hp⟩

/-- An idempotent that acts by the Eberlein values of index `j` maps every vector into `U_j`. -/
private theorem idempotent_mulVec_mem_johnsonLayer
    (h : IsAssocScheme (johnsonRel (α := α) (k := k)))
    (hE : IsPrimitiveIdempotents johnsonRel E) {l j : Fin (k + 1)}
    (hj : ∀ i, eigenmatrix johnsonRel E l i = eberlein (Fintype.card α) k i j)
    (v : Set.powersetCard α k → ℝ) : E l *ᵥ v ∈ johnsonLayer α k j := by
  by_cases hv : E l *ᵥ v = 0
  · exact hv ▸ zero_mem _
  obtain ⟨m, hm, hmem, hp⟩ := exists_le_mem_johnsonLayer hv
    (fun i => adjMat_mulVec_idempotent_mulVec h hE l i v)
    ((span_range_containsVec_self_eq_top (α := α) k).ge Submodule.mem_top)
  obtain rfl := eq_of_forall_eberlein_eq (k := k) _ hm j.is_le fun i => (hp i).symm.trans (hj i)
  exact hmem

/-- An idempotent that acts by the Eberlein values of index `j` kills `U_m` for `m < j`. -/
private theorem idempotent_mulVec_eq_zero
    (h : IsAssocScheme (johnsonRel (α := α) (k := k)))
    (hE : IsPrimitiveIdempotents johnsonRel E) {l j : Fin (k + 1)}
    (hj : ∀ i, eigenmatrix johnsonRel E l i = eberlein (Fintype.card α) k i j)
    {m : ℕ} (hm : m < j) {v : Set.powersetCard α k → ℝ} (hv : v ∈ johnsonLayer α k m) :
    E l *ᵥ v = 0 := by
  -- `E l` is a combination of the `A_i`, so it preserves `U_m`.
  have hmem : E l *ᵥ v ∈ johnsonLayer α k m := by
    obtain ⟨c, hc⟩ := (mem_bmAlgebra_iff_exists_sum _).1 (hE.mem_bmAlgebra l)
    rw [← hc, sum_mulVec]
    refine sum_mem fun i _ => ?_
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ (adjMat_johnsonRel_mulVec_mem_span_containsVec i hv)
  by_contra hne
  obtain ⟨m', hm', -, hp⟩ := exists_le_mem_johnsonLayer hne
    (fun i => adjMat_mulVec_idempotent_mulVec h hE l i v) hmem
  have := eq_of_forall_eberlein_eq (k := k) _ (by omega) j.is_le fun i => (hp i).symm.trans (hj i)
  omega

/-- Some family of primitive idempotents of the Johnson scheme has the Eberlein values as its first
eigenmatrix. -/
private theorem exists_isPrimitiveIdempotents_eigenmatrix_eq_eberlein
    (hn : 2 * k ≤ Fintype.card α) :
    ∃ E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ,
      IsPrimitiveIdempotents johnsonRel E ∧
        ∀ i j, eigenmatrix johnsonRel E j i = eberlein (Fintype.card α) k i j := by
  have h := isAssocScheme_johnsonRel hn
  obtain ⟨E, hE⟩ := h.exists_isPrimitiveIdempotents
  choose τ hτ using exists_eigenmatrix_eq_eberlein h hE
  -- Equal indices give equal rows of the eigenmatrix, which is invertible.
  have hP : IsUnit (eigenmatrix johnsonRel E) :=
    .of_mul_eq_one _ (eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE)
  have hinj : Function.Injective τ := fun l l' hl =>
    (linearIndependent_rows_of_isUnit hP).injective (funext fun i => by
      rw [row_apply, row_apply, hτ, hτ, hl])
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have hσ (j : Fin (k + 1)) : τ (σ.symm j) = j := σ.apply_symm_apply j
  have hσ0 : σ.symm 0 = 0 := by
    refine σ.symm_apply_eq.2 (Fin.ext (eq_of_forall_eberlein_eq (Fintype.card α)
      (Nat.zero_le k) (τ 0).is_le fun i => ?_))
    refine Eq.trans ?_ (hτ 0 i)
    rw [eigenmatrix_apply_zero_left h hE, valency_johnsonRel (by omega), Fin.val_zero,
      eberlein_zero_right, Int.cast_natCast]
  refine ⟨E ∘ σ.symm, ⟨(CompleteOrthogonalIdempotents.equiv σ.symm).2 hE.complete,
    fun j => hE.ne_zero _, fun j => hE.mem_bmAlgebra _, ?_⟩, fun i j => ?_⟩
  · rw [Function.comp_apply, hσ0, hE.apply_zero]
  · rw [eigenmatrix_apply, Function.comp_apply, ← eigenmatrix_apply, hτ, hσ]

/-- If the first eigenmatrix consists of the Eberlein values, then the range of `E_0 + ⋯ + E_j` is
`U_j`. -/
private theorem range_sum_Iic_eq_johnsonLayer
    (h : IsAssocScheme (johnsonRel (α := α) (k := k)))
    (hE : IsPrimitiveIdempotents johnsonRel E)
    (hP : ∀ i j, eigenmatrix johnsonRel E j i = eberlein (Fintype.card α) k i j)
    (j : Fin (k + 1)) :
    LinearMap.range (∑ l ∈ Iic j, E l).mulVecLin = johnsonLayer α k j := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, sum_mulVec]
    refine sum_mem fun l hl => ?_
    exact span_range_containsVec_mono (Fin.le_def.1 (mem_Iic.1 hl)) j.is_le
      (idempotent_mulVec_mem_johnsonLayer h hE (hP · l) v)
  · intro v hv
    refine ⟨v, ?_⟩
    rw [mulVecLin_apply, sum_mulVec]
    calc ∑ l ∈ Iic j, E l *ᵥ v = ∑ l, E l *ᵥ v :=
          sum_subset (subset_univ _) fun l _ hl =>
            idempotent_mulVec_eq_zero h hE (hP · l) (Fin.lt_def.1 (not_le.1 (mt mem_Iic.2 hl))) hv
      _ = v := by rw [← sum_mulVec, hE.complete.complete, one_mulVec]

/-! ### The eigenmatrix theorem -/

/-- **The eigenmatrix of the Johnson scheme.** For `2k ≤ card α`, the Johnson relations on the
`k`-subsets of a finite type `α` form a symmetric association scheme with `k` classes, and its
primitive idempotents can be indexed as `E_0, …, E_k` so that
`P_ji = eberlein (Fintype.card α) k i j`, the cumulative sums of the idempotents have trace
`(Fintype.card α).choose j`, and the range of `E_0 + ⋯ + E_j` is spanned by the vectors
`T.containsVec k` over all `j`-element subsets `T` of `α`. -/
theorem johnson_eigenmatrix_general (hn : 2 * k ≤ Fintype.card α) :
    IsAssocScheme (johnsonRel (α := α) (k := k)) ∧
      ∃ E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ,
        IsPrimitiveIdempotents (johnsonRel (α := α) (k := k)) E ∧
        (∀ i j : Fin (k + 1),
          eigenmatrix (johnsonRel (α := α) (k := k)) E j i =
            (eberlein (Fintype.card α) k i j : ℝ)) ∧
        ∀ j : Fin (k + 1),
          ∑ l ∈ Finset.Iic j, (E l).trace = (Fintype.card α).choose j ∧
            LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
              Submodule.span ℝ
                (Set.range fun T : Set.powersetCard α (j : ℕ) => T.val.containsVec k) := by
  obtain ⟨E, hE, hP⟩ := exists_isPrimitiveIdempotents_eigenmatrix_eq_eberlein hn
  have h := isAssocScheme_johnsonRel hn
  refine ⟨h, E, hE, hP, fun j => ?_⟩
  have hrange := range_sum_Iic_eq_johnsonLayer h hE hP j
  refine ⟨?_, by rw [toLin'_apply', hrange]⟩
  rw [← trace_sum, Matrix.IsIdempotentElem.trace_eq_rank
    hE.complete.toOrthogonalIdempotents.isIdempotentElem_sum, ← finrank_range_mulVecLin, hrange,
    finrank_span_range_containsVec j.is_le (by omega)]

/-- **The eigenmatrix of the Johnson scheme** on the `k`-subsets of `Fin n`: for `2k ≤ n`, the
Johnson relations form a symmetric association scheme with `k` classes, and its primitive
idempotents can be indexed as `E_0, …, E_k` so that `P_ji = eberlein n k i j`,
`tr (E_0 + ⋯ + E_j) = C(n, j)`, and the range of `E_0 + ⋯ + E_j` is spanned by the indicators
`T.containsVec k` of the `k`-sets containing a `j`-set `T`. -/
theorem johnson_eigenmatrix {n k : ℕ} (hn : 2 * k ≤ n) :
    IsAssocScheme (johnsonRel (α := Fin n) (k := k)) ∧
      ∃ E : Fin (k + 1) → Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℝ,
        IsPrimitiveIdempotents (johnsonRel (α := Fin n) (k := k)) E ∧
        (∀ i j : Fin (k + 1),
          eigenmatrix (johnsonRel (α := Fin n) (k := k)) E j i = (eberlein n k i j : ℝ)) ∧
        ∀ j : Fin (k + 1),
          ∑ l ∈ Finset.Iic j, (E l).trace = n.choose j ∧
            LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
              Submodule.span ℝ
                (Set.range fun T : Set.powersetCard (Fin n) (j : ℕ) => T.val.containsVec k) := by
  simpa only [Fintype.card_fin] using
    johnson_eigenmatrix_general (α := Fin n) (k := k) (by rwa [Fintype.card_fin])

end Eigenmatrix

/-- **Designs in the Johnson scheme.** For `2k ≤ |α|`, `t ≤ k` and the primitive idempotents of
the Johnson scheme in their standard order, meaning that the column space of `E_0 + ⋯ + E_j` is
`U_j`, the span of the vectors `T.containsVec k` with `#T = j`, a family `Y` of `k`-subsets of a
finite type `α` is a Delsarte `t`-design exactly when every `t`-subset lies in the same number of
members of `Y`. The hypothesis `2 * k ≤ Fintype.card α` makes the Johnson relations an association
scheme. The hypothesis `t ≤ k` is necessary: for `t > k` no `t`-subset lies in any block, so the
count condition holds vacuously for every `Y`. -/
theorem isDesign_johnson_iff {α : Type*} [Fintype α] [DecidableEq α] {k t : ℕ}
    (hn : 2 * k ≤ Fintype.card α) (ht : t ≤ k)
    {E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ}
    (hE : IsPrimitiveIdempotents (johnsonRel (α := α) (k := k)) E)
    (hspan : ∀ j : Fin (k + 1),
      LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
        Submodule.span ℝ (Set.range fun T : Set.powersetCard α (j : ℕ) =>
          T.val.containsVec k))
    (Y : Finset (Set.powersetCard α k)) :
    IsDesign (johnsonRel (α := α) (k := k)) E t Y ↔
      ∃ c : ℕ, ∀ T : Finset α, #T = t → #{B ∈ Y | T ⊆ B.val} = c := by
  classical
  have hscheme : IsAssocScheme (johnsonRel (α := α) (k := k)) :=
    isAssocScheme_johnsonRel (α := α) (k := k) hn
  have hmain := isDesign_iff_forall_sum_eq (d := k) hscheme hE ht Y
  have hcrit := Finset.card_filter_subset_eq_iff_sum_eq_mul_sum (α := α) (t := t) (k := k)
    (Y := Y)
  rw [hmain, ← Matrix.toLin'_apply' (∑ l ∈ Finset.Iic
    (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)), E l), hspan ⟨t, Nat.lt_succ_of_le ht⟩]
  simp only [Fin.val_mk]
  rw [← hcrit]
  have ht_le_card : t ≤ Fintype.card α := by omega
  constructor
  · intro h
    obtain ⟨T₀, -, hT₀⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (n := t)
        (by simpa using ht_le_card)
    exact ⟨#{B ∈ Y | T₀ ⊆ B.val},
      fun T hT => h ⟨T, Set.powersetCard.mem_iff.mpr hT⟩
        ⟨T₀, Set.powersetCard.mem_iff.mpr hT₀⟩⟩
  · rintro ⟨c, hc⟩ T U
    rw [hc T.val (Set.powersetCard.card_eq T), hc U.val (Set.powersetCard.card_eq U)]
/-- The all-ones vector is an eigenvector of `A_i`, with the Eberlein value for `j = 0`, the valency
`C(k, i) C(n - k, i)`, as eigenvalue. -/
theorem adjMat_johnsonRel_mulVec_one [Fintype α] (i : Fin (k + 1)) :
    adjMat (johnsonRel (α := α)) i *ᵥ 1 = (eberlein (Fintype.card α) k i 0 : ℝ) • 1 := by
  ext B
  simp only [mulVec, dotProduct_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    sum_adjMat_apply, card_filter_johnsonRel, eberlein_zero_right, Int.cast_natCast]

open Module Polynomial in
/-- **The characteristic polynomials of the Johnson matrices.** For `k ≤ n`, the adjacency matrix
`A_i` of the Johnson relations on the `k`-subsets of an `n`-set has the root `eberlein n k i 0`
once and the roots `eberlein n k i j` with multiplicity `C(n, j) - C(n, j - 1)` for
`1 ≤ j ≤ min k (n - k)`; for `2 * k ≤ n`, when the relations form a scheme, the last `j` is `k`.
Values that coincide for different `j` add their multiplicities. -/
theorem charpoly_adjMat_johnsonRel [Fintype α] (hk : k ≤ Fintype.card α) (i : Fin (k + 1)) :
    (adjMat (johnsonRel (α := α)) i).charpoly =
      (X - C (eberlein (Fintype.card α) k i 0 : ℝ)) *
        ∏ j ∈ range (min k (Fintype.card α - k)),
          (X - C (eberlein (Fintype.card α) k i (j + 1) : ℝ)) ^
            ((Fintype.card α).choose (j + 1) - (Fintype.card α).choose j) := by
  set n := Fintype.card α
  let U (j : ℕ) : Submodule ℝ (Set.powersetCard α k → ℝ) :=
    Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)
  have hU (j : ℕ) (hj : j ≤ min k (n - k)) : finrank ℝ (U j) = n.choose j :=
    finrank_span_range_containsVec (by omega) (by omega)
  -- The filtration `0 ≤ U_0 ≤ ⋯ ≤ U_m`, whose last step is everything for `m = min k (n - k)`.
  let F : Fin (min k (n - k) + 2) → Submodule ℝ (Set.powersetCard α k → ℝ) :=
    Fin.cons ⊥ fun j => U j
  have h0 : F 0 = ⊥ := Fin.cons_zero _ _
  have hsucc (j : Fin (min k (n - k) + 1)) : F j.succ = U j := Fin.cons_succ _ _ j
  have hcast (j : Fin (min k (n - k))) : F j.succ.castSucc = U j := by
    rw [← Fin.succ_castSucc, hsucc, Fin.val_castSucc]
  have hmono (j : Fin (min k (n - k) + 1)) : F j.castSucc ≤ F j.succ := by
    cases j using Fin.cases with
    | zero => simp [h0]
    | succ j =>
      rw [hcast, hsucc, Fin.val_succ]
      exact span_range_containsVec_mono (Nat.le_succ j) (by omega)
  have htop : F (Fin.last _) = ⊤ := by
    rw [← Fin.succ_last, hsucc, Fin.val_last]
    rcases le_total k (n - k) with h | h
    · simpa only [min_eq_left h] using span_range_containsVec_self_eq_top k
    · simpa only [min_eq_right h] using span_range_containsVec_eq_top h (by omega)
  have hrank (j : Fin (min k (n - k) + 1)) :
      finrank ℝ ((F j.succ).Subquotient (F j.castSucc)) =
        finrank ℝ (F j.succ) - finrank ℝ (F j.castSucc) := by
    rw [← (Submodule.comapSubtypeEquivOfLe (hmono j)).finrank_eq]
    exact Submodule.finrank_quotient _
  rw [← charpoly_mulVecLin, LinearMap.charpoly_eq_prod_X_sub_C_pow_of_sub_smul_mem
    (θ := fun j => (eberlein n k i j : ℝ)) hmono h0 htop ?_, Fin.prod_univ_succ, prod_range]
  · congr 1
    · rw [hrank, Fin.castSucc_zero, h0, finrank_bot, Nat.sub_zero, hsucc, Fin.val_zero,
        hU 0 (by omega), Nat.choose_zero_right, pow_one]
    · refine prod_congr rfl fun j _ => ?_
      rw [hrank, hcast, hsucc, Fin.val_succ, hU (j + 1) (by omega), hU j (by omega)]
  · intro j v hv
    rw [mulVecLin_apply]
    cases j using Fin.cases with
    | zero =>
      rw [hsucc, Fin.val_zero] at hv
      have h1 : U 0 ≤ ℝ ∙ (1 : Set.powersetCard α k → ℝ) := Submodule.span_le.2 <| by
        rintro _ ⟨T, rfl⟩
        simp [Submodule.mem_span_singleton_self]
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h1 hv)
      rw [mulVec_smul, adjMat_johnsonRel_mulVec_one, Fin.val_zero, smul_comm, sub_self]
      exact zero_mem _
    | succ j =>
      rw [hsucc, Fin.val_succ] at hv
      rw [hcast, Fin.val_succ]
      exact adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec i hv

end TauCeti
