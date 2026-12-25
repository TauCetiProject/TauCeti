/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado.Basic
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Kneser
import TauCeti.Data.Nat.Choose.Basic

/-!
# Uniqueness in the Erdős–Ko–Rado theorem

Let `α` be a finite type with `n` elements and let `2k < n`. An intersecting family of
`C(n - 1, k - 1)` subsets of `α` of size `k` consists of all `k`-subsets through one point.

The proof is spectral, with the results of `TauCeti.Combinatorics.SimpleGraph.Spectrum.Kneser`. The
adjacency matrix of the Kneser graph `KG(α, k)` is the matrix of class `k` of the Johnson scheme. It
preserves the filtration `U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_k`, where `U_j` is the span of the vectors
`T.containsVec k` with `#T = j`, and acts on `U_j / U_(j - 1)` as the scalar
`eberlein n k k j = (-1)^j C(n - k - j, k - j)`. Hence its smallest eigenvalue is
`-C(n - k - 1, k - 1)`, and every eigenvector for that eigenvalue lies in `U_1`. A family of
`C(n - 1, k - 1)` members attains equality in Hoffman's ratio bound, so its characteristic vector
lies in `U_1`, that is, it has the form `B ↦ ∑ p ∈ B, x p` for some weights `x : α → ℝ`. A point of
maximal weight then lies in every member of the family.

## Main results

* `TauCeti.exists_eq_filter_mem_of_intersecting`: uniqueness in the Erdős–Ko–Rado theorem for
  subsets of a finite type.
* `TauCeti.eq_star_of_intersecting`: the same statement for subsets of `Fin n`.

## References

* D. Ellis, *Intersection problems in extremal combinatorics: theorems, techniques and questions
  old and new*, arXiv:2107.06371, Theorems 1.3 and 1.5.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7, for
  the eigenvalues of the Kneser graph and the spectral proof of the Erdős–Ko–Rado bound.
-/

public section

open Finset Matrix SimpleGraph

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The layer `U_j` of the containment filtration on functions of `k`-subsets. -/
private abbrev containsSpan (α : Type*) [DecidableEq α] (k j : ℕ) :
    Submodule ℝ (Set.powersetCard α k → ℝ) :=
  Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)

/-- The characteristic vector of a coclique of `C(|α| - 1, k - 1)` vertices of the Kneser graph,
carried to the vertices of the Johnson scheme, lies in the layer `U_1`. -/
private theorem indicator_mem_containsSpan_one (hk : 0 < k) (hn : 2 * k < Fintype.card α)
    {S : Finset {s : Finset α | s.card = k}} (hS : (kneserGraph α k).IsIndepSet (S : Set _))
    (hcard : #S = (Fintype.card α - 1).choose (k - 1)) :
    (S : Set {s : Finset α | s.card = k}).indicator (1 : {s : Finset α | s.card = k} → ℝ) ∘
      (kneserVertexEquiv α k).symm ∈ containsSpan α k 1 := by
  have hN : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
    Fintype.card_finset_len k
  have hN0 : 0 < Fintype.card {s : Finset α | s.card = k} := hN ▸ Nat.choose_pos (by omega)
  have : Nonempty {s : Finset α | s.card = k} := Fintype.card_pos_iff.1 hN0
  have hθ := smallestEigenvalue_kneserGraph hk hn.le
  -- The coclique attains Hoffman's ratio bound, which gives an eigenvector for `-C(n-k-1, k-1)`.
  have hw := adjMatrix_mulVec_eq_smallestEigenvalue_smul_of_eq
    (isRegularOfDegree_kneserGraph (α := α) hk) hS (by
      rw [hθ, hcard, hN, sub_neg_eq_add, neg_neg]
      exact_mod_cast Nat.choose_mul_choose_add_choose_eq hk hn.le)
  rw [hθ] at hw
  have hU := mem_span_containsVec_of_adjMat_mulVec_eq_smul hk
    (adjMat_johnsonRel_mulVec_eq_smul_of_kneserGraph hk hw)
    fun m hm1 hm => by exact_mod_cast (neg_choose_lt_eberlein hn hm hm1.ne').ne
  -- Add a constant function, which lies in `U_0 ⊆ U_1`, and divide by the number of vertices.
  have h1 : (#S : ℝ) • (1 : Set.powersetCard α k → ℝ) ∈ containsSpan α k 1 :=
    span_range_containsVec_mono zero_le_one hk (mem_span_range_containsVec_zero_iff.2 ⟨_, rfl⟩)
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hN0.ne' :
    (Fintype.card {s : Finset α | s.card = k} : ℝ) ≠ 0)).1 ?_
  convert add_mem hU h1 using 1
  funext B
  simp

/-- If the characteristic function of an intersecting family of `k`-subsets, `2k < |α|`, is
given by weights on the points, then some point lies in every member of the family. -/
private theorem exists_forall_mem_of_weights (hn : 2 * k < Fintype.card α)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Intersecting)
    (hsize : (𝒜 : Set (Finset α)).Sized k) {x : α → ℝ}
    (hx : ∀ B : Finset α, #B = k → (if B ∈ 𝒜 then (1 : ℝ) else 0) = ∑ p ∈ B, x p) :
    ∃ a, ∀ B ∈ 𝒜, a ∈ B := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p, hp⟩ := Finite.exists_max x
  obtain ⟨q, hq⟩ := Finite.exists_min x
  refine ⟨p, fun B hB => by_contra fun hpB => ?_⟩
  -- Take a `(k - 1)`-set `R` avoiding `B`, `p` and `q`.
  have hBk : #B = k := hsize hB
  have hk : 0 < k := hBk ▸ card_pos.2 (ne_empty_iff_nonempty.1 (h𝒜.ne_bot hB))
  obtain ⟨R, hR, hRk⟩ := exists_subset_card_eq (s := (insert p (insert q B))ᶜ) (n := k - 1) (by
    have h1 := card_insert_le p (insert q B)
    have h2 := card_insert_le q B
    rw [card_compl]
    omega)
  have hR' : ∀ r ∈ R, r ≠ p ∧ r ≠ q ∧ r ∉ B := fun r hr => by simpa using hR hr
  have hpR : p ∉ R := fun h => (hR' p h).1 rfl
  have hqR : q ∉ R := fun h => (hR' q h).2.1 rfl
  have hRB : Disjoint R B := disjoint_left.2 fun r hr => (hR' r hr).2.2
  -- `insert p R` is disjoint from `B`, so it is not in the family.
  have hpA : insert p R ∉ 𝒜 := fun h => h𝒜 h hB (disjoint_insert_left.2 ⟨hpB, hRB⟩)
  have h1 := hx (insert p R) (by rw [card_insert_of_notMem hpR]; omega)
  have h2 := hx (insert q R) (by rw [card_insert_of_notMem hqR]; omega)
  rw [ite_eq_right hpA, sum_insert hpR] at h1
  rw [sum_insert hqR] at h2
  have h3 : (0 : ℝ) ≤ if insert q R ∈ 𝒜 then 1 else 0 := by split_ifs <;> norm_num
  -- So `x p ≤ x q`: all weights agree, and `insert p R` has the same total weight as `B`.
  have hconst : ∀ r, x r = x p := fun r => le_antisymm (hp r) (by linarith [hq r])
  have h4 := hx B hBk
  rw [ite_eq_left hB, sum_congr rfl fun r _ => hconst r, sum_const, hBk, nsmul_eq_mul] at h4
  rw [sum_congr rfl fun r _ => hconst r, sum_const, hRk, nsmul_eq_mul, Nat.cast_pred hk] at h1
  linarith

/-- **Uniqueness in the Erdős–Ko–Rado theorem.** If `2k < |α|`, then an intersecting family of
`C(|α| - 1, k - 1)` subsets of `α` of size `k` consists of all `k`-subsets through one point. -/
theorem exists_eq_filter_mem_of_intersecting (hn : 2 * k < Fintype.card α)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Intersecting)
    (hsize : (𝒜 : Set (Finset α)).Sized k)
    (hcard : #𝒜 = (Fintype.card α - 1).choose (k - 1)) :
    ∃ a, 𝒜 = univ.filter fun A : Finset α => #A = k ∧ a ∈ A := by
  have hne : 𝒜.Nonempty := card_pos.1 (hcard ▸ Nat.choose_pos (by omega))
  have hk : 0 < k := by
    obtain ⟨A, hA⟩ := hne
    exact hsize hA ▸ card_pos.2 (ne_empty_iff_nonempty.1 (h𝒜.ne_bot hA))
  have hS : (kneserGraph α k).IsIndepSet
      (𝒜.subtype (· ∈ {s : Finset α | s.card = k}) : Set {s : Finset α | s.card = k}) :=
    fun A hA B hB _ hAB => h𝒜 (mem_subtype.1 hA) (mem_subtype.1 hB)
      ((kneserGraph_adj_iff_disjoint hk).1 hAB)
  have hScard : #(𝒜.subtype (· ∈ {s : Finset α | s.card = k})) =
      (Fintype.card α - 1).choose (k - 1) := by
    rw [card_subtype, filter_true_of_mem (fun A hA => by exact hsize hA), hcard]
  obtain ⟨x, hx⟩ :=
    exists_sum_eq_of_mem_span_range_containsVec_one (indicator_mem_containsSpan_one hk hn hS hScard)
  obtain ⟨a, ha⟩ := exists_forall_mem_of_weights hn h𝒜 hsize (x := x) fun B hB => by
    simpa [Set.indicator_apply] using hx ⟨B, Set.powersetCard.mem_iff.2 hB⟩
  refine ⟨a, eq_of_subset_of_card_le (fun A hA => by simp [hsize hA, ha A hA]) ?_⟩
  rw [hcard, ← card_kneserStar hk a, ← card_map (Function.Embedding.subtype _)]
  refine card_le_card fun A hA => ?_
  obtain ⟨hAk, haA⟩ := (mem_filter.1 hA).2
  exact mem_map.2 ⟨⟨A, hAk⟩, mem_kneserStar.2 haA, rfl⟩

/-- **Uniqueness in the Erdős–Ko–Rado theorem** for subsets of `Fin n`: if `2k < n`, then an
intersecting family of `C(n - 1, k - 1)` subsets of size `k` consists of all `k`-subsets through
one point. -/
theorem eq_star_of_intersecting {n k : ℕ} (hn : 2 * k < n) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting) (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hcard : #𝒜 = (n - 1).choose (k - 1)) :
    ∃ a, 𝒜 = univ.filter fun A : Finset (Fin n) => #A = k ∧ a ∈ A :=
  exists_eq_filter_mem_of_intersecting (by rwa [Fintype.card_fin]) h𝒜 hk
    (by rwa [Fintype.card_fin])

end TauCeti
