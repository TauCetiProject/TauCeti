/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.AssociationScheme.Johnson
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado

/-!
# Uniqueness in the Erdős–Ko–Rado theorem

Let `α` be a finite type with `n` elements and let `2k < n`. An intersecting family of
`C(n - 1, k - 1)` subsets of `α` of size `k` consists of all `k`-subsets through one point.

The proof is spectral. The adjacency matrix of the Kneser graph `KG(α, k)` is the matrix of class
`k` of the Johnson scheme. It preserves the filtration `U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_k`, where `U_j` is the
span of the vectors `T.containsVec k` with `#T = j`, and acts on `U_j / U_(j - 1)` as the scalar
`eberlein n k k j = (-1)^j C(n - k - j, k - j)`. Hence its smallest eigenvalue is
`-C(n - k - 1, k - 1)`, and every eigenvector for that eigenvalue lies in `U_1`. A family of
`C(n - 1, k - 1)` members attains equality in Hoffman's ratio bound, so its characteristic vector
lies in `U_1`, that is, it has the form `B ↦ ∑ p ∈ B, x p` for some weights `x : α → ℝ`. A point of
maximal weight then lies in every member of the family.

## Main results

* `TauCeti.smallestEigenvalue_kneserGraph`: for `1 ≤ k` and `2k ≤ n`, the smallest eigenvalue of
  `KG(α, k)` is `-C(n - k - 1, k - 1)`.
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

/-! ### The Kneser matrix on the containment filtration -/

/-- The layer `U_j` of the containment filtration on functions of `k`-subsets. -/
private abbrev containsSpan (α : Type*) [DecidableEq α] (k j : ℕ) :
    Submodule ℝ (Set.powersetCard α k → ℝ) :=
  Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)

omit [Fintype α] in
/-- For `k ≥ 1` the adjacency matrix of the Kneser graph is the matrix of class `k` of the Johnson
scheme. -/
private theorem adjMat_johnsonRel_last_apply (hk : 0 < k) (A B : {s : Finset α | s.card = k}) :
    adjMat (johnsonRel (α := α) (k := k)) (Fin.last k) A B =
      (kneserGraph α k).adjMatrix ℝ A B := by
  refine (adjMat_apply _ _ _ _).trans
    ((if_congr ?_ rfl rfl).trans (adjMatrix_apply (kneserGraph α k) A B).symm)
  refine (johnsonRel_eq_iff_card_inter A B _).trans
    (Iff.trans ?_ (kneserGraph_adj_iff_disjoint hk).symm)
  rw [Fin.val_last, Nat.sub_self, card_eq_zero, disjoint_iff_inter_eq_empty]

/-- For `k ≥ 1`, an eigenvector of the Kneser graph is an eigenvector of the class `k` matrix of the
Johnson scheme, for the same eigenvalue. The two index types `{s : Finset α | s.card = k}` and
`Set.powersetCard α k` are the same by definition; this lemma is the passage between them. -/
private theorem adjMat_johnsonRel_mulVec_eq_smul (hk : 0 < k) {μ : ℝ}
    {v : {s : Finset α | s.card = k} → ℝ}
    (hv : (kneserGraph α k).adjMatrix ℝ *ᵥ v = μ • v) :
    adjMat (johnsonRel (α := α) (k := k)) (Fin.last k) *ᵥ v =
      μ • (v : Set.powersetCard α k → ℝ) := by
  funext A
  exact (@Fintype.sum_equiv _ _ _ (_) (_) _ (Equiv.refl _) _ _ fun B =>
    congrArg (· * v B) (adjMat_johnsonRel_last_apply hk A B)).trans (congrFun hv A)

/-- An eigenvector in `U_(j + 1)` lies in `U_j` unless its eigenvalue is the Eberlein value of
index `j + 1`. -/
private theorem mem_containsSpan_of_mem_succ {i : Fin (k + 1)} {j : ℕ} {μ : ℝ}
    {v : Set.powersetCard α k → ℝ} (hv : adjMat johnsonRel i *ᵥ v = μ • v)
    (hμ : μ ≠ eberlein (Fintype.card α) k i (j + 1)) (hmem : v ∈ containsSpan α k (j + 1)) :
    v ∈ containsSpan α k j := by
  have h := adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec i hmem
  rw [hv, ← sub_smul] at h
  exact (Submodule.smul_mem_iff _ (sub_ne_zero.2 hμ)).1 h

/-- An eigenvector lies in `U_j` when its eigenvalue is none of the Eberlein values of index
`j + 1, …, k`. -/
private theorem mem_containsSpan_of_forall_ne {i : Fin (k + 1)} {j : ℕ} (hj : j ≤ k) {μ : ℝ}
    {v : Set.powersetCard α k → ℝ} (hv : adjMat johnsonRel i *ᵥ v = μ • v)
    (hμ : ∀ m, j < m → m ≤ k → μ ≠ eberlein (Fintype.card α) k i m) :
    v ∈ containsSpan α k j := by
  induction hj using Nat.decreasingInduction with
  | self => exact (span_range_containsVec_self_eq_top (α := α) k).ge Submodule.mem_top
  | of_succ m hm ih =>
    exact mem_containsSpan_of_mem_succ hv (hμ _ (Nat.lt_succ_self m) hm)
      (ih fun l hl => hμ l (by omega))

omit [Fintype α] in
/-- The bottom layer `U_0` consists of the constant functions. -/
private theorem mem_containsSpan_zero_iff {v : Set.powersetCard α k → ℝ} :
    v ∈ containsSpan α k 0 ↔ ∃ c : ℝ, c • (1 : Set.powersetCard α k → ℝ) = v := by
  have h : (Set.range fun T : Set.powersetCard α 0 => T.val.containsVec k) = {1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨∅, card_empty⟩, containsVec_empty k⟩, ?_⟩
    rintro _ ⟨T, rfl⟩
    simp only [card_eq_zero.1 (Set.powersetCard.card_eq T), containsVec_empty]
  rw [containsSpan, h, Submodule.mem_span_singleton]

/-- Every eigenvalue of the Kneser graph is one of the Eberlein values `eberlein n k k m`. -/
private theorem exists_eq_eberlein (hk : 0 < k) {μ : ℝ}
    {v : {s : Finset α | s.card = k} → ℝ} (hv0 : v ≠ 0)
    (hv : (kneserGraph α k).adjMatrix ℝ *ᵥ v = μ • v) :
    ∃ m ≤ k, μ = eberlein (Fintype.card α) k k m := by
  by_contra! h
  obtain ⟨c, hc⟩ := mem_containsSpan_zero_iff.1 (mem_containsSpan_of_forall_ne (Nat.zero_le k)
    (adjMat_johnsonRel_mulVec_eq_smul hk hv) fun m _ hm => h m hm)
  obtain rfl : c • (1 : {s : Finset α | s.card = k} → ℝ) = v := hc
  have hreg := isRegularOfDegree_kneserGraph (α := α) hk
  have h1 : (kneserGraph α k).adjMatrix ℝ *ᵥ 1 = ((Fintype.card α - k).choose k : ℝ) • 1 :=
    hreg.adjMatrix_mulVec_one
  rw [mulVec_smul, h1, smul_comm, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at hv
  exact hv.elim (fun h0 => h 0 (Nat.zero_le k) (by simp [← h0])) hv0

/-! ### The smallest eigenvalue -/

/-- Moving down a diagonal of Pascal's triangle strictly increases the binomial coefficients. -/
private theorem choose_lt_choose_add_add {a b : ℕ} (h : b < a) (r : ℕ) :
    a.choose b < (a + (r + 1)).choose (b + (r + 1)) := by
  induction r with
  | zero => exact Nat.choose_succ_succ a b ▸ Nat.lt_add_of_pos_right (Nat.choose_pos h)
  | succ r ih => exact ih.trans_le (Nat.choose_succ_succ _ _ ▸ Nat.le_add_right _ _)

/-- Among the Eberlein values of class `k`, that of index `1` is strictly the smallest. -/
private theorem neg_choose_lt_eberlein {n m : ℕ} (hn : 2 * k < n) (hmk : m ≤ k) (hm : m ≠ 1) :
    -((n - k - 1).choose (k - 1) : ℝ) < eberlein n k k m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [eberlein_zero_right, Nat.choose_self, one_mul, Int.cast_natCast]
    have h1 : 0 < (n - k).choose k := Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < (n - k).choose k := Nat.cast_pos.2 h1
    linarith [Nat.cast_nonneg (α := ℝ) ((n - k - 1).choose (k - 1))]
  · have h : (n - k - m).choose (k - m) < (n - k - 1).choose (k - 1) := by
      have h := choose_lt_choose_add_add (a := n - k - m) (b := k - m) (by omega) (m - 2)
      rwa [show n - k - m + (m - 2 + 1) = n - k - 1 by omega,
        show k - m + (m - 2 + 1) = k - 1 by omega] at h
    refine neg_lt_of_abs_lt ?_
    rw [eberlein_self hmk]
    push_cast
    rw [abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast]
    exact Nat.cast_lt.2 h

/-- The binomial identity expressing equality in Hoffman's ratio bound for `KG(α, k)`. -/
private theorem choose_mul_choose_add_choose {n : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    (n - 1).choose (k - 1) * ((n - k).choose k + (n - k - 1).choose (k - 1)) =
      n.choose k * (n - k - 1).choose (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : 2 * (k + 1) + m - 1 = 2 * k + m + 1 := by omega
  have e2 : 2 * (k + 1) + m - (k + 1) = k + m + 1 := by omega
  have e3 : 2 * (k + 1) + m = 2 * k + m + 1 + 1 := by omega
  have h1 := Nat.add_one_mul_choose_eq (2 * k + m + 1) k
  have h2 := Nat.add_one_mul_choose_eq (k + m) k
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, e2, e1]
  rw [e3]
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) ?_
  calc _ = (2 * k + m + 1).choose k * ((k + m + 1).choose (k + 1) * (k + 1) +
        (k + 1) * (k + m).choose k) := by rw [Nat.succ_eq_add_one]; ring
    _ = (2 * k + m + 1 + 1) * (2 * k + m + 1).choose k * (k + m).choose k := by
      rw [← h2]; ring
    _ = _ := by rw [h1, Nat.succ_eq_add_one]; ring

/-- For `1 ≤ k` and `2k ≤ |α|`, the smallest eigenvalue of the Kneser graph `KG(α, k)` is
`-C(|α| - k - 1, k - 1)`. -/
theorem smallestEigenvalue_kneserGraph (hk : 0 < k) (hn : 2 * k ≤ Fintype.card α)
    [Nonempty {s : Finset α | s.card = k}] :
    (kneserGraph α k).smallestEigenvalue =
      -((Fintype.card α - k - 1).choose (k - 1) : ℝ) := by
  refine le_antisymm ?_ ?_
  · -- Hoffman's ratio bound holds for the stars, which attain it at the claimed value.
    have hoff := indepNum_mul_le (isRegularOfDegree_kneserGraph (α := α) hk)
    have hcard : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
      Fintype.card_finset_len k
    rw [indepNum_kneserGraph hn, hcard] at hoff
    have hid : ((Fintype.card α - 1).choose (k - 1) : ℝ) * ((Fintype.card α - k).choose k +
        (Fintype.card α - k - 1).choose (k - 1)) =
          (Fintype.card α).choose k * (Fintype.card α - k - 1).choose (k - 1) := by
      exact_mod_cast choose_mul_choose_add_choose hk hn
    have hlt : ((Fintype.card α - 1).choose (k - 1) : ℝ) < (Fintype.card α).choose k := by
      have h := choose_lt_choose_add_add (a := Fintype.card α - 1) (b := k - 1) (by omega) 0
      rw [show Fintype.card α - 1 + (0 + 1) = Fintype.card α by omega,
        show k - 1 + (0 + 1) = k by omega] at h
      exact Nat.cast_lt.2 h
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
    linarith
  · obtain ⟨v, hv1, hv⟩ :=
      (kneserGraph α k).exists_dotProduct_self_eq_one_and_mulVec_eq_adjEigenvalues_smul
        ⟨_, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    rw [smallestEigenvalue_def]
    obtain ⟨m, hm, hμ⟩ := exists_eq_eberlein hk (by rintro rfl; simp at hv1) hv
    rw [hμ]
    by_cases hm1 : m = 1
    · simp [hm1, eberlein_self (n := Fintype.card α) (Nat.succ_le_of_lt hk)]
    · rcases hn.lt_or_eq with hn | hn
      · exact (neg_choose_lt_eberlein hn hm hm1).le
      · -- For `|α| = 2k` the graph is a perfect matching, with eigenvalues `1` and `-1`.
        rw [eberlein_self hm, ← hn, show 2 * k - k - m = k - m by omega,
          show 2 * k - k - 1 = k - 1 by omega, Nat.choose_self, Nat.choose_self]
        rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]

/-! ### Maximum intersecting families -/

omit [Fintype α] in
/-- A function in the layer `U_1` is given by weights on the points. -/
private theorem exists_weights_of_mem_containsSpan_one {v : Set.powersetCard α k → ℝ}
    (hv : v ∈ containsSpan α k 1) : ∃ x : α → ℝ, ∀ B, v B = ∑ p ∈ B.val, x p := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨T, rfl⟩ := hu
    obtain ⟨p, hp⟩ := card_eq_one.1 (Set.powersetCard.card_eq T)
    exact ⟨Pi.single p 1, fun B => by simp [hp, sum_pi_single']⟩
  | zero => exact ⟨0, fun B => by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hw
    exact ⟨x + y, fun B => by simp [hx, hy, sum_add_distrib]⟩
  | smul c u _ hu =>
    obtain ⟨x, hx⟩ := hu
    exact ⟨c • x, fun B => by simp [hx, mul_sum]⟩

/-- The characteristic vector of a coclique of `C(|α| - 1, k - 1)` vertices of the Kneser graph
lies in the layer `U_1`. -/
private theorem indicator_mem_containsSpan_one (hk : 0 < k) (hn : 2 * k < Fintype.card α)
    {S : Finset {s : Finset α | s.card = k}} (hS : (kneserGraph α k).IsIndepSet (S : Set _))
    (hcard : #S = (Fintype.card α - 1).choose (k - 1)) :
    (fun B => if B ∈ S then (1 : ℝ) else 0) ∈ containsSpan α k 1 := by
  set c : ℝ := Nat.cast ((Fintype.card α - k - 1).choose (k - 1)) with hc
  set d : ℝ := Nat.cast ((Fintype.card α - k).choose k) with hd
  set χ : {s : Finset α | s.card = k} → ℝ := fun B => if B ∈ S then 1 else 0 with hχ
  have hreg := isRegularOfDegree_kneserGraph (α := α) hk
  have hN : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
    Fintype.card_finset_len k
  have : Nonempty {s : Finset α | s.card = k} :=
    Fintype.card_pos_iff.1 (hN ▸ Nat.choose_pos (by omega))
  have hθ := smallestEigenvalue_kneserGraph hk hn.le
  rw [← hc] at hθ
  have hcd : c + d ≠ 0 := by
    have h1 : 0 < (Fintype.card α - k).choose k := Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < d := Nat.cast_pos.2 h1
    exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h2).ne'
  have heq : (#S : ℝ) * (d - (kneserGraph α k).smallestEigenvalue) =
      Fintype.card {s : Finset α | s.card = k} * -(kneserGraph α k).smallestEigenvalue := by
    rw [hθ, hcard, hN, sub_neg_eq_add, neg_neg, hc, hd]
    exact_mod_cast choose_mul_choose_add_choose hk hn.le
  -- Equality in Hoffman's bound: `A χ = c (1 - χ)`.
  have hAχ : (kneserGraph α k).adjMatrix ℝ *ᵥ χ = c • (1 - χ) := by
    ext B
    have h : ((kneserGraph α k).adjMatrix ℝ *ᵥ χ) B =
        #((kneserGraph α k).neighborFinset B ∩ S) := by
      simp [hχ, adjMatrix_mulVec_apply, ← filter_mem_eq_inter]
    rw [h]
    by_cases hB : B ∈ S
    · have h0 : (kneserGraph α k).neighborFinset B ∩ S = ∅ := by
        refine disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun C hC hCS => ?_)
        have hadj := (mem_neighborFinset _ _ _).1 hC
        exact hS hB hCS hadj.ne hadj
      simp [h0, hχ, hB]
    · rw [card_neighbor_inter_eq_of_eq hreg hS heq hB, hθ]
      simp [hχ, hB]
  have hA1 : (kneserGraph α k).adjMatrix ℝ *ᵥ 1 = d • 1 := hreg.adjMatrix_mulVec_one
  -- Hence `χ - c / (c + d)` is an eigenvector for the smallest eigenvalue.
  have hw : (kneserGraph α k).adjMatrix ℝ *ᵥ (χ - (c / (c + d)) • 1) =
      (-c) • (χ - (c / (c + d)) • 1) := by
    rw [mulVec_sub, mulVec_smul, hAχ, hA1]
    ext B
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    field_simp
    ring
  have hU : χ - (c / (c + d)) • 1 ∈ containsSpan α k 1 := by
    exact mem_containsSpan_of_forall_ne hk (adjMat_johnsonRel_mulVec_eq_smul hk hw) fun m hm1 hm =>
      (neg_choose_lt_eberlein hn hm hm1.ne').ne
  have h1 : (c / (c + d)) • (1 : Set.powersetCard α k → ℝ) ∈ containsSpan α k 1 :=
    span_range_containsVec_mono zero_le_one hk (mem_containsSpan_zero_iff.2 ⟨_, rfl⟩)
  exact sub_add_cancel χ _ ▸ add_mem hU h1

/-- If the characteristic function of an intersecting family of `k`-subsets, `2k < |α|`, is
given by weights on the points, then some point lies in every member of the family. -/
private theorem exists_forall_mem_of_weights (hk : 0 < k) (hn : 2 * k < Fintype.card α)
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
  obtain ⟨x, hx⟩ : ∃ x : α → ℝ, ∀ B : {s : Finset α | s.card = k},
      (if B ∈ 𝒜.subtype (· ∈ {s : Finset α | s.card = k}) then (1 : ℝ) else 0) =
        ∑ p ∈ B.val, x p :=
    exists_weights_of_mem_containsSpan_one (indicator_mem_containsSpan_one hk hn hS hScard)
  obtain ⟨a, ha⟩ := exists_forall_mem_of_weights hk hn h𝒜 hsize (x := x)
    fun B hB => (if_congr mem_subtype.symm rfl rfl).trans (hx ⟨B, hB⟩)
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
