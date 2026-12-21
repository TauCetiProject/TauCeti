/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Johnson
public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
public import Mathlib.Data.Finset.Slice
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint lemmas for the uniqueness case of Erdős–Ko–Rado

Auxiliary lemmas for `TauCeti.eq_star_of_intersecting`: the cases `k = 0` and `k = 1`,
the binomial identities behind equality in Hoffman's ratio bound, the bridge between
Kneser vertices and the Johnson scheme, the extraction of point weights from the first
layer `U_1` of the Johnson filtration, and the classification of a two-valued point
representation. The spectral input (the smallest Kneser eigenvalue) and the main theorem
live in `TauCeti.Combinatorics.AssociationScheme.ErdosKoRado`.
-/

public section

open Finset Matrix

namespace TauCeti

/-! ### Base cases -/

theorem eq_star_of_intersecting_zero {n : ℕ}
    {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting)
    (hk : (𝒜 : Set (Finset (Fin n))).Sized 0)
    (hcard : #𝒜 = (n - 1).choose (0 - 1)) :
    ∃ a : Fin n, 𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = 0 ∧ a ∈ A := by
  have hempty : 𝒜 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro A hA
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (hk hA)
    subst hA0
    exact h𝒜 (by simpa using hA) (by simpa using hA) (by simp)
  have hzero : #𝒜 = 0 := by rw [hempty, Finset.card_empty]
  simp only [Nat.zero_sub, Nat.choose_zero_right] at hcard
  omega

/-- Uniqueness in the `k = 1` case: the family is a single singleton, hence a star. -/
theorem eq_star_of_intersecting_one {n : ℕ}
    {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting)
    (hk : (𝒜 : Set (Finset (Fin n))).Sized 1)
    (hcard : #𝒜 = (n - 1).choose (1 - 1)) :
    ∃ a : Fin n, 𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = 1 ∧ a ∈ A := by
  have hcard1 : #𝒜 = 1 := by simpa using hcard
  obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hA1 : A.card = 1 := hk (by simp)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
  refine ⟨a, ?_⟩
  ext B
  simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hB
    subst hB
    simp
  · rintro ⟨hBcard, haB⟩
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hBcard
    simpa [eq_comm] using haB

/-! ### Binomial identities -/

private theorem choose_pred_mul_eq_choose_mul {n k : ℕ} (hk : 1 ≤ k) :
    (n - 1).choose (k - 1) * n = n.choose k * k := by
  have h := Nat.choose_mul (n := n) (k := k) (s := 1) hk
  simpa [Nat.choose_one_right, mul_comm, mul_left_comm, mul_assoc] using h.symm

private theorem choose_sub_add_choose_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - k) :
    k * ((n - k).choose k + (n - k - 1).choose (k - 1)) =
      n * (n - k - 1).choose (k - 1) := by
  have h := Nat.choose_mul (n := n - k) (k := k) (s := 1) hk
  simp only [Nat.choose_one_right] at h
  have h' : k * (n - k).choose k = (n - k) * (n - k - 1).choose (k - 1) := by
    rw [mul_comm k, h]
  have hn : n - k + k = n := Nat.sub_add_cancel (by omega)
  calc
    k * ((n - k).choose k + (n - k - 1).choose (k - 1))
        = k * (n - k).choose k + k * (n - k - 1).choose (k - 1) := Nat.mul_add _ _ _
    _ = (n - k) * (n - k - 1).choose (k - 1) + k * (n - k - 1).choose (k - 1) := by
      rw [h']
    _ = ((n - k) + k) * (n - k - 1).choose (k - 1) := by rw [Nat.add_mul]
    _ = n * (n - k - 1).choose (k - 1) := by rw [hn]

/-- Equality in Hoffman's ratio bound for the Kneser graph of `k`-subsets of `Fin n`. -/
theorem hoffman_eq_real {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - k) :
    ((n - 1).choose (k - 1) : ℝ) *
      (((n - k).choose k : ℝ) + ((n - k - 1).choose (k - 1) : ℝ)) =
    (n.choose k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) := by
  have h1 := choose_pred_mul_eq_choose_mul (n := n) (k := k) hk
  have h2 := choose_sub_add_choose_sub (n := n) (k := k) hk hkn
  have hnpos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h1r : ((n - 1).choose (k - 1) : ℝ) * n = (n.choose k : ℝ) * k := by
    exact_mod_cast h1
  have h2r : (k : ℝ) *
      (((n - k).choose k : ℝ) + ((n - k - 1).choose (k - 1) : ℝ)) =
      (n : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast h2
  apply mul_right_cancel₀ (mul_ne_zero hn0 hk0)
  calc
    (((n - 1).choose (k - 1) : ℝ) *
        (((n - k).choose k : ℝ) + ((n - k - 1).choose (k - 1) : ℝ))) * (n * k)
        = (((n - 1).choose (k - 1) : ℝ) * n) *
            (k * (((n - k).choose k : ℝ) + ((n - k - 1).choose (k - 1) : ℝ))) := by ring
    _ = ((n.choose k : ℝ) * k) * (n * ((n - k - 1).choose (k - 1) : ℝ)) := by rw [h1r, h2r]
    _ = ((n.choose k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ)) * (n * k) := by ring

/-! ### Bridge between Kneser vertices, families of `k`-sets, and `U_1` -/

section KneserBridge

variable {n k : ℕ}

/-- The Kneser-vertex family associated with a family `𝒜` of `k`-subsets. -/
def kneserFamily (𝒜 : Finset (Finset (Fin n)))
    (_hk : (𝒜 : Set (Finset (Fin n))).Sized k) :
    Finset {s : Finset (Fin n) | s.card = k} :=
  Finset.univ.filter fun s => (s : Finset (Fin n)) ∈ 𝒜

/-- Membership in the Kneser-vertex family is membership of the underlying set in `𝒜`. -/
@[simp]
theorem mem_kneserFamily {𝒜 : Finset (Finset (Fin n))}
    {hk : (𝒜 : Set (Finset (Fin n))).Sized k}
    {s : {s : Finset (Fin n) | s.card = k}} :
    s ∈ kneserFamily 𝒜 hk ↔ (s : Finset (Fin n)) ∈ 𝒜 := by
  simp [kneserFamily]

/-- The Kneser-vertex family has the same cardinality as `𝒜`. -/
theorem card_kneserFamily {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k) :
    #(kneserFamily 𝒜 hk) = #𝒜 := by
  classical
  refine Finset.card_nbij
    (fun s : {s : Finset (Fin n) | s.card = k} => (s : Finset (Fin n))) ?_ ?_ ?_
  · intro s hs
    simpa using (mem_kneserFamily.mp hs)
  · intro s _ t _ h
    exact Subtype.ext h
  · intro A hA
    refine ⟨⟨A, hk hA⟩, ?_, rfl⟩
    simpa using hA

/-- An intersecting family of `k`-subsets is independent in the Kneser graph. -/
theorem isIndepSet_kneserFamily {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting)
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k) (hkpos : 0 < k) :
    (kneserGraph (Fin n) k).IsIndepSet
      (kneserFamily 𝒜 hk : Set {s : Finset (Fin n) | s.card = k}) := by
  intro s hs t ht _hne hadj
  have hsA : (s : Finset (Fin n)) ∈ 𝒜 := by simpa using hs
  have htA : (t : Finset (Fin n)) ∈ 𝒜 := by simpa using ht
  have hdisj : Disjoint (s : Finset (Fin n)) (t : Finset (Fin n)) :=
    (kneserGraph_adj_iff_disjoint (α := Fin n) (k := k) hkpos (A := s) (B := t)).mp hadj
  exact h𝒜 hsA htA hdisj

/-- If the Kneser-vertex family is a Kneser star, then `𝒜` is the filtered star family. -/
theorem eq_filter_of_kneserFamily_eq_kneserStar {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k) {a : Fin n}
    (h : kneserFamily 𝒜 hk = kneserStar (α := Fin n) k a) :
    𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = k ∧ a ∈ A := by
  ext A
  by_cases hAk : A.card = k
  · have hiff := (Finset.ext_iff.mp h) (⟨A, hAk⟩ : {s : Finset (Fin n) | s.card = k})
    simpa [hAk] using hiff
  · have hnot : A ∉ 𝒜 := fun hA => hAk (hk hA)
    simp [hAk, hnot]

/-- The canonical equivalence between Mathlib's `Set.powersetCard` and the Kneser vertex type. -/
@[expose]
def powersetCardEquiv (n k : ℕ) :
    ↑(Set.powersetCard (Fin n) k) ≃ {s : Finset (Fin n) | s.card = k} where
  toFun A := ⟨A.val, Set.powersetCard.card_eq A⟩
  invFun s := Set.powersetCard.ofCard s.property
  left_inv A := by cases A; rfl
  right_inv s := by cases s; rfl

/-- The underlying set of `powersetCardEquiv n k A` is `A`. -/
@[simp]
theorem val_powersetCardEquiv (A : ↑(Set.powersetCard (Fin n) k)) :
    ((powersetCardEquiv n k A : {s : Finset (Fin n) | s.card = k}) : Finset (Fin n)) =
      (A : Finset (Fin n)) := rfl

/-- The underlying set of the inverse equivalence applied to `B` is `B`. -/
@[simp]
theorem val_powersetCardEquiv_symm (B : {s : Finset (Fin n) | s.card = k}) :
    (((powersetCardEquiv n k).symm B : ↑(Set.powersetCard (Fin n) k)) : Finset (Fin n)) =
      (B : Finset (Fin n)) := by
  rw [← val_powersetCardEquiv ((powersetCardEquiv n k).symm B), Equiv.apply_symm_apply]

private theorem kneserGraph_adj_powersetCardEquiv (hk : 0 < k)
    (A B : ↑(Set.powersetCard (Fin n) k)) :
    (kneserGraph (Fin n) k).Adj (powersetCardEquiv n k A) (powersetCardEquiv n k B) ↔
      TauCeti.johnsonRel (α := Fin n) (k := k) A B = ⟨k, Nat.lt_succ_self k⟩ := by
  rw [TauCeti.kneserGraph_adj_iff_disjoint (α := Fin n) (k := k) hk,
    TauCeti.johnsonRel_eq_iff_card_inter]
  simp [powersetCardEquiv, Finset.disjoint_iff_inter_eq_empty, Finset.card_eq_zero]

/-- Entrywise comparison of the Kneser adjacency matrix and the Johnson class-`k` matrix
under the canonical equivalence of their index types. -/
theorem adjMatrix_kneserGraph_powersetCardEquiv_apply (hk : 0 < k)
    (A B : ↑(Set.powersetCard (Fin n) k)) :
    (kneserGraph (Fin n) k).adjMatrix ℝ (powersetCardEquiv n k A) (powersetCardEquiv n k B) =
      TauCeti.adjMat (TauCeti.johnsonRel (α := Fin n) (k := k)) ⟨k, Nat.lt_succ_self k⟩ A B := by
  rw [SimpleGraph.adjMatrix_apply, TauCeti.adjMat_apply]
  by_cases h : TauCeti.johnsonRel (α := Fin n) (k := k) A B = ⟨k, Nat.lt_succ_self k⟩
  · simp only [h, (kneserGraph_adj_powersetCardEquiv (n := n) (k := k) hk A B).mpr h,
      ↓reduceIte]
  · have h2 : ¬ (kneserGraph (Fin n) k).Adj (powersetCardEquiv n k A)
        (powersetCardEquiv n k B) := fun h2 =>
      h ((kneserGraph_adj_powersetCardEquiv (n := n) (k := k) hk A B).mp h2)
    simp only [h, h2, ↓reduceIte]

end KneserBridge

section PointWeights

variable {α : Type*} [DecidableEq α]

/-- A vector in the span of the singleton contain-vectors is a weighted sum of point
indicators. -/
private theorem exists_weights_of_mem_span_singleton_containsVec {k : ℕ}
    {v : ↑(Set.powersetCard α k) → ℝ}
    (hv : v ∈ Submodule.span ℝ
      (Set.range fun p : α => ({p} : Finset α).containsVec k)) :
    ∃ x : α → ℝ, ∀ B : ↑(Set.powersetCard α k), v B = ∑ p ∈ (B : Finset α), x p := by
  classical
  refine Submodule.span_induction
    (p := fun w _ => ∃ x : α → ℝ, ∀ B : ↑(Set.powersetCard α k), w B = ∑ p ∈ (B : Finset α), x p)
    ?_ ?_ ?_ ?_ hv
  · rintro u ⟨p, rfl⟩
    refine ⟨fun q => if q = p then 1 else 0, fun B => ?_⟩
    simp [Finset.containsVec_apply, Finset.sum_ite_eq']
  · exact ⟨0, fun B => by simp⟩
  · rintro u w _ _ ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, fun B => ?_⟩
    simp only [Pi.add_apply, hx B, hy B, Finset.sum_add_distrib]
  · rintro a u _ ⟨x, hx⟩
    refine ⟨a • x, fun B => ?_⟩
    simp only [Pi.smul_apply, hx B, smul_eq_mul, Finset.mul_sum]

private theorem span_range_containsVec_one_eq (k : ℕ) :
    Submodule.span ℝ
        (Set.range fun T : ↑(Set.powersetCard α 1) => T.val.containsVec k) =
      Submodule.span ℝ (Set.range fun p : α => ({p} : Finset α).containsVec k) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (Set.powersetCard.card_eq T)
    have hp' : (T : Finset α) = {p} := hp
    change (T : Finset α).containsVec k ∈ _
    rw [hp']
    exact Submodule.subset_span ⟨p, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨⟨{p}, by simp⟩, rfl⟩

/-- A vector in the first layer `U_1` of the Johnson filtration is a weighted sum of point
indicators. -/
theorem exists_weights_of_mem_span_containsVec_one {k : ℕ}
    {v : ↑(Set.powersetCard α k) → ℝ}
    (hv : v ∈ Submodule.span ℝ
      (Set.range fun T : ↑(Set.powersetCard α 1) => T.val.containsVec k)) :
    ∃ x : α → ℝ, ∀ B : ↑(Set.powersetCard α k), v B = ∑ p ∈ (B : Finset α), x p := by
  rw [span_range_containsVec_one_eq] at hv
  exact exists_weights_of_mem_span_singleton_containsVec hv

end PointWeights

section Indicator

/-- A `0/1` indicator on an independent set whose outside vertices all have the same number
of neighbours in the set satisfies `A χ = c (1 - χ)`. -/
theorem mulVec_adjMatrix_indicator_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (c : ℝ)
    (houtside : ∀ v, v ∉ S → (#(G.neighborFinset v ∩ S) : ℝ) = c)
    (hinside : ∀ v, v ∈ S → (#(G.neighborFinset v ∩ S) : ℝ) = 0) :
    ∀ v, (G.adjMatrix ℝ *ᵥ (fun w => if w ∈ S then (1 : ℝ) else 0)) v =
      c * (1 - (if v ∈ S then (1 : ℝ) else 0)) := by
  classical
  intro v
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ w : V, (G.adjMatrix ℝ v w) * (if w ∈ S then (1 : ℝ) else 0)) =
      (#(G.neighborFinset v ∩ S) : ℝ) := by
    have hterm : ∀ w : V, (G.adjMatrix ℝ v w) * (if w ∈ S then (1 : ℝ) else 0) =
        if G.Adj v w ∧ w ∈ S then (1 : ℝ) else 0 := by
      intro w
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp_all
    simp only [hterm]
    have hset : (Finset.univ.filter fun w : V => G.Adj v w ∧ w ∈ S) =
        G.neighborFinset v ∩ S := by
      ext w
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rw [← hset]
    simp
  rw [hsum]
  by_cases hv : v ∈ S
  · simp [hv, hinside v hv]
  · simp [hv, houtside v hv]

/-- If `A χ = c (1 - χ)` and `A 1 = d 1`, then `χ - c/(c+d) · 1` is a `(-c)`-eigenvector. -/
theorem mulVec_sub_smul_one_eigen_of_indicator {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (χ : V → ℝ) (c d : ℝ) (hcd : c + d ≠ 0)
    (hχ : A *ᵥ χ = c • (1 - χ))
    (h1 : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ)) :
    A *ᵥ (χ - (c / (c + d)) • (1 : V → ℝ)) =
      (-c) • (χ - (c / (c + d)) • (1 : V → ℝ)) := by
  rw [Matrix.mulVec_sub, hχ, Matrix.mulVec_smul, h1]
  ext v
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Pi.sub_apply]
  field_simp [hcd]
  ring

end Indicator


/-! ### Classification from a two-valued point representation -/

section Classification

variable {n k : ℕ}

private theorem choose_self_ne_choose_pred {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    n.choose k ≠ (n - 1).choose (k - 1) := by
  have hkn : k ≤ n := by omega
  have hcpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  intro h
  have h1 := choose_pred_mul_eq_choose_mul (n := n) (k := k) hk
  rw [h] at h1
  have h2 : (n - 1).choose (k - 1) * n = (n - 1).choose (k - 1) * k := by
    simpa [mul_comm] using h1
  have hnk : n = k := Nat.mul_left_cancel hcpos h2
  omega

private theorem not_forall_card_k_mem_of_hcard {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hcard : #𝒜 = (n - 1).choose (k - 1))
    (hk1 : 1 ≤ k) (hn : 2 * k < n) :
    ¬ ∀ B : Finset (Fin n), B.card = k → B ∈ 𝒜 := by
  intro hall
  have heq : 𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = k := by
    ext A
    constructor
    · intro hA
      simp [hk hA]
    · intro hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact hall A hA
  have hc : #𝒜 = n.choose k := by
    rw [heq]
    simp
  exact choose_self_ne_choose_pred (n := n) (k := k) hk1 hn (hc.symm.trans hcard)

private theorem choose_pred_lt_choose_self {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    (n - 1).choose (k - 1) < (n - 1).choose k := by
  have hcpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hkpos : 0 < k := by omega
  have hlt : k < n - k := by omega
  have hEq : (n - 1).choose k * k = (n - 1).choose (k - 1) * (n - k) := by
    have h := Nat.choose_succ_right_eq (n - 1) (k - 1)
    simpa [show k - 1 + 1 = k by omega, show n - 1 - (k - 1) = n - k by omega] using h
  have h1 : (n - 1).choose (k - 1) * k < (n - 1).choose (k - 1) * (n - k) :=
    (Nat.mul_lt_mul_left hcpos).mpr hlt
  have h2 : (n - 1).choose (k - 1) * k < (n - 1).choose k * k := by
    rwa [hEq]
  exact (Nat.mul_lt_mul_right hkpos).mp h2

private theorem exists_card_eq_avoiding {a : Fin n} (hk : k ≤ n - 1) :
    ∃ B : Finset (Fin n), #B = k ∧ a ∉ B := by
  classical
  have hcard : #((Finset.univ : Finset (Fin n)).erase a) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp [Fintype.card_fin]
  obtain ⟨B, hBsub, hBcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)).erase a)
      (n := k) (by omega)
  refine ⟨B, hBcard, fun haB => ?_⟩
  have := hBsub haB
  simp at this

private theorem exists_card_eq_containing {a : Fin n} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ B : Finset (Fin n), #B = k ∧ a ∈ B := by
  classical
  have hcard : #((Finset.univ : Finset (Fin n)).erase a) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp [Fintype.card_fin]
  obtain ⟨S, hSsub, hScard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)).erase a)
      (n := k - 1) (by omega)
  have haS : a ∉ S := fun h => by
    have := hSsub h
    simp at this
  refine ⟨insert a S, ?_, Finset.mem_insert_self a S⟩
  rw [Finset.card_insert_of_notMem haS, hScard]
  omega

private theorem card_inter_singleton_eq (A : Finset (Fin n)) (a : Fin n) :
    #(A ∩ {a}) = if a ∈ A then 1 else 0 := by
  by_cases h : a ∈ A <;> simp [h]

private theorem point_repr_diff_values (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    {x : Fin n → ℝ}
    (hx : ∀ B : Finset (Fin n), B.card = k →
      (∑ p ∈ B, x p) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    {p q : Fin n} (hpq : p ≠ q) :
    x p - x q = -1 ∨ x p - x q = 0 ∨ x p - x q = 1 := by
  classical
  let U : Finset (Fin n) := (Finset.univ.erase p).erase q
  have hqU : q ∈ (Finset.univ.erase p : Finset (Fin n)) := by
    simp [Ne.symm hpq]
  have hUcard : #U = n - 2 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem hqU, Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp [Fintype.card_fin]
    omega
  obtain ⟨S, hSU, hScard⟩ :=
    Finset.exists_subset_card_eq (s := U) (n := k - 1) (by omega)
  have hpS : p ∉ S := by
    intro h
    have := hSU h
    simp [U] at this
  have hqS : q ∉ S := by
    intro h
    have := hSU h
    simp [U] at this
  have hBp : (insert p S).card = k := by
    rw [Finset.card_insert_of_notMem hpS, hScard]
    omega
  have hBq : (insert q S).card = k := by
    rw [Finset.card_insert_of_notMem hqS, hScard]
    omega
  have hp_eq := hx (insert p S) hBp
  have hq_eq := hx (insert q S) hBq
  rw [Finset.sum_insert hpS] at hp_eq
  rw [Finset.sum_insert hqS] at hq_eq
  have hA : (if insert p S ∈ 𝒜 then (1 : ℝ) else 0) = 0 ∨
      (if insert p S ∈ 𝒜 then (1 : ℝ) else 0) = 1 := by
    split_ifs <;> simp
  have hB : (if insert q S ∈ 𝒜 then (1 : ℝ) else 0) = 0 ∨
      (if insert q S ∈ 𝒜 then (1 : ℝ) else 0) = 1 := by
    split_ifs <;> simp
  have hdiff : x p - x q = (if insert p S ∈ 𝒜 then (1 : ℝ) else 0) -
      (if insert q S ∈ 𝒜 then (1 : ℝ) else 0) := by linarith
  rw [hdiff]
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB] <;> norm_num

private theorem point_val_eq_min_add_indicator (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))} {x : Fin n → ℝ}
    (hx : ∀ B : Finset (Fin n), B.card = k →
      (∑ p ∈ B, x p) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    {p0 : Fin n} (hp0 : ∀ p, x p0 ≤ x p) (p : Fin n) :
    x p = x p0 +
      (if p ∈ (Finset.univ.filter fun q => x q = x p0 + 1) then (1 : ℝ) else 0) := by
  by_cases hpp0 : p = p0
  · subst p
    simp
  · have hdiff := point_repr_diff_values hn hk2 hx hpp0 (p := p) (q := p0)
    have hmin : x p0 ≤ x p := hp0 p
    have hdiff0 : x p - x p0 = 0 ∨ x p - x p0 = 1 := by
      rcases hdiff with h | h | h
      · exfalso; linarith
      · left; linarith
      · right; linarith
    by_cases hpT : x p = x p0 + 1
    · have hmem : p ∈ Finset.univ.filter fun q => x q = x p0 + 1 := by simp [hpT]
      simp [hmem, hpT]
    · have hnotmem : p ∉ Finset.univ.filter fun q => x q = x p0 + 1 := by simp [hpT]
      have hxm : x p = x p0 := by
        rcases hdiff0 with h0 | h1
        · linarith
        · exfalso; exact hpT (by linarith)
      simp [hnotmem, hxm]

private theorem exists_two_valued_repr (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (_hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    {x : Fin n → ℝ}
    (hx : ∀ B : Finset (Fin n), B.card = k →
      (∑ p ∈ B, x p) = if B ∈ 𝒜 then (1 : ℝ) else 0) :
    ∃ (m : ℝ) (T : Finset (Fin n)),
      (∀ p, x p = m + (if p ∈ T then 1 else 0)) ∧
      (∀ B : Finset (Fin n), B.card = k →
        (∑ p ∈ B, x p) = k * m + (#(B ∩ T) : ℝ)) := by
  classical
  have hnpos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  obtain ⟨p0, -, hp0⟩ :=
    (Finset.univ : Finset (Fin n)).exists_min_image x Finset.univ_nonempty
  let m : ℝ := x p0
  let T : Finset (Fin n) := Finset.univ.filter fun p => x p = m + 1
  have hval : ∀ p, x p = m + (if p ∈ T then (1 : ℝ) else 0) := fun p =>
    point_val_eq_min_add_indicator hn hk2 hx (p0 := p0)
      (fun q => hp0 q (Finset.mem_univ q)) p
  refine ⟨m, T, hval, ?_⟩
  intro B hBk
  calc
    ∑ p ∈ B, x p = ∑ p ∈ B, (m + if p ∈ T then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p _ => hval p
    _ = ∑ _ ∈ B, m + ∑ p ∈ B, (if p ∈ T then (1 : ℝ) else 0) :=
      Finset.sum_add_distrib
    _ = k * m + (#(B ∩ T) : ℝ) := by
      have hsum : (∑ p ∈ B, if p ∈ T then (1 : ℝ) else 0) = #(B ∩ T) := by
        rw [Finset.sum_boole (R := ℝ)]
        congr 1
      rw [Finset.sum_const, hBk, hsum, nsmul_eq_mul]

private theorem exists_card_inter_eq (T : Finset (Fin n)) {k r : ℕ}
    (hrk : r ≤ k) (hrT : r ≤ #T)
    (hkr : k - r ≤ #((Finset.univ : Finset (Fin n)) \ T)) :
    ∃ B : Finset (Fin n), #B = k ∧ #(B ∩ T) = r := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ T
  obtain ⟨A, hAT, hAcard⟩ := Finset.exists_subset_card_eq (s := T) (n := r) hrT
  obtain ⟨C, hCU, hCcard⟩ := Finset.exists_subset_card_eq (s := U) (n := k - r) hkr
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    exact (Finset.mem_sdiff.mp (hCU hxC)).2 (hAT hxA)
  refine ⟨A ∪ C, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hAcard, hCcard]
    omega
  · have hCT : C ∩ T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxC, hxT⟩ := Finset.mem_inter.mp hx
      exact (Finset.mem_sdiff.mp (hCU hxC)).2 hxT
    rw [Finset.union_inter_distrib_right, hCT, Finset.union_empty,
      Finset.inter_eq_left.mpr hAT, hAcard]

private theorem exists_three_card_inter_values (T : Finset (Fin n)) (hk2 : 2 ≤ k) (hn : 2 * k < n)
    (hT2 : 2 ≤ #T) (hTc2 : 2 ≤ #((Finset.univ : Finset (Fin n)) \ T)) :
    ∃ B1 B2 B3 : Finset (Fin n), B1.card = k ∧ B2.card = k ∧ B3.card = k ∧
      #(B1 ∩ T) ≠ #(B2 ∩ T) ∧ #(B1 ∩ T) ≠ #(B3 ∩ T) ∧ #(B2 ∩ T) ≠ #(B3 ∩ T) := by
  classical
  let c : ℕ := #((Finset.univ : Finset (Fin n)) \ T)
  have hc_eq : c = n - #T := by
    dsimp [c]
    rw [Finset.card_sdiff]
    simp [Fintype.card_fin]
  have htle : #T ≤ n := by
    simpa using Finset.card_le_univ T
  have htc : #T + c = n := by omega
  have _hc2 : 2 ≤ c := by simpa [c] using hTc2
  let L : ℕ := k - c
  have hLk : L + 2 ≤ k := by dsimp [L]; omega
  have hLt : L + 2 ≤ #T := by dsimp [L]; omega
  have hLc0 : k - L ≤ c := by dsimp [L]; omega
  have hLc1 : k - (L + 1) ≤ c := by dsimp [L]; omega
  have hLc2 : k - (L + 2) ≤ c := by dsimp [L]; omega
  obtain ⟨B1, hB1, hi1⟩ := exists_card_inter_eq (n := n) T (k := k) (r := L)
    (by omega) (by omega) (by simpa [c] using hLc0)
  obtain ⟨B2, hB2, hi2⟩ := exists_card_inter_eq (n := n) T (k := k) (r := L + 1)
    (by omega) (by omega) (by simpa [c] using hLc1)
  obtain ⟨B3, hB3, hi3⟩ := exists_card_inter_eq (n := n) T (k := k) (r := L + 2)
    (by omega) (by omega) (by simpa [c] using hLc2)
  refine ⟨B1, B2, B3, hB1, hB2, hB3, ?_, ?_, ?_⟩
  · rw [hi1, hi2]; omega
  · rw [hi1, hi3]; omega
  · rw [hi2, hi3]; omega

private theorem not_three_distinct_in_zero_one {a b c : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> simp_all

private theorem point_repr_contra_of_const_inter (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hcard : #𝒜 = (n - 1).choose (k - 1))
    {m : ℝ} {T : Finset (Fin n)}
    (hval : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    {r : ℝ} (hinter : ∀ B : Finset (Fin n), B.card = k → (#(B ∩ T) : ℝ) = r) : False := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  obtain ⟨B0, -, hB0⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := k) (by simpa using hkn)
  have hconst : ∀ B : Finset (Fin n), B.card = k →
      (if B ∈ 𝒜 then (1 : ℝ) else 0) = k * m + r := by
    intro B hB
    rw [← hval B hB, hinter B hB]
  have hc : k * m + r = 0 ∨ k * m + r = 1 := by
    have := hconst B0 hB0
    split_ifs at this <;> simp_all
  rcases hc with hc | hc
  · have hempty : 𝒜 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hBmem
      have := hconst B (hk hBmem)
      simp [hBmem, hc] at this
    have hzero : #𝒜 = 0 := by rw [hempty]; simp
    have hpos : 0 < #𝒜 := by
      rw [hcard]
      exact Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    omega
  · refine not_forall_card_k_mem_of_hcard hk hcard hk1 hn ?_
    intro B hB
    by_contra hBnot
    have := hconst B hB
    simp [hBnot, hc] at this

private theorem card_filter_card_eq_and_notMem (b : Fin n) :
    #(Finset.univ.filter fun A : Finset (Fin n) => A.card = k ∧ b ∉ A) = (n - 1).choose k := by
  classical
  have h1 : #(Finset.univ.filter fun A : Finset (Fin n) => A.card = k ∧ b ∉ A) =
      #((Finset.univ.erase b : Finset (Fin n)).powersetCard k) := by
    refine Finset.card_bij (fun A _ => A) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, hA.1⟩
      exact Finset.mem_erase.mpr ⟨fun hxb => hA.2 (hxb ▸ hx), Finset.mem_univ x⟩
    · intro A _ B _ h
      exact h
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      refine ⟨B, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hB.2, fun hbB => ?_⟩
      have := hB.1 hbB
      simp at this
  rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ b)]
  simp [Fintype.card_fin]

private theorem card_eq_pred_data (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (_hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    {m : ℝ} {T : Finset (Fin n)}
    (hval : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    (hT : #T = n - 1) :
    ∃ b : Fin n, T = Finset.univ.erase b ∧
      k * m + ((k - 1 : ℕ) : ℝ) = 0 ∧ k * m + (k : ℝ) = 1 := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hcompcard : #((Finset.univ : Finset (Fin n)) \ T) = n - #T := by
    rw [Finset.card_sdiff]
    simp [Fintype.card_fin]
  have hcomp1 : #((Finset.univ : Finset (Fin n)) \ T) = 1 := by omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcomp1
  have hTeq : T = Finset.univ.erase b := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hx := Finset.ext_iff.mp hb x
    simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    tauto
  obtain ⟨B0, hB0card, hbB0⟩ := exists_card_eq_avoiding (n := n) (k := k) (a := b) (by omega)
  obtain ⟨B1, hB1card, hbB1⟩ := exists_card_eq_containing (n := n) (k := k) (a := b) hk1 hkn
  have hB0T : B0 ⊆ T := by
    rw [hTeq]
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxb => hbB0 (hxb ▸ hx), Finset.mem_univ x⟩
  have hint0 : #(B0 ∩ T) = k := by
    rw [Finset.inter_eq_left.mpr hB0T, hB0card]
  have hB1eq : B1 ∩ T = B1.erase b := by
    rw [hTeq]
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hx1, hxb⟩; exact ⟨hxb, hx1⟩
    · rintro ⟨hxb, hx1⟩; exact ⟨hx1, hxb⟩
  have hint1 : #(B1 ∩ T) = k - 1 := by
    rw [hB1eq, Finset.card_erase_of_mem hbB1, hB1card]
  have hv0 := hval B0 hB0card
  rw [hint0] at hv0
  have hup : k * m + (k : ℝ) = 0 ∨ k * m + (k : ℝ) = 1 := by
    split_ifs at hv0 <;> simp_all
  have hv1 := hval B1 hB1card
  rw [hint1] at hv1
  have hlow : k * m + ((k - 1 : ℕ) : ℝ) = 0 ∨
      k * m + ((k - 1 : ℕ) : ℝ) = 1 := by
    split_ifs at hv1 <;> simp_all
  have hkcast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hk1).symm
  have hkm : k * m + ((k - 1 : ℕ) : ℝ) = 0 ∧ k * m + (k : ℝ) = 1 := by
    rcases hlow with hl | hl <;> rcases hup with hu | hu
    · exfalso; nlinarith [hkcast, hl, hu]
    · exact ⟨hl, hu⟩
    · exfalso; nlinarith [hkcast, hl, hu]
    · exfalso; nlinarith [hkcast, hl, hu]
  exact ⟨b, hTeq, hkm⟩

private theorem eq_filter_not_mem_of_card_eq_pred
    {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    {m : ℝ} {T : Finset (Fin n)}
    (hval : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    {b : Fin n} (hTeq : T = Finset.univ.erase b)
    (hkm : k * m + ((k - 1 : ℕ) : ℝ) = 0 ∧ k * m + (k : ℝ) = 1) :
    𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = k ∧ b ∉ A := by
  ext A
  by_cases hAk : A.card = k
  · have hv := hval A hAk
    have hAinter : #(A ∩ T) = if b ∈ A then k - 1 else k := by
      by_cases hbA : b ∈ A
      · have hEqA : A ∩ T = A.erase b := by
          rw [hTeq]
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hx1, hxb⟩; exact ⟨hxb, hx1⟩
          · rintro ⟨hxb, hx1⟩; exact ⟨hx1, hxb⟩
        rw [hEqA, Finset.card_erase_of_mem hbA, hAk]
        simp [hbA]
      · have hAT : A ⊆ T := by
          rw [hTeq]
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxb => hbA (hxb ▸ hx), Finset.mem_univ x⟩
        rw [Finset.inter_eq_left.mpr hAT, hAk]
        simp [hbA]
    have hχ : (if A ∈ 𝒜 then (1 : ℝ) else 0) = if b ∈ A then 0 else 1 := by
      rw [← hv, hAinter]
      by_cases hbA : b ∈ A
      · simp [hbA, hkm.1]
      · simp [hbA, hkm.2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hAk]
    by_cases hbA : b ∈ A
    · have hnot : A ∉ 𝒜 := by
        by_contra hmem
        have := hχ
        simp [hmem, hbA] at this
      simp [hbA, hnot]
    · have hmem : A ∈ 𝒜 := by
        by_contra hnot
        have := hχ
        simp [hnot, hbA] at this
      simp [hbA, hmem]
  · have hnot : A ∉ 𝒜 := fun h => hAk (hk h)
    simp [hAk, hnot]

private theorem point_repr_contra_of_card_eq_pred (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hcard : #𝒜 = (n - 1).choose (k - 1))
    {m : ℝ} {T : Finset (Fin n)}
    (hval : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    (hT : #T = n - 1) : False := by
  obtain ⟨b, hTeq, hkm⟩ := card_eq_pred_data hn hk2 hk hval hT
  have heq := eq_filter_not_mem_of_card_eq_pred hk hval hTeq hkm
  have hcount : #𝒜 = (n - 1).choose k := by
    rw [heq]
    exact card_filter_card_eq_and_notMem (n := n) (k := k) b
  have hEq : (n - 1).choose k = (n - 1).choose (k - 1) := hcount.symm.trans hcard
  have hk1 : 1 ≤ k := by omega
  exact (Nat.ne_of_lt (choose_pred_lt_choose_self (n := n) (k := k) hk1 hn)) hEq.symm

private theorem eq_star_of_point_repr_of_card_eq_one (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    (_hcard : #𝒜 = (n - 1).choose (k - 1))
    {m : ℝ} {T : Finset (Fin n)}
    (hval : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    (hT : #T = 1) :
    ∃ a : Fin n, 𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = k ∧ a ∈ A := by
  classical
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hT
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  obtain ⟨B0, hB0card, haB0⟩ := exists_card_eq_avoiding (n := n) (k := k) (a := a) (by omega)
  obtain ⟨B1, hB1card, haB1⟩ := exists_card_eq_containing (n := n) (k := k) (a := a) hk1 hkn
  have hint0 : #(B0 ∩ {a}) = 0 := by simp [haB0]
  have hint1 : #(B1 ∩ {a}) = 1 := by
    rw [card_inter_singleton_eq B1 a]
    simp [haB1]
  have hv0 := hval B0 hB0card
  rw [hint0] at hv0
  have h0 : k * m = 0 ∨ k * m = 1 := by
    split_ifs at hv0 <;> simp_all
  have hv1 := hval B1 hB1card
  rw [hint1] at hv1
  have h1 : k * m + 1 = 0 ∨ k * m + 1 = 1 := by
    split_ifs at hv1 <;> simp_all
  have hkm0 : k * m = 0 := by
    rcases h0 with h | h <;> rcases h1 with h' | h' <;> linarith
  refine ⟨a, ?_⟩
  ext A
  by_cases hAk : A.card = k
  · have hv := hval A hAk
    have hAint : (#(A ∩ {a}) : ℝ) = if a ∈ A then (1 : ℝ) else 0 := by
      rw [card_inter_singleton_eq A a]
      split_ifs <;> simp
    have hχ : (if A ∈ 𝒜 then (1 : ℝ) else 0) = if a ∈ A then (1 : ℝ) else 0 := by
      rw [← hv, hkm0, zero_add, hAint]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hAk]
    by_cases haA : a ∈ A
    · have hmem : A ∈ 𝒜 := by
        by_contra hnot
        have := hχ
        simp [hnot, haA] at this
      simp [haA, hmem]
    · have hnot : A ∉ 𝒜 := by
        by_contra hmem
        have := hχ
        simp [hmem, haA] at this
      simp [haA, hnot]
  · have hnot : A ∉ 𝒜 := fun h => hAk (hk h)
    simp [hAk, hnot]

private theorem point_repr_contra_of_middle (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    {m : ℝ} {T : Finset (Fin n)}
    (hval : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = if B ∈ 𝒜 then (1 : ℝ) else 0)
    (hT2 : 2 ≤ #T)
    (hU2 : 2 ≤ #((Finset.univ : Finset (Fin n)) \ T)) : False := by
  obtain ⟨B1, B2, B3, hB1, hB2, hB3, h12, h13, h23⟩ :=
    exists_three_card_inter_values (n := n) (k := k) T hk2 hn hT2 hU2
  have hzo : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = 0 ∨ k * m + (#(B ∩ T) : ℝ) = 1 := by
    intro B hB
    have := hval B hB
    split_ifs at this <;> simp_all
  have ha12 : k * m + (#(B1 ∩ T) : ℝ) ≠ k * m + (#(B2 ∩ T) : ℝ) := by
    intro h
    have h' : (#(B1 ∩ T) : ℝ) = (#(B2 ∩ T) : ℝ) := add_left_cancel h
    exact h12 (by exact_mod_cast h')
  have ha13 : k * m + (#(B1 ∩ T) : ℝ) ≠ k * m + (#(B3 ∩ T) : ℝ) := by
    intro h
    have h' : (#(B1 ∩ T) : ℝ) = (#(B3 ∩ T) : ℝ) := add_left_cancel h
    exact h13 (by exact_mod_cast h')
  have ha23 : k * m + (#(B2 ∩ T) : ℝ) ≠ k * m + (#(B3 ∩ T) : ℝ) := by
    intro h
    have h' : (#(B2 ∩ T) : ℝ) = (#(B3 ∩ T) : ℝ) := add_left_cancel h
    exact h23 (by exact_mod_cast h')
  exact not_three_distinct_in_zero_one (hzo B1 hB1) (hzo B2 hB2) (hzo B3 hB3)
    ha12 ha13 ha23

/-- A two-valued point representation of a maximum intersecting family identifies it as a star. -/
theorem eq_star_of_point_repr (hn : 2 * k < n) (hk2 : 2 ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hcard : #𝒜 = (n - 1).choose (k - 1))
    {x : Fin n → ℝ}
    (hx : ∀ B : Finset (Fin n), B.card = k →
      (∑ p ∈ B, x p) = if B ∈ 𝒜 then (1 : ℝ) else 0) :
    ∃ a : Fin n, 𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = k ∧ a ∈ A := by
  obtain ⟨m, T, _hxval, hsum⟩ := exists_two_valued_repr hn hk2 hk hx
  have hval : ∀ B : Finset (Fin n), B.card = k →
      k * m + (#(B ∩ T) : ℝ) = if B ∈ 𝒜 then (1 : ℝ) else 0 := by
    intro B hB
    rw [← hsum B hB]
    exact hx B hB
  have htle : #T ≤ n := by simpa using Finset.card_le_univ T
  by_cases h0 : #T = 0
  · refine False.elim (point_repr_contra_of_const_inter hn hk2 hk hcard hval (r := 0) ?_)
    intro B _
    have hTempty : T = ∅ := Finset.card_eq_zero.mp h0
    simp [hTempty]
  by_cases hnT : #T = n
  · refine False.elim (point_repr_contra_of_const_inter hn hk2 hk hcard hval (r := (k : ℝ)) ?_)
    intro B hB
    have hTuniv : T = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (by simp [hnT, Fintype.card_fin])
    rw [hTuniv, Finset.inter_univ, hB]
  by_cases h1 : #T = 1
  · exact eq_star_of_point_repr_of_card_eq_one hn hk2 hk hcard hval h1
  by_cases hnm1 : #T = n - 1
  · exact False.elim (point_repr_contra_of_card_eq_pred hn hk2 hk hcard hval hnm1)
  · have hT2 : 2 ≤ #T := by omega
    have hU2 : 2 ≤ #((Finset.univ : Finset (Fin n)) \ T) := by
      have hUcard : #((Finset.univ : Finset (Fin n)) \ T) = n - #T := by
        rw [Finset.card_sdiff]
        simp [Fintype.card_fin]
      omega
    exact False.elim (point_repr_contra_of_middle hn hk2 hval hT2 hU2)

end Classification

end TauCeti
