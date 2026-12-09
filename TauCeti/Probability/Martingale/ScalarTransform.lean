/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.MeasurableSpace.Atom

/-!
# Scalar martingale transforms and one-split refinements

For scalar multipliers `v` and a process `f` indexed by `ℕ`, the scalar transform is

`scalarTransform v f n = v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`

(`TauCeti.scalarTransform`). When `v` is predictable this is the martingale transform of `f` by
`v`, the basic object of the Burkholder theory of martingale transforms.

A sequence of finite partitions is *one-split* (`TauCeti.OneSplitPartitions`) when each refines
the previous one and has exactly one more part, so that each step splits a single part into two.
The main result, `MeasureTheory.Martingale.exists_oneSplitPartitions_scalarTransform`, refines a
martingale with respect to a filtration by finite σ-algebras into a martingale along a one-split
sequence of partitions. The original martingale and its scalar transform by a predictable
multiplier are recovered exactly, almost everywhere, at an increasing sequence of selected times.
The new multiplier is constant on the whole space at every time after the initial one, and each
of its values is a value of the original multiplier. If the initial multiplier is constant, the
refinement starts from the trivial partition.

Testing an inequality for martingale transforms therefore reduces to martingales in which a
single atom splits at each step and the multipliers are constant scalars.

## Implementation notes

The atoms of each level of the filtration are split into the atoms of the next level one at a
time. The refined martingale is the average of the terminal value over the part containing a
point. The predictable multiplier is constant on each atom being split, so its value there is the
constant multiplier of that step.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Section 3.6, pp. 256–259.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {Ω E 𝕜 : Type*}

section ScalarTransform

variable [AddCommGroup E] [SMul 𝕜 E]

/-- The scalar transform of a process `f` by multipliers `v` at time `n`:
`v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`. For a predictable `v` this is the martingale
transform of `f` by `v`. -/
def scalarTransform (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω)

theorem scalarTransform_apply (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f n ω =
      v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω) :=
  (rfl)

@[simp]
theorem scalarTransform_zero (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (ω : Ω) :
    scalarTransform v f 0 ω = v 0 ω • f 0 ω := by
  simp [scalarTransform_apply]

theorem scalarTransform_succ (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f (n + 1) ω =
      scalarTransform v f n ω + v (n + 1) ω • (f (n + 1) ω - f n ω) := by
  simp only [scalarTransform_apply, Finset.sum_range_succ, add_assoc]

/-- The scalar transform at a later time adds the transformed increments in between. -/
theorem scalarTransform_eq_add_sum_Ico (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) {a b : ℕ} (hab : a ≤ b)
    (ω : Ω) :
    scalarTransform v f b ω =
      scalarTransform v f a ω + ∑ j ∈ Finset.Ico a b, v (j + 1) ω • (f (j + 1) ω - f j ω) := by
  simp only [scalarTransform_apply, add_assoc, Finset.sum_range_add_sum_Ico _ hab]

end ScalarTransform

section OneSplit

variable [MeasurableSpace Ω]

/-- `P 0, …, P N` are finite partitions of `s` into nonempty measurable sets, each refining the
previous one and having exactly one more part. Thus each step splits one part into two and keeps
the others. The values `P j` for `j > N` are not constrained. -/
structure OneSplitPartitions (s : Set Ω) (N : ℕ) (P : ℕ → Finset (Set Ω)) : Prop where
  measurableSet_of_mem : ∀ j ≤ N, ∀ A ∈ P j, MeasurableSet A
  nonempty_of_mem : ∀ j ≤ N, ∀ A ∈ P j, A.Nonempty
  subset_of_mem : ∀ j ≤ N, ∀ A ∈ P j, A ⊆ s
  existsUnique_mem : ∀ j ≤ N, ∀ ω ∈ s, ∃! A, A ∈ P j ∧ ω ∈ A
  card_succ : ∀ j < N, (P (j + 1)).card = (P j).card + 1
  exists_superset_of_mem : ∀ j < N, ∀ A ∈ P (j + 1), ∃ B ∈ P j, A ⊆ B

/-! ### Chains of splits between two finite partitions -/

/-- `P` is a finite partition of the whole space into nonempty measurable sets. -/
private def IsPartition (P : Finset (Set Ω)) : Prop :=
  (∀ A ∈ P, MeasurableSet A ∧ A.Nonempty) ∧ ∀ ω, ∃! A, A ∈ P ∧ ω ∈ A

private theorem IsPartition.eq_of_mem {P : Finset (Set Ω)} (hP : IsPartition P)
    {A B : Set Ω} {ω : Ω} (hA : A ∈ P) (hB : B ∈ P) (hωA : ω ∈ A) (hωB : ω ∈ B) : A = B :=
  (hP.2 ω).unique ⟨hA, hωA⟩ ⟨hB, hωB⟩

/-- A partition contained in another partition equals it. -/
private theorem IsPartition.eq_of_subset {P Q : Finset (Set Ω)} (hP : IsPartition P)
    (hQ : IsPartition Q) (h : Q ⊆ P) : P = Q := by
  refine Finset.Subset.antisymm (fun A hA => ?_) h
  obtain ⟨ω, hω⟩ := (hP.1 A hA).2
  obtain ⟨B, ⟨hB, hωB⟩, -⟩ := hQ.2 ω
  rwa [hP.eq_of_mem hA (h hB) hω hωB]

/-- `P'` arises from `P` by splitting its part `S` into two parts and keeping the others. -/
private def IsSplit (P P' : Finset (Set Ω)) (S : Set Ω) : Prop :=
  P'.card = P.card + 1 ∧ (∀ A ∈ P', ∃ B ∈ P, A ⊆ B) ∧ S ∈ P ∧ ∀ A ∈ P, A ≠ S → A ∈ P'

/-- Splitting a part `S` of a partition into a nonempty measurable `B ⊆ S` and a nonempty
`S \ B` gives a partition with one more part. -/
private theorem IsPartition.split {P : Finset (Set Ω)} (hP : IsPartition P) {S B : Set Ω}
    (hSP : S ∈ P) (hBm : MeasurableSet B) (hBS : B ⊆ S) (hB : B.Nonempty)
    (hSB : (S \ B).Nonempty) :
    IsPartition (insert B (insert (S \ B) (P.erase S))) ∧
      (insert B (insert (S \ B) (P.erase S))).card = P.card + 1 := by
  classical
  obtain ⟨ω, hωB⟩ := hB
  obtain ⟨x, hxS, hxB⟩ := hSB
  have hmem {A : Set Ω} : A ∈ insert B (insert (S \ B) (P.erase S)) ↔
      A = B ∨ A = S \ B ∨ (A ≠ S ∧ A ∈ P) := by
    simp only [Finset.mem_insert, Finset.mem_erase]
  -- a point of a part of `P` other than `S` is not in `S`
  have hout {A : Set Ω} {y : Ω} (hA : A ∈ P) (hAS : A ≠ S) (hyA : y ∈ A) : y ∉ S :=
    fun hyS => hAS (hP.eq_of_mem hA hSP hyA hyS)
  refine ⟨⟨fun A hA => ?_, fun y => ?_⟩, ?_⟩
  · rcases hmem.1 hA with rfl | rfl | ⟨-, hA⟩
    · exact ⟨hBm, ω, hωB⟩
    · exact ⟨(hP.1 S hSP).1.diff hBm, x, hxS, hxB⟩
    · exact hP.1 A hA
  · obtain ⟨T, ⟨hTP, hyT⟩, -⟩ := hP.2 y
    by_cases hyS : y ∈ S
    · by_cases hyB : y ∈ B
      · refine ⟨B, ⟨hmem.2 (Or.inl rfl), hyB⟩, fun A ⟨hA, hyA⟩ => ?_⟩
        rcases hmem.1 hA with rfl | rfl | ⟨hAS, hA⟩
        · rfl
        · exact absurd hyB hyA.2
        · exact absurd hyS (hout hA hAS hyA)
      · refine ⟨S \ B, ⟨hmem.2 (Or.inr (Or.inl rfl)), hyS, hyB⟩, fun A ⟨hA, hyA⟩ => ?_⟩
        rcases hmem.1 hA with rfl | rfl | ⟨hAS, hA⟩
        · exact absurd hyA hyB
        · rfl
        · exact absurd hyS (hout hA hAS hyA)
    · have hTS : T ≠ S := fun h => hyS (h ▸ hyT)
      refine ⟨T, ⟨hmem.2 (Or.inr (Or.inr ⟨hTS, hTP⟩)), hyT⟩, fun A ⟨hA, hyA⟩ => ?_⟩
      rcases hmem.1 hA with rfl | rfl | ⟨-, hA⟩
      · exact absurd (hBS hyA) hyS
      · exact absurd hyA.1 hyS
      · exact hP.eq_of_mem hA hTP hyA hyT
  · -- neither piece is a part of `P` other than `S`, and the two pieces differ
    have hSB : S \ B ∉ P.erase S := fun h =>
      (Finset.mem_erase.1 h).1 (hP.eq_of_mem (Finset.mem_erase.1 h).2 hSP ⟨hxS, hxB⟩ hxS)
    have hB : B ∉ insert (S \ B) (P.erase S) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun h => (h ▸ hωB).2 hωB, fun ⟨hne, hBP⟩ => hout hBP hne hωB (hBS hωB)⟩
    rw [Finset.card_insert_of_notMem hB, Finset.card_insert_of_notMem hSB,
      Finset.card_erase_add_one hSP]

/-- If a partition `Q` refines a different partition `P`, splitting one part of `P` along a part
of `Q` gives a partition between the two that has more parts in common with `Q`. -/
private theorem exists_split {P Q : Finset (Set Ω)} (hP : IsPartition P) (hQ : IsPartition Q)
    (hQP : ∀ A ∈ Q, ∃ B ∈ P, A ⊆ B) (hne : ¬Q ⊆ P) :
    ∃ P' S, IsPartition P' ∧ IsSplit P P' S ∧ (∀ A ∈ Q, ∃ B ∈ P', A ⊆ B) ∧
      (Q \ P').card < (Q \ P).card := by
  classical
  obtain ⟨B, hBQ, hBP⟩ := Finset.not_subset.1 hne
  obtain ⟨hBm, ω, hωB⟩ := hQ.1 B hBQ
  obtain ⟨S, hSP, hBS⟩ := hQP B hBQ
  have hBS' : B ≠ S := fun h => hBP (h ▸ hSP)
  -- `B` is a proper subset of the part `S`, so `S \ B` is a nonempty second piece
  have hSB : (S \ B).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty, Ne, Set.sdiff_eq_empty]
    exact fun hSB => hBS' (hBS.antisymm hSB)
  have hmem {A : Set Ω} : A ∈ insert B (insert (S \ B) (P.erase S)) ↔
      A = B ∨ A = S \ B ∨ (A ≠ S ∧ A ∈ P) := by
    simp only [Finset.mem_insert, Finset.mem_erase]
  obtain ⟨hP', hcard⟩ := hP.split hSP hBm hBS ⟨ω, hωB⟩ hSB
  refine ⟨_, S, hP', ⟨hcard, fun A hA => ?_, hSP,
    fun A hA hAS => hmem.2 (Or.inr (Or.inr ⟨hAS, hA⟩))⟩, fun A hA => ?_, Finset.card_lt_card ?_⟩
  · rcases hmem.1 hA with rfl | rfl | ⟨-, hA⟩
    · exact ⟨S, hSP, hBS⟩
    · exact ⟨S, hSP, Set.sdiff_subset⟩
    · exact ⟨A, hA, subset_rfl⟩
  · obtain ⟨T, hTP, hAT⟩ := hQP A hA
    by_cases hTS : T = S
    · subst hTS
      by_cases hAB : A = B
      · exact ⟨B, hmem.2 (Or.inl rfl), hAB.le⟩
      · refine ⟨T \ B, hmem.2 (Or.inr (Or.inl rfl)), fun z hz => ⟨hAT hz, fun hzB => hAB ?_⟩⟩
        exact hQ.eq_of_mem hA hBQ hz hzB
    · exact ⟨T, hmem.2 (Or.inr (Or.inr ⟨hTS, hTP⟩)), hAT⟩
  · -- `B` lies in `Q \ P` but not in `Q \ P'`, and a part of `Q` outside `P'` is outside `P`
    refine (Finset.ssubset_iff_of_subset fun A hA => ?_).2
      ⟨B, Finset.mem_sdiff.2 ⟨hBQ, hBP⟩, fun h => (Finset.mem_sdiff.1 h).2 (hmem.2 (Or.inl rfl))⟩
    obtain ⟨hAQ, hAP'⟩ := Finset.mem_sdiff.1 hA
    refine Finset.mem_sdiff.2 ⟨hAQ, fun hAP => hAP' (hmem.2 (Or.inr (Or.inr ⟨fun hAS => ?_, hAP⟩)))⟩
    exact hBS' (hQ.eq_of_mem hBQ (hAS ▸ hAQ) hωB (hBS hωB))

/-- A partition `P` is joined to any partition `Q` refining it by a chain of single splits. If
`u` is constant on the parts of `P`, it is constant on each set being split, with value `a i` at
step `i`. -/
private theorem exists_split_chain [Zero 𝕜] {P Q : Finset (Set Ω)} (hP : IsPartition P)
    (hQ : IsPartition Q) (hQP : ∀ A ∈ Q, ∃ B ∈ P, A ⊆ B) {u : Ω → 𝕜}
    (hu : ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, u x = u y) :
    ∃ (L : ℕ) (R : ℕ → Finset (Set Ω)) (S : ℕ → Set Ω) (a : ℕ → 𝕜), R 0 = P ∧ R L = Q ∧
      (∀ i ≤ L, IsPartition (R i)) ∧ (∀ i < L, IsSplit (R i) (R (i + 1)) (S i)) ∧
      ∀ i < L, a i ∈ range u ∧ ∀ x ∈ S i, u x = a i := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (Q \ P).card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing P with
  | _ d ih =>
  by_cases hsub : Q ⊆ P
  · exact ⟨0, fun _ => P, fun _ => ∅, fun _ => 0, rfl, hP.eq_of_subset hQ hsub, fun _ _ => hP,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨P', S₀, hP', hsplit, hQP', hlt⟩ := exists_split hP hQ hQP hsub
  -- `u` is still constant on the parts of the finer partition `P'`
  have hu' : ∀ A ∈ P', ∀ x ∈ A, ∀ y ∈ A, u x = u y := fun A hA x hx y hy => by
    obtain ⟨B, hB, hAB⟩ := hsplit.2.1 A hA
    exact hu B hB x (hAB hx) y (hAB hy)
  obtain ⟨L, R, S, a, hR0, hRL, hRpart, hRstep, ha⟩ := ih _ (hd ▸ hlt) hP' hQP' hu' rfl
  obtain ⟨y, hy⟩ := (hP.1 S₀ hsplit.2.2.1).2
  refine ⟨L + 1, fun i => if i = 0 then P else R (i - 1),
    fun i => if i = 0 then S₀ else S (i - 1), fun i => if i = 0 then u y else a (i - 1),
    by simp, by simpa using hRL, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases i with _ | i
    · simpa using hP
    · simpa using hRpart i (by omega)
  · rcases i with _ | i
    · simpa [hR0] using hsplit
    · simpa using hRstep i (by omega)
  · rcases i with _ | i
    · exact ⟨⟨y, rfl⟩, fun x hx => hu S₀ hsplit.2.2.1 x hx y hy⟩
    · simpa using ha i (by omega)

/-- Appending a chain of single splits `R'` to a chain `R` that ends where `R'` starts. -/
private theorem split_chain_append {N L : ℕ} {R R' R'' : ℕ → Finset (Set Ω)}
    {S S' S'' : ℕ → Set Ω} (hR : ∀ i ≤ N, IsPartition (R i))
    (hRs : ∀ i < N, IsSplit (R i) (R (i + 1)) (S i)) (hR' : ∀ i ≤ L, IsPartition (R' i))
    (hR's : ∀ i < L, IsSplit (R' i) (R' (i + 1)) (S' i)) (hlow : ∀ i ≤ N, R'' i = R i)
    (hhigh : ∀ j, R'' (N + j) = R' j) (hSlow : ∀ i < N, S'' i = S i)
    (hShigh : ∀ j, S'' (N + j) = S' j) :
    (∀ i ≤ N + L, IsPartition (R'' i)) ∧ ∀ i < N + L, IsSplit (R'' i) (R'' (i + 1)) (S'' i) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hiN : i ≤ N
    · exact hlow i hiN ▸ hR i hiN
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hiN)
      exact hhigh j ▸ hR' j (by omega)
  · by_cases hiN : i < N
    · rw [hlow i hiN.le, hlow (i + 1) hiN, hSlow i hiN]
      exact hRs i hiN
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hiN)
      rw [hhigh j, add_assoc, hhigh (j + 1), hShigh j]
      exact hR's j (by omega)

/-- Chains of single splits through a sequence of refining partitions `Q 0, …, Q K`, reached at
the times `t 0, …, t K`. The steps between `t k` and `t (k + 1)` split sets on which `u k` is
constant, with value `c i` at step `i`. -/
private theorem exists_split_chain_stages [Zero 𝕜] (Q : ℕ → Finset (Set Ω)) (u : ℕ → Ω → 𝕜)
    (K : ℕ) (hQ : ∀ k ≤ K, IsPartition (Q k))
    (hQQ : ∀ k < K, ∀ A ∈ Q (k + 1), ∃ B ∈ Q k, A ⊆ B)
    (hu : ∀ k < K, ∀ A ∈ Q k, ∀ x ∈ A, ∀ y ∈ A, u k x = u k y) :
    ∃ (N : ℕ) (R : ℕ → Finset (Set Ω)) (S : ℕ → Set Ω) (c : ℕ → 𝕜) (t : ℕ → ℕ),
      Monotone t ∧ t 0 = 0 ∧ t K = N ∧ (∀ k ≤ K, R (t k) = Q k) ∧
      (∀ i ≤ N, IsPartition (R i)) ∧ (∀ i < N, IsSplit (R i) (R (i + 1)) (S i)) ∧
      (∀ k < K, ∀ i, t k ≤ i → i < t (k + 1) → ∀ x ∈ S i, u k x = c i) ∧
      ∀ i < N, ∃ k < K, c i ∈ range (u k) := by
  induction K with
  | zero =>
    exact ⟨0, fun _ => Q 0, fun _ => ∅, fun _ => 0, fun _ => 0, monotone_const, rfl, rfl,
      fun k hk => by rw [Nat.le_zero.1 hk], fun _ _ => hQ 0 le_rfl, by simp, by simp, by simp⟩
  | succ K ih =>
    obtain ⟨N, R, S, c, t, ht, ht0, htK, hRt, hRpart, hRstep, hstage, hrange⟩ :=
      ih (fun k hk => hQ k (by omega)) (fun k hk => hQQ k (by omega))
        (fun k hk => hu k (by omega))
    -- append a chain from `Q K` to `Q (K + 1)`, starting at time `N`
    obtain ⟨L, R', S', a, hR'0, hR'L, hR'part, hR'step, ha⟩ :=
      exists_split_chain (hQ K (by omega)) (hQ (K + 1) le_rfl) (hQQ K (by omega))
        (hu K (by omega))
    have hRN : R N = R' 0 := by rw [hR'0, ← htK, hRt K le_rfl]
    have htN {k : ℕ} (hk : k ≤ K) : t k ≤ N := htK ▸ ht hk
    have hlow (i : ℕ) (hi : i ≤ N) : (if i < N then R i else R' (i - N)) = R i := by
      rcases hi.lt_or_eq with hi | rfl
      · simp [hi]
      · simp [hRN]
    obtain ⟨hpart, hsplit⟩ := split_chain_append hRpart hRstep hR'part hR'step hlow
      (fun j => by simp) (S'' := fun i => if i < N then S i else S' (i - N))
      (fun i hi => by simp [hi]) (fun j => by simp)
    refine ⟨N + L, _, _, fun i => if i < N then c i else a (i - N),
      fun k => if k ≤ K then t k else N + L, fun k k' hkk' => ?_, by simp [ht0], by simp,
      fun k hk => ?_, hpart, hsplit, fun k hk i hki hik x hx => ?_, fun i hi => ?_⟩
    · dsimp only
      split_ifs with h h'
      exacts [ht hkk', (htN h).trans (Nat.le_add_right N L), by omega, le_rfl]
    · by_cases hkK : k ≤ K
      · simp only [hkK, ↓reduceIte]
        rw [hlow _ (htN hkK), hRt k hkK]
      · obtain rfl : k = K + 1 := by omega
        simp [hR'L]
    · simp only [show k ≤ K by omega, ↓reduceIte] at hki
      by_cases hkK : k < K
      · simp only [show k + 1 ≤ K by omega, ↓reduceIte] at hik
        have hiN : i < N := hik.trans_le (htN (by omega))
        simp only [hiN, ↓reduceIte] at hx ⊢
        exact hstage k hkK i hki hik x hx
      · have hk : k = K := by omega
        subst hk
        simp only [show ¬k + 1 ≤ k by omega, ↓reduceIte] at hik
        have hiN : ¬i < N := by omega
        simp only [hiN, ↓reduceIte] at hx ⊢
        exact (ha (i - N) (by omega)).2 x hx
    · by_cases hiN : i < N
      · obtain ⟨k, hk, hck⟩ := hrange i hiN
        exact ⟨k, by omega, by simpa [hiN] using hck⟩
      · exact ⟨K, by omega, by simpa [hiN] using (ha (i - N) (by omega)).1⟩

omit [MeasurableSpace Ω] in
/-- The measurable atoms of a finite sub-σ-algebra form a finite measurable partition. -/
private theorem isPartition_atoms {m G : MeasurableSpace Ω} (hG : G ≤ m)
    (h : {s : Set Ω | MeasurableSet[G] s}.Finite) :
    @IsPartition Ω m (finite_range_measurableAtom h).toFinset := by
  refine ⟨fun A hA => ?_, fun ω => ⟨@measurableAtom Ω G ω, ⟨?_, mem_measurableAtom_self ω⟩, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    exact ⟨hG _ (measurableSet_measurableAtom_of_finite h x), x, mem_measurableAtom_self x⟩
  · exact (Set.Finite.mem_toFinset _).2 ⟨ω, rfl⟩
  · rintro A ⟨hA, hωA⟩
    obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    exact (measurableAtom_eq_of_mem hωA).symm

/-- The trivial partition of a nonempty space. -/
private theorem isPartition_singleton_univ [Nonempty Ω] : IsPartition ({univ} : Finset (Set Ω)) :=
  ⟨fun _ hA => Finset.mem_singleton.1 hA ▸ ⟨MeasurableSet.univ, univ_nonempty⟩,
    fun ω => ⟨univ, ⟨Finset.mem_singleton_self _, mem_univ ω⟩,
      fun _ hA => Finset.mem_singleton.1 hA.1⟩⟩

omit [MeasurableSpace Ω] in
/-- The atoms of the levels `F 0, …, F n` of a filtration by finite σ-algebras, extended by the
atoms of `F n` after time `n`. They form finite measurable partitions refining each other, and
each part is a measurable atom of its level. -/
private theorem exists_atom_partitions {m : MeasurableSpace Ω} {F : Filtration ℕ m} {n : ℕ}
    (hfin : ∀ j ≤ n, {A : Set Ω | MeasurableSet[F j] A}.Finite) :
    ∃ At : ℕ → Finset (Set Ω), (∀ k, IsPartition (At k)) ∧
      (∀ k, ∀ A ∈ At (k + 1), ∃ B ∈ At k, A ⊆ B) ∧
      ∀ k ≤ n, ∀ A ∈ At k, MeasurableSet[F k] A ∧ ∃ z, A = @measurableAtom Ω (F k) z := by
  have hfin' (k : ℕ) : {s : Set Ω | MeasurableSet[F (min k n)] s}.Finite :=
    hfin _ (min_le_right k n)
  refine ⟨fun k => (finite_range_measurableAtom (hfin' k)).toFinset,
    fun k => isPartition_atoms (F.le _) (hfin' k), fun k A hA => ?_, fun k hk A hA => ?_⟩
  · obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    exact ⟨_, (Set.Finite.mem_toFinset _).2 ⟨z, rfl⟩,
      measurableAtom_subset_of_le (F.mono (min_le_min_right n k.le_succ)) z⟩
  · obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    rw [min_eq_left hk]
    exact ⟨measurableSet_measurableAtom_of_finite (hfin k hk) z, z, rfl⟩

end OneSplit

/-! ### Averages over the parts of a partition -/

section Refinement

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- The function equal on each part `A ∈ P` to the average of `h` over `A`. -/
private def partAverage (μ : Measure Ω) (P : Finset (Set Ω)) (h : Ω → E) (ω : Ω) : E :=
  ∑ A ∈ P, A.indicator (fun _ => ⨍ x in A, h x ∂μ) ω

private theorem partAverage_eq_of_mem {P : Finset (Set Ω)} (hP : IsPartition P) {A : Set Ω}
    (hA : A ∈ P) {ω : Ω} (hω : ω ∈ A) (h : Ω → E) :
    partAverage μ P h ω = ⨍ x in A, h x ∂μ := by
  rw [partAverage, Finset.sum_eq_single A
    (fun B hB hBA => indicator_of_notMem (fun hωB => hBA (hP.eq_of_mem hB hA hωB hω)) _)
    (fun hA' => absurd hA hA'), indicator_of_mem hω]

private theorem setIntegral_partAverage [IsFiniteMeasure μ] [CompleteSpace E]
    {P : Finset (Set Ω)} (hP : IsPartition P) {A : Set Ω} (hA : A ∈ P) (h : Ω → E) :
    ∫ x in A, partAverage μ P h x ∂μ = ∫ x in A, h x ∂μ := by
  rw [setIntegral_congr_fun (hP.1 A hA).1 (fun x hx => partAverage_eq_of_mem hP hA hx h),
    setIntegral_const, measure_smul_setAverage _ (measure_ne_top μ A)]

/-- If `g` is constant on every part of `P` and has the same integral as `h` over each part, then
the part averages of `h` agree with `g` outside the null parts. -/
private theorem partAverage_ae_eq [IsFiniteMeasure μ] [CompleteSpace E] {P : Finset (Set Ω)}
    (hP : IsPartition P) {h g : Ω → E} (hg : ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, g x = g y)
    (hint : ∀ A ∈ P, ∫ x in A, h x ∂μ = ∫ x in A, g x ∂μ) : partAverage μ P h =ᵐ[μ] g := by
  classical
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_)
    ((measure_biUnion_null_iff (P.filter fun A => μ A = 0).countable_toSet).2
      fun A hA => (Finset.mem_filter.1 hA).2))
  obtain ⟨A, ⟨hA, hωA⟩, -⟩ := hP.2 ω
  refine mem_iUnion₂.2 ⟨A, Finset.mem_filter.2 ⟨hA, by_contra fun hμA => hω ?_⟩, hωA⟩
  have hμA' : μ.real A ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff]
  rw [partAverage_eq_of_mem hP hA hωA, setAverage_eq, hint A hA,
    setIntegral_congr_fun (hP.1 A hA).1 (fun x hx => hg A hA x hx ω hωA), setIntegral_const,
    smul_smul, inv_mul_cancel₀ hμA', one_smul]

variable [NormedField 𝕜] [Module 𝕜 E]

omit [NormedSpace ℝ E] in
/-- If across each stage `[t k, t (k + 1))` of a refinement the new multipliers act on the
increments of `g` as `v k` does, and `g` recovers `f` at the end of each stage, then the scalar
transforms agree at the ends of the stages. -/
private theorem scalarTransform_ae_eq_of_stages {v w : ℕ → Ω → 𝕜} {f g : ℕ → Ω → E}
    {t : ℕ → ℕ} {n : ℕ} (ht : Monotone t) (ht0 : t 0 = 0) (hw0 : w 0 = v 0)
    (hstep : ∀ k ≤ n, ∀ i, t k ≤ i → i < t (k + 1) → ∀ ω,
      w (i + 1) ω • (g (i + 1) ω - g i ω) = v k ω • (g (i + 1) ω - g i ω))
    (hfg : ∀ k ≤ n, f k =ᵐ[μ] g (t (k + 1))) :
    ∀ k ≤ n, scalarTransform v f k =ᵐ[μ] scalarTransform w g (t (k + 1)) := by
  -- across stage `k` the transform of `g` increases by `v k` times the increment of `g`
  have hadd (k : ℕ) (hk : k ≤ n) (ω : Ω) : scalarTransform w g (t (k + 1)) ω =
      scalarTransform w g (t k) ω + v k ω • (g (t (k + 1)) ω - g (t k) ω) := by
    rw [scalarTransform_eq_add_sum_Ico w g (ht k.le_succ) ω, Finset.sum_congr rfl
      fun i hi => hstep k hk i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2 ω,
      ← Finset.smul_sum, Finset.sum_Ico_sub (fun i => g i ω) (ht k.le_succ)]
  intro k hk
  induction k with
  | zero =>
    filter_upwards [hfg 0 hk] with ω hω
    rw [hadd 0 hk ω, ht0, scalarTransform_zero, scalarTransform_zero, hw0, ← smul_add,
      add_sub_cancel, hω]
  | succ k ih =>
    filter_upwards [ih (by omega), hfg k (by omega), hfg (k + 1) hk] with ω h₁ h₂ h₃
    rw [scalarTransform_succ, hadd (k + 1) hk ω, h₁, h₂, h₃]

/-- The refinement theorem for a martingale `f`, given the partitions `Q 0, …, Q (n + 1)` that it
passes through: `Q (k + 1)` consists of sets of the `k`-th level on which `f k` is constant, and
`v k` is constant on the parts of `Q k`. -/
private theorem exists_oneSplitPartitions_of_stages [IsFiniteMeasure μ] [CompleteSpace E]
    {F : Filtration ℕ m} {f : ℕ → Ω → E} (hf : Martingale f F μ) {n : ℕ} {v : ℕ → Ω → 𝕜}
    (Q : ℕ → Finset (Set Ω)) (hQ : ∀ k ≤ n + 1, IsPartition (Q k))
    (hQQ : ∀ k ≤ n, ∀ A ∈ Q (k + 1), ∃ B ∈ Q k, A ⊆ B)
    (hvQ : ∀ k ≤ n, ∀ A ∈ Q k, ∀ x ∈ A, ∀ y ∈ A, v k x = v k y)
    (hQ0 : ∀ A ∈ Q 0, MeasurableSet[F 0] A)
    (hfQ : ∀ k ≤ n, ∀ A ∈ Q (k + 1), MeasurableSet[F k] A ∧ ∀ x ∈ A, ∀ y ∈ A, f k x = f k y) :
    ∃ (N : ℕ) (P : ℕ → Finset (Set Ω)) (g : ℕ → Ω → E) (w : ℕ → Ω → 𝕜)
      (t : Fin (n + 1) → ℕ), P 0 = Q 0 ∧ OneSplitPartitions univ N P ∧ Monotone t ∧
      t (Fin.last n) = N ∧
      (∀ j ≤ N, ∀ A ∈ P j, (∃ x, ∀ ω ∈ A, g j ω = x) ∧
        ∫ ω in A, g j ω ∂μ = ∫ ω in A, g N ω ∂μ) ∧
      (∀ A ∈ P 0, ∃ c : 𝕜, (∃ k ≤ n, c ∈ range (v k)) ∧ ∀ ω ∈ A, w 0 ω = c) ∧
      (∀ j < N, ∃ c : 𝕜, (∃ k ≤ n, c ∈ range (v k)) ∧ w (j + 1) = fun _ => c) ∧
      (∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j) ∧
        scalarTransform v f j =ᵐ[μ] scalarTransform w g (t j)) ∧
      (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) := by
  obtain ⟨N, R, S, c, t, ht, ht0, htK, hRt, hRpart, hRstep, hstage, hrange⟩ :=
    exists_split_chain_stages Q v (n + 1) hQ (fun k hk => hQQ k (by omega))
      (fun k hk => hvQ k (by omega))
  have hR0 : R 0 = Q 0 := by simpa [ht0] using hRt 0 (by omega)
  -- the refined process averages the terminal value over the part containing a point
  set g : ℕ → Ω → E := fun i => partAverage μ (R i) (f n) with hg
  set w : ℕ → Ω → 𝕜 := fun i ω => if i = 0 then v 0 ω else c (i - 1) with hw
  have hfg (k : ℕ) (hk : k ≤ n) : f k =ᵐ[μ] g (t (k + 1)) := by
    simp only [hg, hRt (k + 1) (by omega)]
    exact (partAverage_ae_eq (hQ (k + 1) (by omega)) (fun A hA => (hfQ k hk A hA).2)
      fun A hA => (hf.setIntegral_eq hk (hfQ k hk A hA).1).symm).symm
  have hfN : f n =ᵐ[μ] g N := htK ▸ hfg n le_rfl
  -- outside the set split at step `i`, the refined process does not change
  have hoff (i : ℕ) (hi : i < N) (ω : Ω) (hω : ω ∉ S i) : g (i + 1) ω = g i ω := by
    obtain ⟨A, ⟨hA, hωA⟩, -⟩ := (hRpart i hi.le).2 ω
    have hAS : A ≠ S i := fun h => hω (h ▸ hωA)
    simp only [hg]
    rw [partAverage_eq_of_mem (hRpart (i + 1) hi) ((hRstep i hi).2.2.2 A hA hAS) hωA,
      partAverage_eq_of_mem (hRpart i hi.le) hA hωA]
  have hstep (k : ℕ) (hk : k ≤ n) (i : ℕ) (hki : t k ≤ i) (hik : i < t (k + 1)) (ω : Ω) :
      w (i + 1) ω • (g (i + 1) ω - g i ω) = v k ω • (g (i + 1) ω - g i ω) := by
    have hiN : i < N := hik.trans_le (htK ▸ ht (by omega))
    by_cases hω : ω ∈ S i
    · simp only [hw, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hstage k (by omega) i hki hik ω hω]
    · rw [hoff i hiN ω hω, sub_self, smul_zero, smul_zero]
  have htransform := scalarTransform_ae_eq_of_stages ht ht0 (by simp [hw]) hstep hfg
  refine ⟨N, R, g, w, fun j => t (j + 1), hR0, ⟨fun j hj A hA => ((hRpart j hj).1 A hA).1,
    fun j hj A hA => ((hRpart j hj).1 A hA).2, fun _ _ _ _ => subset_univ _,
    fun j hj ω _ => (hRpart j hj).2 ω, fun j hj => (hRstep j hj).1,
    fun j hj => (hRstep j hj).2.1⟩, fun a b hab => ht (Nat.succ_le_succ (Fin.le_def.1 hab)),
    by simp [htK], fun j hj A hA => ⟨⟨_, fun ω hω => partAverage_eq_of_mem (hRpart j hj) hA hω _⟩,
      (setIntegral_partAverage (hRpart j hj) hA _).trans
        (setIntegral_congr_ae ((hRpart j hj).1 A hA).1 (hfN.mono fun ω hω _ => hω))⟩,
    fun A hA => ?_, fun j hj => ?_, fun j => ⟨hfg j j.is_le, htransform j j.is_le⟩,
    fun hf0 => ?_⟩
  · rw [hR0] at hA
    obtain ⟨y, hy⟩ := ((hQ 0 (by omega)).1 A hA).2
    exact ⟨v 0 y, ⟨0, Nat.zero_le n, y, rfl⟩, fun ω hω => by
      simpa [hw] using hvQ 0 (Nat.zero_le n) A hA ω hω y hy⟩
  · obtain ⟨k, hk, hck⟩ := hrange j hj
    exact ⟨c j, ⟨k, by omega, hck⟩, by funext ω; simp [hw]⟩
  · simp only [hg, hR0]
    refine partAverage_ae_eq (hQ 0 (by omega)) (fun _ _ _ _ _ _ => rfl) fun A hA => ?_
    rw [← hf.setIntegral_eq (Nat.zero_le n) (hQ0 A hA)]
    exact setIntegral_congr_ae ((hQ 0 (by omega)).1 A hA).1 (hf0.mono fun ω hω _ => hω)

omit [NormedSpace ℝ E] [Module 𝕜 E] in
/-- The partitions passed through by the refinement: the trivial partition if the initial
multiplier is constant and the atoms of the initial level otherwise, followed by the atoms of the
levels up to `n`. -/
private theorem exists_stage_partitions [Nonempty Ω] {F : Filtration ℕ m} {f : ℕ → Ω → E}
    (hf : StronglyAdapted F f) {n : ℕ} (hfin : ∀ j ≤ n, {A : Set Ω | MeasurableSet[F j] A}.Finite)
    {v : ℕ → Ω → 𝕜} (hv0 : StronglyMeasurable[F 0] (v 0))
    (hv : ∀ j < n, StronglyMeasurable[F j] (v (j + 1))) :
    ∃ Q : ℕ → Finset (Set Ω), ((∃ c : 𝕜, v 0 = fun _ => c) → Q 0 = {univ}) ∧
      (∀ k ≤ n + 1, IsPartition (Q k)) ∧ (∀ k ≤ n, ∀ A ∈ Q (k + 1), ∃ B ∈ Q k, A ⊆ B) ∧
      (∀ k ≤ n, ∀ A ∈ Q k, ∀ x ∈ A, ∀ y ∈ A, v k x = v k y) ∧
      (∀ A ∈ Q 0, MeasurableSet[F 0] A) ∧
      ∀ k ≤ n, ∀ A ∈ Q (k + 1), MeasurableSet[F k] A ∧ ∀ x ∈ A, ∀ y ∈ A, f k x = f k y := by
  classical
  obtain ⟨At, hpart, hrefine, hatom⟩ := exists_atom_partitions hfin
  set Q₀ : Finset (Set Ω) := if ∃ c : 𝕜, v 0 = fun _ => c then {univ} else At 0 with hQ₀
  refine ⟨fun k => if k = 0 then Q₀ else At (k - 1), fun hc => by simp [hQ₀, hc],
    fun k _ => ?_, fun k hk A hA => ?_, fun k hk A hA => ?_, fun A hA => ?_,
    fun k hk A hA => ?_⟩
  · by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, hQ₀]
      split_ifs
      · exact isPartition_singleton_univ
      · exact hpart 0
    · simp only [hk0, ↓reduceIte]
      exact hpart _
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA
    rcases k with _ | k
    · simp only [↓reduceIte, hQ₀]
      split_ifs
      · exact ⟨univ, Finset.mem_singleton_self _, subset_univ _⟩
      · exact ⟨A, hA, subset_rfl⟩
    · simpa using hrefine k A hA
  · intro x hx y hy
    rcases k with _ | k
    · simp only [↓reduceIte, hQ₀] at hA
      split_ifs at hA with hc
      · obtain ⟨c, hc⟩ := hc
        simp [hc]
      · obtain ⟨-, z, rfl⟩ := hatom 0 (Nat.zero_le n) A hA
        rw [hv0.eq_of_mem_measurableAtom hx, hv0.eq_of_mem_measurableAtom hy]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA
      obtain ⟨-, z, rfl⟩ := hatom k (by omega) A hA
      rw [(hv k (by omega)).eq_of_mem_measurableAtom hx,
        (hv k (by omega)).eq_of_mem_measurableAtom hy]
  · simp only [↓reduceIte, hQ₀] at hA
    split_ifs at hA
    · rw [Finset.mem_singleton.1 hA]
      exact MeasurableSet.univ
    · exact (hatom 0 (Nat.zero_le n) A hA).1
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA
    obtain ⟨hA, z, rfl⟩ := hatom k hk A hA
    exact ⟨hA, fun x hx y hy => by
      rw [(hf k).eq_of_mem_measurableAtom hx, (hf k).eq_of_mem_measurableAtom hy]⟩

end Refinement

end TauCeti

open TauCeti

variable {Ω E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedField 𝕜] [Module 𝕜 E] {m : MeasurableSpace Ω} [Nonempty Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ} {v : ℕ → Ω → 𝕜}

/-- **One-split refinement of a martingale transform.** Let `f` be a martingale for a filtration
whose levels up to `n` are finite σ-algebras, and let `v` be a predictable scalar multiplier.
Then there are partitions `P 0, …, P N` of the space, each splitting one part of the previous one,
a process `g` that is constant on the parts of `P j` and is a martingale along them, multipliers
`w` and increasing times `t 0 ≤ ⋯ ≤ t n = N` with the following properties:

* `f j = g (t j)` almost everywhere, and the scalar transforms of `f` by `v` and of `g` by `w`
  agree almost everywhere at the times `j` and `t j`;
* `w 0` is constant on the parts of `P 0`, and every later `w (j + 1)` is a constant function;
  each of these constants is a value of `v k` for some `k ≤ n`;
* if `f 0 = 0` almost everywhere then `g 0 = 0` almost everywhere, and if `v 0` is constant then
  `P 0` is the trivial partition `{univ}`. -/
theorem MeasureTheory.Martingale.exists_oneSplitPartitions_scalarTransform
    (hf : Martingale f F μ) (hfin : ∀ j ≤ n, {A : Set Ω | MeasurableSet[F j] A}.Finite)
    (hv0 : StronglyMeasurable[F 0] (v 0)) (hv : ∀ j < n, StronglyMeasurable[F j] (v (j + 1))) :
    ∃ (N : ℕ) (P : ℕ → Finset (Set Ω)) (g : ℕ → Ω → E) (w : ℕ → Ω → 𝕜)
      (t : Fin (n + 1) → ℕ), OneSplitPartitions univ N P ∧ Monotone t ∧ t (Fin.last n) = N ∧
      (∀ j ≤ N, ∀ A ∈ P j, (∃ x, ∀ ω ∈ A, g j ω = x) ∧
        ∫ ω in A, g j ω ∂μ = ∫ ω in A, g N ω ∂μ) ∧
      (∀ A ∈ P 0, ∃ c : 𝕜, (∃ k ≤ n, c ∈ Set.range (v k)) ∧ ∀ ω ∈ A, w 0 ω = c) ∧
      (∀ j < N, ∃ c : 𝕜, (∃ k ≤ n, c ∈ Set.range (v k)) ∧ w (j + 1) = fun _ => c) ∧
      (∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j) ∧
        scalarTransform v f j =ᵐ[μ] scalarTransform w g (t j)) ∧
      (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) ∧ ((∃ c : 𝕜, v 0 = fun _ => c) → (P 0).card = 1) := by
  obtain ⟨Q, hQuniv, hQ, hQQ, hvQ, hQ0, hfQ⟩ := exists_stage_partitions hf.1 hfin hv0 hv
  obtain ⟨N, P, g, w, t, hP0, hP, ht, htN, hg, hw0, hw, htransform, hg0⟩ :=
    exists_oneSplitPartitions_of_stages hf Q hQ hQQ hvQ hQ0 hfQ
  exact ⟨N, P, g, w, t, hP, ht, htN, hg, hw0, hw, htransform, hg0, fun hc => by
    rw [hP0, hQuniv hc, Finset.card_singleton]⟩
