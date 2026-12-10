/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Rosenthal's lemma and Phillips' lemma

The diagonal form of Phillips' lemma is used in the countable interpolation step of
Kühn's theorem. Set functions on `𝒫(ℕ)` are maps `Set ℕ → ℝ` additive on disjoint sets.

* `rosenthal_lemma`: for uniformly bounded nonnegative finitely additive `μₙ` and `ε > 0`, every
  infinite set (given as a strictly increasing sequence) contains an infinite `M` with
  `μₙ(M \ {n}) < ε` for `n ∈ M`.
* `posVar`: the positive variation `P(A) = sup_{B ⊆ A} λ(B)` of a bounded finitely additive `λ`;
  it is nonnegative and finitely additive, and `|λ(A)| ≤ P_λ(A) + P_{-λ}(A)`.
* `phillips_diag`: if bounded finitely additive `νₘ` satisfy `νₘ(S) → 0` for every `S ⊆ ℕ`, then
  `νₘ({m}) → 0` (the diagonal form of Phillips' lemma).

Adapted from the Apache-2.0 Lean formalization accompanying Pascal van den Bosch's thesis.
-/

public section

open Filter Topology Set Finset

namespace TauCeti

/-- Finitely additive set functions on `𝒫(ℕ)`. -/
@[expose] def IsFinAdd (μ : Set ℕ → ℝ) : Prop := ∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T

section FinAdd

variable {μ : Set ℕ → ℝ} (hμ : IsFinAdd μ)
include hμ

theorem IsFinAdd.empty : μ ∅ = 0 := by
  have := hμ ∅ ∅ (disjoint_empty _)
  simp only [union_empty] at this
  linarith

theorem IsFinAdd.diff {S T : Set ℕ} (h : S ⊆ T) : μ T = μ S + μ (T \ S) := by
  rw [← hμ _ _ disjoint_sdiff_right, union_sdiff_cancel h]

theorem IsFinAdd.mono (hpos : ∀ S, 0 ≤ μ S) {S T : Set ℕ} (h : S ⊆ T) : μ S ≤ μ T := by
  rw [hμ.diff h]; linarith [hpos (T \ S)]

/-- Additivity over a finite disjoint family. -/
theorem IsFinAdd.biUnion_range (A : ℕ → Set ℕ) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (n : ℕ) : μ (⋃ i ∈ Finset.range n, A i) = ∑ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero => simp [hμ.empty]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
      hμ _ _ ?_]
    rw [Set.disjoint_iUnion₂_left]
    intro i hi
    exact hA i n (by rw [Finset.mem_range] at hi; omega)

end FinAdd

/-! ### Rosenthal's lemma -/

section Rosenthal

variable {μ : ℕ → Set ℕ → ℝ} (hadd : ∀ n, IsFinAdd (μ n)) (hpos : ∀ n S, 0 ≤ μ n S)
  {C : ℝ} (hC : ∀ n, μ n univ ≤ C)
include hadd hpos hC

/-- There is a candidate singleton on which an infinite subsequence has small mass. -/
private theorem exists_small_singleton_subseq (e : ℕ → ℕ) (he : StrictMono e) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ range e, ∃ a : ℕ → ℕ, StrictMono a ∧ range a ⊆ range e ∧
      (∀ k, c < a k) ∧ (∀ k, μ (a k) {c} < η) := by
  classical
  have hC0 : 0 ≤ C := (hpos 0 univ).trans (hC 0)
  -- `L` candidates; each `n` is small on one of them
  obtain ⟨L, hL⟩ := exists_nat_gt (C / η)
  have hL0 : 0 < L := by
    have : (0 : ℝ) < L := lt_of_le_of_lt (div_nonneg hC0 hη.le) hL
    exact_mod_cast this
  have hsmall : ∀ n, ∃ l : Fin L, μ n {e l} < η := by
    intro n
    by_contra h
    push Not at h
    have hsum := (hadd n).biUnion_range (fun i => {e i}) (fun i j hij => by
      simp only [Set.disjoint_singleton]; exact he.injective.ne hij) L
    have h1 : ∑ i ∈ Finset.range L, μ n {e i} ≥ L * η := by
      have : ∀ i ∈ Finset.range L, η ≤ μ n {e i} := fun i hi =>
        h ⟨i, Finset.mem_range.1 hi⟩
      calc (L : ℝ) * η = ∑ _i ∈ Finset.range L, η := by simp
        _ ≤ _ := Finset.sum_le_sum this
    have h2 : μ n (⋃ i ∈ Finset.range L, {e i}) ≤ C :=
      ((hadd n).mono (hpos n) (subset_univ _)).trans (hC n)
    rw [hsum] at h2
    have : C < L * η := by rwa [div_lt_iff₀ hη] at hL
    linarith
  choose g hg using hsmall
  -- pigeonhole over `k ≥ L`
  obtain ⟨l, hlinf⟩ := Finite.exists_infinite_fiber (fun k : ℕ => g (e (k + L)))
  set c := e l
  have hinf : (Set.ofPred fun k : ℕ => g (e (k + L)) = l).Infinite :=
    Set.infinite_coe_iff.1 hlinf
  set a : ℕ → ℕ := fun i => e (Nat.nth (fun k : ℕ => g (e (k + L)) = l) i + L)
  have ha : StrictMono a := he.comp fun i j h => by
    have := Nat.nth_strictMono hinf h
    omega
  have hamem : ∀ i, g (a i) = l := fun i => Nat.nth_mem_of_infinite hinf i
  have hac : ∀ i, c < a i := fun i => he (by have := l.isLt; omega)
  refine ⟨c, ⟨l, rfl⟩, a, ha, ?_, hac, fun i => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · have := hg (a i)
    rwa [hamem] at this

/-- Thin a sequence by taking one of finitely many disjoint interleavings. -/
private theorem exists_small_mass_subseq (c : ℕ) (a : ℕ → ℕ) (ha : StrictMono a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ μ c (range (a ∘ k)) < ε := by
  classical
  have hC0 : 0 ≤ C := (hpos c univ).trans (hC c)
  -- split `a` into `K` interleaved pieces; one has small `μ c`
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
    exact_mod_cast this
  set P : ℕ → Set ℕ := fun r => range fun i => a (K * i + r)
  have hPdis : ∀ r s, r < K → s < K → r ≠ s → Disjoint (P r) (P s) := by
    intro r s hr hs hrs
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have := ha.injective hj
    have h1 : (K * j + s) % K = s % K := by rw [Nat.mul_add_mod]
    have h2 : (K * i + r) % K = r % K := by rw [Nat.mul_add_mod]
    rw [this, h2, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at h1
    exact hrs (by omega)
  have hexists : ∃ r < K, μ c (P r) < ε := by
    by_contra h
    push Not at h
    have hsum := (hadd c).biUnion_range (fun r => if r < K then P r else ∅) (fun r s hrs => by
      by_cases hr : r < K <;> by_cases hs : s < K <;> simp [hr, hs, hPdis r s _ _ hrs]) K
    have h1 : ∑ r ∈ Finset.range K, μ c (if r < K then P r else ∅) ≥ K * ε := by
      calc (K : ℝ) * ε = ∑ _r ∈ Finset.range K, ε := by simp
        _ ≤ _ := Finset.sum_le_sum fun r hr => by
            rw [ite_eq_left (Finset.mem_range.1 hr)]; exact h r (Finset.mem_range.1 hr)
    have h2 := ((hadd c).mono (hpos c)
      (subset_univ (⋃ r ∈ Finset.range K, (if r < K then P r else ∅)))).trans (hC c)
    rw [hsum] at h2
    have : 2 * C < K * ε := by rwa [div_lt_iff₀ hε] at hK
    nlinarith
  obtain ⟨r, _, hrsmall⟩ := hexists
  refine ⟨fun i => K * i + r, fun i j h => ?_, hrsmall⟩
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hK0) r

/-- One step of Rosenthal's construction. -/
private theorem rosenthal_step (e : ℕ → ℕ) (he : StrictMono e) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ c, c ∈ range e ∧ ∃ e' : ℕ → ℕ, StrictMono e' ∧ range e' ⊆ range e ∧ (∀ k, c < e' k) ∧
      (∀ k, μ (e' k) {c} < η) ∧ μ c (range e') < ε := by
  obtain ⟨c, hc, a, ha, hmem, hgt, hη'⟩ := exists_small_singleton_subseq hadd hpos hC e he hη
  obtain ⟨k, hk, hε'⟩ := exists_small_mass_subseq hadd hpos hC c a ha hε
  refine ⟨c, hc, a ∘ k, ha.comp hk, ?_, fun i => hgt (k i), fun i => hη' (k i), hε'⟩
  rintro _ ⟨i, rfl⟩
  exact hmem ⟨k i, rfl⟩

omit hpos hC in
private theorem mass_range_diff_singleton_lt (n : ℕ → ℕ) (hmono : StrictMono n) (i : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ∀ j < i, μ (n i) {n j} < ε / 2 ^ (j + 2))
    (hlate : μ (n i) (range n ∩ Ioi (n i)) < ε / 2) :
    μ (n i) (range n \ {n i}) < ε := by
  -- split `M \ {n i}` into earlier and later points
  have hsplit : range n \ {n i} = (⋃ j ∈ Finset.range i, {n j}) ∪ (range n ∩ Ioi (n i)) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Finset.mem_range, Set.mem_inter_iff, Set.mem_Ioi, exists_prop]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inl ⟨j, h, rfl⟩
      · exact absurd (by rw [h]) hj
      · exact Or.inr ⟨⟨j, rfl⟩, hmono h⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨⟨j, rfl⟩, hj⟩)
      · exact ⟨⟨j, rfl⟩, (hmono hj).ne⟩
      · exact ⟨⟨j, rfl⟩, hj.ne'⟩
  have hdisj : Disjoint (⋃ j ∈ Finset.range i, ({n j} : Set ℕ)) (range n ∩ Ioi (n i)) := by
    rw [Set.disjoint_iUnion₂_left]
    intro j hj
    rw [Set.disjoint_singleton_left]
    rintro ⟨-, h⟩
    exact absurd (hmono (Finset.mem_range.1 hj)) (not_lt.2 (le_of_lt h))
  rw [hsplit, hadd (n i) _ _ hdisj, (hadd (n i)).biUnion_range (fun j => {n j}) (fun j k hjk => by
    simp only [Set.disjoint_singleton]; exact hmono.injective.ne hjk)]
  have hsum : ∑ j ∈ Finset.range i, μ (n i) {n j} ≤ ε / 2 := by
    calc ∑ j ∈ Finset.range i, μ (n i) {n j} ≤ ∑ j ∈ Finset.range i, ε / 2 ^ (j + 2) :=
          Finset.sum_le_sum fun j hj => (hsmall j (Finset.mem_range.1 hj)).le
      _ = ε / 4 * ∑ j ∈ Finset.range i, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [one_div_pow, pow_add]; ring
      _ ≤ ε / 4 * 2 := by gcongr; exact sum_geometric_two_le _
      _ = ε / 2 := by ring
  linarith

/-- **Rosenthal's lemma.** -/
theorem rosenthal_lemma (N₀ : ℕ → ℕ) (hN₀ : StrictMono N₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ range N₀ ∧ ∀ i, μ (m i) (range m \ {m i}) < ε := by
  classical
  have hstep := fun (i : ℕ) (e : {e : ℕ → ℕ // StrictMono e}) =>
    rosenthal_step hadd hpos hC e.val e.property (η := ε / 2 ^ (i + 2)) (ε := ε / 2) (by positivity)
      (by positivity)
  choose c hc e' he' hrange hgt hη hfwd using hstep
  -- the sequence of sets and points
  let E : ℕ → {e : ℕ → ℕ // StrictMono e} := fun i =>
    Nat.rec (motive := fun _ => {e : ℕ → ℕ // StrictMono e}) ⟨N₀, hN₀⟩
      (fun i e => ⟨e' i e, he' i e⟩) i
  set n : ℕ → ℕ := fun i => c i (E i)
  have hE : ∀ i, E (i + 1) = ⟨e' i (E i), he' i (E i)⟩ := fun i => rfl
  have hsub : ∀ i, range (E (i + 1)).val ⊆ range (E i).val := fun i => by
    rw [hE]; exact hrange i (E i)
  have hsub' : ∀ i j, i ≤ j → range (E j).val ⊆ range (E i).val := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact (hsub _).trans ih
  have hnE : ∀ i, n i ∈ range (E i).val := fun i => hc i (E i)
  -- later points lie in the set chosen at step `i`
  have hlater : ∀ i j, i < j → n j ∈ range (E (i + 1)).val := fun i j hij =>
    hsub' (i + 1) j hij (hnE j)
  have hgt' : ∀ i j, i < j → n i < n j := by
    intro i j hij
    obtain ⟨k, hk⟩ := hlater i j hij
    rw [hE] at hk
    rw [← hk]; exact hgt i (E i) k
  have hmono : StrictMono n := fun i j h => hgt' i j h
  refine ⟨n, hmono, fun x ⟨i, hi⟩ => by
    rw [← hi]; exact hsub' 0 i (Nat.zero_le _) (hnE i), fun i => ?_⟩
  -- earlier points: each is small
  have hearly : ∀ j < i, μ (n i) {n j} < ε / 2 ^ (j + 2) := by
    intro j hj
    obtain ⟨k, hk⟩ := hlater j i hj
    rw [hE] at hk
    rw [← hk]; exact hη j (E j) k
  -- later points: inside the set chosen at step `i`
  have hlate : μ (n i) (range n ∩ Ioi (n i)) < ε / 2 := by
    refine lt_of_le_of_lt ((hadd (n i)).mono (hpos (n i)) ?_) (hfwd i (E i))
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    have hij : i < j := hmono.lt_iff_lt.1 hj
    have := hlater i j hij
    rwa [hE] at this
  exact mass_range_diff_singleton_lt hadd n hmono i hε hearly hlate

end Rosenthal

/-! ### Variations and Phillips' lemma -/

/-- The positive variation `P(A) = sup_{B ⊆ A} λ(B)`. -/
noncomputable def posVar (lam : Set ℕ → ℝ) (A : Set ℕ) : ℝ := sSup ((fun B => lam B) '' {B | B ⊆ A})

section Var

variable {lam : Set ℕ → ℝ} (hlam : IsFinAdd lam) {B : ℝ} (hB : ∀ S, |lam S| ≤ B)
include hlam hB

omit hlam in
theorem bddAbove_posVar (A : Set ℕ) : BddAbove ((fun S => lam S) '' {S | S ⊆ A}) :=
  ⟨B, by rintro _ ⟨S, -, rfl⟩; exact (le_abs_self _).trans (hB S)⟩

omit hlam in
theorem le_posVar {A S : Set ℕ} (h : S ⊆ A) : lam S ≤ posVar lam A :=
  le_csSup (bddAbove_posVar hB A) ⟨S, h, rfl⟩

theorem posVar_nonneg (A : Set ℕ) : 0 ≤ posVar lam A := by
  have := le_posVar hB (empty_subset A)
  rwa [hlam.empty] at this

omit hlam in
theorem posVar_le (A : Set ℕ) : posVar lam A ≤ B :=
  csSup_le ⟨_, ∅, empty_subset A, rfl⟩ (by rintro _ ⟨S, -, rfl⟩; exact (le_abs_self _).trans (hB S))

theorem isFinAdd_posVar : IsFinAdd (posVar lam) := by
  intro S T hST
  have hne : ∀ A : Set ℕ, ((fun B => lam B) '' {B | B ⊆ A}).Nonempty := fun A =>
    ⟨_, ∅, empty_subset A, rfl⟩
  apply le_antisymm
  · refine csSup_le (hne _) ?_
    rintro _ ⟨U, hU, rfl⟩
    have hsplit : U = (U ∩ S) ∪ (U ∩ T) := by
      rw [← inter_union_distrib_left, inter_eq_left.2 hU]
    change lam U ≤ _
    rw [hsplit, hlam _ _ (hST.mono Set.inter_subset_right Set.inter_subset_right)]
    exact add_le_add (le_posVar hB Set.inter_subset_right)
      (le_posVar hB Set.inter_subset_right)
  · have h1 : ∀ U, U ⊆ S → ∀ V, V ⊆ T → lam U + lam V ≤ posVar lam (S ∪ T) := by
      intro U hU V hV
      rw [← hlam _ _ (hST.mono hU hV)]
      exact le_posVar hB (union_subset_union hU hV)
    have h2 : posVar lam S ≤ posVar lam (S ∪ T) - posVar lam T := by
      refine csSup_le (hne _) ?_
      rintro _ ⟨U, hU, rfl⟩
      have : posVar lam T ≤ posVar lam (S ∪ T) - lam U := by
        refine csSup_le (hne _) ?_
        rintro _ ⟨V, hV, rfl⟩
        linarith [h1 U hU V hV]
      linarith
    linarith

theorem abs_le_posVar_add (A : Set ℕ) :
    |lam A| ≤ posVar lam A + posVar (fun S => -lam S) A := by
  have hneg : IsFinAdd fun S => -lam S := fun S T h => by
    change -lam (S ∪ T) = -lam S + -lam T
    rw [hlam S T h]; ring
  have hB' : ∀ S, |(fun S => -lam S) S| ≤ B := fun S => by simpa using hB S
  have h1 := le_posVar hB (le_refl A)
  have h2 := le_posVar hB' (le_refl A)
  have h3 := posVar_nonneg hlam hB A
  have h4 := posVar_nonneg hneg hB' A
  rw [abs_le]; constructor <;> linarith

end Var

/-- **Phillips' lemma, diagonal form.** If uniformly bounded finitely additive `νₘ` on `𝒫(ℕ)`
satisfy `νₘ(S) → 0` for every `S`, then `νₘ({m}) → 0`. -/
theorem phillips_diag (ν : ℕ → Set ℕ → ℝ) (hadd : ∀ m, IsFinAdd (ν m)) {B : ℝ}
    (hB : ∀ m S, |ν m S| ≤ B) (hconv : ∀ S, Tendsto (fun m => ν m S) atTop (𝓝 0)) :
    Tendsto (fun m => ν m {m}) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨γ, hγ, hfreq⟩ := hnot
  obtain ⟨N₀, hN₀, hN₀γ⟩ := Filter.extraction_of_frequently_atTop
    (P := fun m => γ ≤ |ν m {m}|) (frequently_atTop.2 fun N => by
      obtain ⟨m, hm, hd⟩ := hfreq N
      exact ⟨m, hm, by simpa [Real.dist_eq] using hd⟩)
  -- Rosenthal's lemma for the total variations
  set μ : ℕ → Set ℕ → ℝ := fun m A => posVar (ν m) A + posVar (fun S => -ν m S) A
  have hB' : ∀ m S, |(fun S => -ν m S) S| ≤ B := fun m S => by simpa using hB m S
  have hadd' : ∀ m, IsFinAdd fun S => -ν m S := fun m S T h => by
    change -ν m (S ∪ T) = -ν m S + -ν m T
    rw [hadd m S T h]; ring
  have hμadd : ∀ m, IsFinAdd (μ m) := fun m S T h => by
    simp only [μ, isFinAdd_posVar (hadd m) (hB m) S T h,
      isFinAdd_posVar (hadd' m) (hB' m) S T h]
    ring
  have hμpos : ∀ m S, 0 ≤ μ m S := fun m S =>
    add_nonneg (posVar_nonneg (hadd m) (hB m) S) (posVar_nonneg (hadd' m) (hB' m) S)
  have hμC : ∀ m, μ m univ ≤ 2 * B := fun m => by
    have := posVar_le (hB m) univ
    have := posVar_le (hB' m) univ
    simp only [μ]; linarith
  obtain ⟨n, hn, hnN, hnsmall⟩ :=
    rosenthal_lemma hμadd hμpos hμC N₀ hN₀ (half_pos hγ)
  -- on `M = range n`, `|ν(M)| ≥ γ/2`
  have hbig : ∀ i, γ / 2 ≤ |ν (n i) (range n)| := by
    intro i
    obtain ⟨j, hj⟩ := hnN ⟨i, rfl⟩
    have hdiag : γ ≤ |ν (n i) {n i}| := by rw [← hj]; exact hN₀γ j
    have hsplit : ν (n i) (range n) = ν (n i) {n i} + ν (n i) (range n \ {n i}) := by
      rw [← hadd (n i) _ _ disjoint_sdiff_right, union_sdiff_cancel (by
        rw [Set.singleton_subset_iff]; exact ⟨i, rfl⟩)]
    have hrest := (abs_le_posVar_add (hadd (n i)) (hB (n i)) (range n \ {n i})).trans_lt
      (hnsmall i)
    rw [hsplit]
    calc γ / 2 ≤ |ν (n i) {n i}| - |ν (n i) (range n \ {n i})| := by linarith
      _ ≤ _ := by
        have := abs_add_le (ν (n i) {n i} + ν (n i) (range n \ {n i})) (-ν (n i) (range n \ {n i}))
        simp only [add_neg_cancel_right, abs_neg] at this
        linarith
  have hlim := (hconv (range n)).comp hn.tendsto_atTop
  obtain ⟨i, hi⟩ := ((hlim.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < γ / 2 by
    rw [abs_zero]; positivity))).exists
  exact absurd (hbig i) (not_le.2 hi)

end TauCeti
