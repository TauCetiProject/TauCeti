/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AddContent.Variation

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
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
* `positiveVariation`: the positive variation `P(A) = sup_{B ⊆ A} λ(B)` of a bounded
  finitely additive `λ` is nonnegative and finitely additive.
* `phillips_diag`: if uniformly bounded finitely additive `νₘ` converge pointwise to zero,
  then `νₘ({m}) → 0`.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 1.31 and the proof of Kühn's criterion.
* H. P. Rosenthal, *On relatively disjoint families of measures, with some applications to Banach
  space theory*, Studia Math. 37 (1970), 13–36. <https://doi.org/10.4064/sm-37-1-13-36>
* R. S. Phillips, *On linear transformations*, Trans. Amer. Math. Soc. 48 (1940), Lemma 3.3.
* P. van den Bosch, *GrothendieckMarcinkiewicz* (Apache-2.0), `rosenthal_lemma`, `posVar`,
  and `phillips_diag`.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Phillips.lean>
-/

public section

open Filter Topology Set Finset MeasureTheory
open MeasureTheory.AddContent

namespace TauCeti

/-! ### Rosenthal's lemma -/

section Rosenthal

variable {μ : ℕ → AddContent ℝ (univ : Set (Set ℕ))} (hpos : ∀ n S, 0 ≤ μ n S)
  {C : ℝ} (hC : ∀ n, μ n univ ≤ C)
include hpos hC

/-- There is a candidate singleton on which an infinite subsequence has small mass. -/
private theorem exists_small_singleton_subseq (e : ℕ → ℕ) (he : StrictMono e) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ range e, ∃ a : ℕ → ℕ, StrictMono a ∧ range a ⊆ range e ∧
      (∀ k, c < a k) ∧ (∀ k, μ (a k) {c} < η) := by
  classical
  -- Among `L` candidates, every content is small on at least one.
  obtain ⟨L, hL⟩ := exists_nat_gt (C / η)
  have hsmall : ∀ n, ∃ l : Fin L, μ n {e l} < η := by
    intro n
    have hL' : C < L * η := by rwa [div_lt_iff₀ hη] at hL
    obtain ⟨i, hi, hsmall⟩ := exists_lt_of_apply_lt_card_mul (μ n)
      isSetRing_univ (fun S _ => hpos n S)
      (A := fun i => {e i}) (s := Finset.range L) (fun _ _ => mem_univ _)
      (fun i _ j _ hij => Set.disjoint_singleton.2 (he.injective.ne hij))
      (mem_univ univ) (fun _ _ => subset_univ _)
      (by rw [Finset.card_range]; exact (hC n).trans_lt hL')
    exact ⟨⟨i, Finset.mem_range.1 hi⟩, hsmall⟩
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
private theorem exists_subseq_range_apply_lt (c : ℕ) (a : ℕ → ℕ) (ha : StrictMono a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ μ c (range (a ∘ k)) < ε := by
  classical
  have hC0 : 0 ≤ C := (hpos c univ).trans (hC c)
  -- split `a` into `K` interleaved pieces; one has small `μ c`
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg hC0 hε.le) hK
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
  have hK' : C < K * ε := by rwa [div_lt_iff₀ hε] at hK
  obtain ⟨r, _, hrsmall⟩ := exists_lt_of_apply_lt_card_mul (μ c)
    isSetRing_univ (fun S _ => hpos c S)
    (A := P) (s := Finset.range K) (fun _ _ => mem_univ _)
    (fun i hi j hj hij => hPdis i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij)
    (mem_univ univ) (fun _ _ => subset_univ _)
    (by rw [Finset.card_range]; exact (hC c).trans_lt hK')
  refine ⟨fun i => K * i + r, fun i j h => ?_, hrsmall⟩
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hK0) r

/-- One step of Rosenthal's construction. -/
private theorem rosenthal_step (e : ℕ → ℕ) (he : StrictMono e) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ c, c ∈ range e ∧ ∃ e' : ℕ → ℕ, StrictMono e' ∧ range e' ⊆ range e ∧ (∀ k, c < e' k) ∧
      (∀ k, μ (e' k) {c} < η) ∧ μ c (range e') < ε := by
  obtain ⟨c, hc, a, ha, hmem, hgt, hη'⟩ := exists_small_singleton_subseq hpos hC e he hη
  obtain ⟨k, hk, hε'⟩ := exists_subseq_range_apply_lt hpos hC c a ha hε
  refine ⟨c, hc, a ∘ k, ha.comp hk, ?_, fun i => hgt (k i), fun i => hη' (k i), hε'⟩
  rintro _ ⟨i, rfl⟩
  exact hmem ⟨k i, rfl⟩

omit hpos hC in
private theorem range_sdiff_singleton_lt (n : ℕ → ℕ) (hmono : StrictMono n) (i : ℕ)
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
  rw [hsplit, addContent_union isSetRing_univ (mem_univ _) (mem_univ _) hdisj,
    addContent_biUnion_eq isSetRing_univ (fun _ _ => mem_univ _)
      (fun j _ k _ hjk => Set.disjoint_singleton.2 (hmono.injective.ne hjk))]
  have hsum : ∑ j ∈ Finset.range i, μ (n i) {n j} ≤ ε / 2 := by
    calc ∑ j ∈ Finset.range i, μ (n i) {n j} ≤ ∑ j ∈ Finset.range i, ε / 2 ^ (j + 2) :=
          Finset.sum_le_sum fun j hj => (hsmall j (Finset.mem_range.1 hj)).le
      _ = ε / 4 * ∑ j ∈ Finset.range i, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [one_div_pow, pow_add]; ring
      _ ≤ ε / 4 * 2 := by gcongr; exact sum_geometric_two_le _
      _ = ε / 2 := by ring
  linarith

/-- Rosenthal's lemma. A sequence of nonnegative contents bounded by a common constant at
`univ` and an increasing sequence `N₀` admit a thinning `m` for which the content indexed by
`m i` assigns mass less than `ε` to the range of `m` with `m i` removed. -/
theorem rosenthal_lemma (N₀ : ℕ → ℕ) (hN₀ : StrictMono N₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ range N₀ ∧ ∀ i, μ (m i) (range m \ {m i}) < ε := by
  classical
  have hstep := fun (i : ℕ) (e : {e : ℕ → ℕ // StrictMono e}) =>
    rosenthal_step hpos hC e.val e.property (η := ε / 2 ^ (i + 2)) (ε := ε / 2) (by positivity)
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
  have hmono : StrictMono n := by
    intro i j hij
    obtain ⟨k, hk⟩ := hlater i j hij
    rw [hE] at hk
    rw [← hk]; exact hgt i (E i) k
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
    refine lt_of_le_of_lt (addContent_mono_of_nonneg isSetRing_univ (fun A _ => hpos (n i) A)
      (mem_univ _) (mem_univ _) ?_) (hfwd i (E i))
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    have hij : i < j := hmono.lt_iff_lt.1 hj
    have := hlater i j hij
    rwa [hE] at this
  exact range_sdiff_singleton_lt (μ := μ) n hmono i hε hearly hlate

end Rosenthal

/-- **Phillips' lemma, diagonal form.** If uniformly bounded finitely additive `νₘ` on `𝒫(ℕ)`
satisfy `νₘ(S) → 0` for every `S`, then `νₘ({m}) → 0`. -/
theorem phillips_diag (ν : ℕ → AddContent ℝ (univ : Set (Set ℕ))) {B : ℝ}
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
  obtain ⟨n, hn, hnN, hnsmall⟩ :=
    rosenthal_lemma (μ := fun m => totalVariation (ν m) (hB m))
      (fun m => totalVariation_nonneg (ν m) (hB m))
      (fun m => totalVariation_le (ν m) (hB m) univ) N₀ hN₀ (half_pos hγ)
  -- on `M = range n`, `|ν(M)| ≥ γ/2`
  have hbig : ∀ i, γ / 2 ≤ |ν (n i) (range n)| := by
    intro i
    obtain ⟨j, hj⟩ := hnN ⟨i, rfl⟩
    have hdiag : γ ≤ |ν (n i) {n i}| := by rw [← hj]; exact hN₀γ j
    have hsplit : ν (n i) (range n) = ν (n i) {n i} + ν (n i) (range n \ {n i}) := by
      rw [← addContent_union isSetRing_univ (mem_univ _) (mem_univ _) disjoint_sdiff_right,
        union_sdiff_cancel (by
          rw [Set.singleton_subset_iff]; exact ⟨i, rfl⟩)]
    have hrest := (abs_le_totalVariation (ν (n i)) (hB (n i)) (range n \ {n i})).trans_lt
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
