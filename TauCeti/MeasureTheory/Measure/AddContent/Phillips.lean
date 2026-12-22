/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AddContent.Variation

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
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
Kühn's theorem. Finitely additive set functions on `𝒫(ℕ)` are represented as
`AddContent ℝ (univ : Set (Set ℕ))`.

* `rosenthal_lemma`: for uniformly bounded nonnegative finitely additive `μₙ` and `ε > 0`, every
  infinite set (given as a strictly increasing sequence) contains an infinite `M` with
  `μₙ(M \ {n}) < ε` for `n ∈ M`.
* `phillips_diag`: if uniformly bounded finitely additive `νₘ` converge pointwise to zero,
  then `νₘ({m}) → 0`.
* `tendsto_tsum_norm_addContent_singleton`: if uniformly bounded finitely additive complex `μₙ`
  converge pointwise to zero, then `∑ₖ |μₙ({k})| → 0`. Otherwise there are disjoint finite sets `Eⱼ`
  and indices `nⱼ` with `|μₙⱼ(Eⱼ)|` bounded below, which contradicts the diagonal form for the set
  functions `S ↦ μₙⱼ(⋃_{i ∈ S} Eᵢ)`.
* `summable_norm_addContent_singleton`: the point masses of a bounded finitely additive complex
  measure on `ℕ` are summable.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 1.31 and the proof of Kühn's criterion.
* H. P. Rosenthal, *On relatively disjoint families of measures, with some applications to Banach
  space theory*, Studia Math. 37 (1970), 13–36. <https://doi.org/10.4064/sm-37-1-13-36>
* R. S. Phillips, *On linear transformations*, Trans. Amer. Math. Soc. 48 (1940), Lemma 3.3.
* P. van den Bosch, *GrothendieckMarcinkiewicz* (Apache-2.0), `rosenthal_lemma`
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

private theorem exists_card_forall_exists_small_set {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ n (A : ℕ → Set ℕ), ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint A →
      ∃ i ∈ Finset.range N, μ n (A i) < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / η)
  have hC0 : 0 ≤ C := (hpos 0 univ).trans (hC 0)
  have hN0 : (0 : ℝ) < N := (div_nonneg hC0 hη.le).trans_lt hN
  refine ⟨N, by exact_mod_cast hN0, fun n A hdis => ?_⟩
  exact exists_lt_of_apply_lt_card_mul (μ n) isSetRing_univ (fun S _ => hpos n S)
    (fun _ _ => mem_univ _) hdis (mem_univ univ) (fun _ _ => subset_univ _) (by
      rw [Finset.card_range]
      exact (hC n).trans_lt ((div_lt_iff₀ hη).1 hN))

/-- There is a candidate singleton on which an infinite subsequence has small mass. -/
private theorem exists_small_singleton_subseq (e : ℕ → ℕ) (he : StrictMono e) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ range e, ∃ a : ℕ → ℕ, StrictMono a ∧ range a ⊆ range e ∧
      (∀ k, c < a k) ∧ (∀ k, μ (a k) {c} < η) := by
  classical
  -- Among `L` candidates, every content is small on at least one.
  obtain ⟨L, _, hL⟩ := exists_card_forall_exists_small_set hpos hC hη
  have hsmall : ∀ n, ∃ l : Fin L, μ n {e l} < η := by
    intro n
    obtain ⟨i, hi, hsmall⟩ := hL n (fun i => {e i})
      (fun i _ j _ hij => Set.disjoint_singleton.2 (he.injective.ne hij))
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
  obtain ⟨K, hK0, hK⟩ := exists_card_forall_exists_small_set hpos hC hε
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
  obtain ⟨r, _, hrsmall⟩ := hK c P
    (fun i hi j hj hij => hPdis i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij)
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
  have hsub' : Antitone fun i => range (E i).val := antitone_nat_of_succ_le hsub
  have hnE : ∀ i, n i ∈ range (E i).val := fun i => hc i (E i)
  -- later points lie in the set chosen at step `i`
  have hlater : ∀ i j, i < j → n j ∈ range (E (i + 1)).val := fun i j hij =>
    hsub' hij (hnE j)
  have hmono : StrictMono n := by
    intro i j hij
    obtain ⟨k, hk⟩ := hlater i j hij
    rw [hE] at hk
    rw [← hk]; exact hgt i (E i) k
  refine ⟨n, hmono, fun x ⟨i, hi⟩ => by
    rw [← hi]; exact hsub' (Nat.zero_le _) (hnE i), fun i => ?_⟩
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
  have hbdd (m : ℕ) : BddAbove (range fun S => |ν m S|) :=
    ⟨_, by rintro _ ⟨S, rfl⟩; exact hB m S⟩
  -- Rosenthal's lemma for the total variations
  obtain ⟨n, hn, hnN, hnsmall⟩ :=
    rosenthal_lemma (μ := fun m => totalVariation (ν m) (hbdd m))
      (fun m => totalVariation_nonneg (ν m) (hbdd m))
      (fun m => totalVariation_le (ν m) (hbdd m) (hB m) univ) N₀ hN₀ (half_pos hγ)
  -- on `M = range n`, `|ν(M)| ≥ γ/2`
  have hbig : ∀ i, γ / 2 ≤ |ν (n i) (range n)| := by
    intro i
    obtain ⟨j, hj⟩ := hnN ⟨i, rfl⟩
    have hdiag : γ ≤ |ν (n i) {n i}| := by rw [← hj]; exact hN₀γ j
    have hsplit : ν (n i) (range n) = ν (n i) {n i} + ν (n i) (range n \ {n i}) := by
      rw [← addContent_union isSetRing_univ (mem_univ _) (mem_univ _) disjoint_sdiff_right,
        union_sdiff_cancel (by
          rw [Set.singleton_subset_iff]; exact ⟨i, rfl⟩)]
    have hrest := (abs_le_totalVariation (ν (n i)) (hbdd (n i)) (range n \ {n i})).trans_lt
      (hnsmall i)
    rw [hsplit]
    calc γ / 2 ≤ |ν (n i) {n i}| - |ν (n i) (range n \ {n i})| := by linarith
      _ ≤ _ := abs_sub_abs_le_abs_add _ _
  have hlim := (hconv (range n)).comp hn.tendsto_atTop
  obtain ⟨i, hi⟩ := ((hlim.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < γ / 2 by
    rw [abs_zero]; positivity))).exists
  exact absurd (hbig i) (not_le.2 hi)

/-! ### The summed form of Phillips' lemma -/

/-- Some partial sum of finitely many complex numbers has norm at least a quarter of the sum of the
norms. -/
private theorem exists_subset_sum_norm_le (F : Finset ℕ) (z : ℕ → ℂ) :
    ∃ E ⊆ F, ∑ k ∈ F, ‖z k‖ ≤ 4 * ‖∑ k ∈ E, z k‖ := by
  classical
  by_contra! h
  have key (f : ℂ →ₗ[ℝ] ℝ) (hf : ∀ w, f w ≤ ‖w‖) :
      4 * ∑ k ∈ F, max (f (z k)) 0 ≤ ∑ k ∈ F, ‖z k‖ ∧
        (4 * ∑ k ∈ F, max (f (z k)) 0 < ∑ k ∈ F, ‖z k‖) := by
    have h1 := h (F.filter fun k => 0 ≤ f (z k)) (Finset.filter_subset _ _)
    have h2 : ∑ k ∈ F, max (f (z k)) 0 = f (∑ k ∈ F.filter (fun k => 0 ≤ f (z k)), z k) := by
      rw [map_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by
        split_ifs with h <;> simp [h, le_of_not_ge]
    have h3 := hf (∑ k ∈ F.filter (fun k => 0 ≤ f (z k)), z k)
    constructor <;> linarith
  have h1 := (key Complex.reLm Complex.re_le_norm).2
  have h2 := (key (-Complex.reLm) fun w => by simpa using Complex.re_le_norm (-w)).2
  have h3 := (key Complex.imLm Complex.im_le_norm).2
  have h4 := (key (-Complex.imLm) fun w => by simpa using Complex.im_le_norm (-w)).2
  have h5 : ∑ k ∈ F, ‖z k‖ ≤ ∑ k ∈ F, (max ((z k).re) 0 + max (-(z k).re) 0 +
      (max ((z k).im) 0 + max (-(z k).im) 0)) := Finset.sum_le_sum fun k _ => by
    have := Complex.norm_le_abs_re_add_abs_im (z k)
    rw [← max_zero_add_max_neg_zero_eq_abs_self, ← max_zero_add_max_neg_zero_eq_abs_self] at this
    simpa [max_comm] using this
  simp only [Finset.sum_add_distrib] at h5
  simp at h1 h2 h3 h4
  linarith


/-- The value of a finitely additive set function on a finite set is the sum of the point masses. -/
private theorem addContent_coe_finset (μ : AddContent ℂ (univ : Set (Set ℕ))) (T : Finset ℕ) :
    μ T = ∑ k ∈ T, μ {k} := by
  have : (T : Set ℕ) = ⋃ k ∈ T, {k} := by ext; simp
  rw [this]
  exact addContent_biUnion (fun _ _ => mem_univ _) (fun i _ j _ hij => by simpa using hij)
    (mem_univ _)

/-- For disjoint finite sets `E j`, the finitely additive set function
`s ↦ f (μ (⋃ j ∈ s, E j))`. -/
private noncomputable def blockContent (μ : AddContent ℂ (univ : Set (Set ℕ))) {E : ℕ → Finset ℕ}
    (hE : Pairwise (Function.onFun Disjoint E)) (f : ℂ →ₗ[ℝ] ℝ) :
    AddContent ℝ (univ : Set (Set ℕ)) where
  toFun s := f (μ (⋃ j ∈ s, (E j : Set ℕ)))
  empty' := by simp
  sUnion' I _ hI _ := by
    rw [← map_sum]
    congr 1
    rw [← addContent_biUnion (m := μ) (f := fun s => ⋃ j ∈ s, (E j : Set ℕ))
      (fun _ _ => mem_univ _) ?_ (mem_univ _)]
    · congr 1
      ext k
      simp only [mem_iUnion, mem_sUnion, Finset.mem_coe, exists_prop]
      exact ⟨fun ⟨j, ⟨s, hs, hj⟩, hk⟩ => ⟨s, hs, j, hj, hk⟩,
        fun ⟨s, hs, j, hj, hk⟩ => ⟨j, ⟨s, hs, hj⟩, hk⟩⟩
    · intro s hs t ht hst
      refine Set.disjoint_left.mpr fun k hks hkt => ?_
      obtain ⟨i, hi, hki⟩ := mem_iUnion₂.mp hks
      obtain ⟨j, hj, hkj⟩ := mem_iUnion₂.mp hkt
      have hij : i = j := by
        by_contra hij
        exact Finset.disjoint_left.mp (hE hij) hki hkj
      exact Set.disjoint_left.mp (hI hs ht hst) hi (hij ▸ hj)

/-- The point masses of a bounded finitely additive complex measure on `ℕ` are summable. -/
theorem summable_norm_addContent_singleton (μ : AddContent ℂ (univ : Set (Set ℕ))) {B : ℝ}
    (hB : ∀ S, ‖μ S‖ ≤ B) : Summable fun k => ‖μ {k}‖ :=
  summable_of_sum_le (c := 4 * B) (fun _ => norm_nonneg _) fun T => by
    obtain ⟨E, _, hE⟩ := exists_subset_sum_norm_le T fun k => μ {k}
    rw [← addContent_coe_finset] at hE
    linarith [hB E]

/-- **Phillips' lemma.** If uniformly bounded finitely additive complex measures `μ n` on the
subsets of `ℕ` converge to zero on every subset, then `∑ k, ‖μ n {k}‖ → 0`. -/
theorem tendsto_tsum_norm_addContent_singleton (μ : ℕ → AddContent ℂ (univ : Set (Set ℕ)))
    {B : ℝ} (hB : ∀ n S, ‖μ n S‖ ≤ B) (h0 : ∀ S, Tendsto (fun n => μ n S) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k, ‖μ n {k}‖) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n =>
    ha.trans_le (tsum_nonneg fun _ => norm_nonneg _), fun ε hε => ?_⟩
  by_contra hcon
  -- disjoint blocks `E` and indices `n` with `‖μ n E‖` bounded below
  obtain ⟨f, hP, hr⟩ := exists_seq_of_forall_finset_exists
    (fun x : ℕ × Finset ℕ => ε / 8 ≤ ‖μ x.1 x.2‖)
    (fun x y => x.1 < y.1 ∧ Disjoint x.2 y.2) fun s _ => by
      let Q : Finset ℕ := s.biUnion fun x => x.2
      have hQ : Tendsto (fun n => ∑ k ∈ Q, ‖μ n {k}‖) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Q fun k _ => (h0 {k}).norm
      obtain ⟨n, hn, hnQ, hns⟩ := ((not_eventually.mp hcon).and_eventually ((hQ.eventually_lt_const
        (show 0 < ε / 4 by positivity)).and (eventually_gt_atTop (s.sup fun x => x.1)))).exists
      rw [not_lt] at hn
      have hsum := (summable_norm_addContent_singleton (μ n) (hB n)).hasSum
      obtain ⟨T, hT⟩ := (hsum.eventually_const_lt
        (show ∑' k, ‖μ n {k}‖ - ε / 4 < ∑' k, ‖μ n {k}‖ by linarith)).exists
      have hTQ : ∑ k ∈ T, ‖μ n {k}‖ ≤ ∑ k ∈ T \ Q, ‖μ n {k}‖ + ∑ k ∈ Q, ‖μ n {k}‖ := by
        rw [← Finset.sum_union Finset.sdiff_disjoint]
        exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun _ _ _ => norm_nonneg _
      obtain ⟨E, hE, hE4⟩ := exists_subset_sum_norm_le (T \ Q) fun k => μ n {k}
      rw [← addContent_coe_finset] at hE4
      exact ⟨(n, E), by dsimp only; linarith, fun x hx =>
        ⟨(Finset.le_sup (f := fun x : ℕ × Finset ℕ => x.1) hx).trans_lt hns,
          Finset.disjoint_of_subset_right hE <| (Finset.disjoint_sdiff (s := Q)).mono_left
            (Finset.subset_biUnion_of_mem (fun x => x.2) hx)⟩⟩
  have hE : Pairwise (Function.onFun Disjoint fun j => (f j).2) := fun i j hij =>
    hij.lt_or_gt.elim (fun h => (hr i j h).2) fun h => (hr j i h).2.symm
  have hn : StrictMono fun j => (f j).1 := fun i j h => (hr i j h).1
  -- apply the diagonal form to the real and imaginary parts of the measures on the blocks
  have key (g : ℂ →ₗ[ℝ] ℝ) (hg : ∀ z, |g z| ≤ ‖z‖) :
      Tendsto (fun j => g (μ (f j).1 (f j).2)) atTop (𝓝 0) := by
    have := phillips_diag (fun j => blockContent (μ (f j).1) hE g)
      (fun j S => (hg _).trans (hB _ _))
      fun S => squeeze_zero_norm (fun j => hg _) <| by
        simpa using ((h0 (⋃ j ∈ S, ((f j).2 : Set ℕ))).comp hn.tendsto_atTop).norm
    refine this.congr fun j => ?_
    change g (μ (f j).1 (⋃ i ∈ ({j} : Set ℕ), ((f i).2 : Set ℕ))) = _
    simp
  have hsum := (key Complex.reLm Complex.abs_re_le_norm).abs.add
    (key Complex.imLm Complex.abs_im_le_norm).abs
  obtain ⟨j, hj⟩ := (hsum.eventually_lt_const
    (show |(0 : ℝ)| + |0| < ε / 8 by simpa using by positivity)).exists
  exact (((hP j).trans (Complex.norm_le_abs_re_add_abs_im _)).trans_lt hj).false

end TauCeti
