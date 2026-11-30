/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rolle's theorem for finitely many zeros

Rolle's theorem places a zero of `f'` strictly between any two zeros of a function `f : ℝ → ℝ`
continuous between them. Applied to consecutive points of a finite set `Z` of zeros of `f`, it
gives a set of `#Z - 1` zeros of `f'` separating the points of `Z`
(`TauCeti.exists_finset_deriv_eq_zero`).
Iterating along a sequence of functions, each the derivative of the previous one, a finite set of
zeros of `f` has at most `k` more points than some finite set of zeros of the `k`-th function
(`TauCeti.exists_card_le_card_add_of_hasDerivAt`).

This is how one counts the real zeros of a function by repeatedly differentiating it, as in the
zero estimate for real exponential polynomials `∑ pₖ(x) exp(γₖ x)`.

Counting zeros with multiplicity, where a zero of `g` of multiplicity `μ` at `z` means that the
derivatives of `g` of order `k < μ` vanish at `z`, Rolle's theorem lowers the total multiplicity by
one with each derivative. So if `g` has zeros in `[a, b]` of total multiplicity `N + 1`, its `N`-th
derivative within `[a, b]` vanishes somewhere in `[a, b]`
(`TauCeti.exists_iteratedDerivWithin_eq_zero`). This is the step behind the error formula of
Hermite interpolation, where values and derivatives are prescribed at each node.

## Main results

* `TauCeti.exists_finset_deriv_eq_zero`: a nonempty finite set `Z` of zeros of `f`, continuous on
  `[min Z, max Z]`, is separated by a set of `#Z - 1` zeros of `deriv f`.
* `TauCeti.exists_card_le_card_add_of_hasDerivAt`: if `F (n + 1)` is the derivative of `F n` for
  `n < k`, a finite set `Z` of zeros of `F 0` gives a finite set `Z'` of zeros of `F k` with
  `#Z ≤ #Z' + k`.
* `TauCeti.disjoint_of_card_lt_of_forall_lt`: a finite set `Z'` with fewer points than `Z` that
  meets every open gap between two points of `Z` misses `Z`.
* `TauCeti.exists_iteratedDerivWithin_eq_zero_of_continuousOn`,
  `TauCeti.exists_iteratedDerivWithin_eq_zero`: **Rolle's theorem with multiplicities.** If `g`
  has zeros at distinct points of `[a, b]` with multiplicities adding up to `N + 1`, then its
  `N`-th derivative within `[a, b]` vanishes at some point of `[a, b]`.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 4, §4.4, Exercise 4.5.
-/

public section

open Finset

namespace TauCeti

/-- **Rolle's theorem for finitely many zeros.** If a function `f : ℝ → ℝ`, continuous between
the smallest and largest points of a nonempty finite set `Z`, vanishes on `Z`, then `deriv f`
vanishes on a finite set `Z'` with one point fewer that separates the points of `Z`: every point of
`Z'` lies strictly between two points of `Z`, and strictly between any two points of `Z` lies a
point of `Z'`. -/
theorem exists_finset_deriv_eq_zero {f : ℝ → ℝ} {Z : Finset ℝ} (hZ : Z.Nonempty)
    (hf : ContinuousOn f (Set.Icc (Z.min' hZ) (Z.max' hZ))) (hfZ : ∀ x ∈ Z, f x = 0) :
    ∃ Z' : Finset ℝ, #Z' + 1 = #Z ∧ (∀ z ∈ Z', deriv f z = 0) ∧
      (∀ z ∈ Z', ∃ x ∈ Z, ∃ y ∈ Z, x < z ∧ z < y) ∧
      ∀ x ∈ Z, ∀ y ∈ Z, x < y → ∃ z ∈ Z', x < z ∧ z < y := by
  induction Z using Finset.induction_on_max with
  | empty => exact absurd hZ Finset.not_nonempty_empty
  | insert m Z hm ih =>
    have hmZ : m ∉ Z := fun h ↦ lt_irrefl m (hm m h)
    rcases Z.eq_empty_or_nonempty with rfl | hZ₀
    · refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simp only [insert_empty, mem_singleton]
      rintro x rfl y rfl h
      exact absurd h (lt_irrefl _)
    have hm₀Z := Z.max'_mem hZ₀
    obtain ⟨Z', hcard, hderiv, hbetween, hsep⟩ := ih hZ₀
      (hf.mono (Set.Icc_subset_Icc (min'_le _ _ (mem_insert_of_mem (Z.min'_mem hZ₀)))
        (le_max' _ _ (mem_insert_of_mem hm₀Z))))
      fun x hx ↦ hfZ x (mem_insert_of_mem hx)
    -- A zero `c` of `deriv f` between the largest point `m₀` of `Z` and the new point `m`.
    obtain ⟨c, ⟨hc₀, hc⟩, hdc⟩ := exists_deriv_eq_zero (hm _ hm₀Z)
      (hf.mono (Set.Icc_subset_Icc (min'_le _ _ (mem_insert_of_mem hm₀Z))
        (le_max' _ _ (mem_insert_self m Z))))
      ((hfZ _ (mem_insert_of_mem hm₀Z)).trans (hfZ m (mem_insert_self m Z)).symm)
    have hcZ' : c ∉ Z' := fun hc' ↦ by
      obtain ⟨-, -, y, hy, -, hcy⟩ := hbetween c hc'
      exact lt_asymm hc₀ (hcy.trans_le (Z.le_max' y hy))
    refine ⟨insert c Z', ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hcZ', card_insert_of_notMem hmZ, hcard]
    · simpa [hdc] using hderiv
    · simp only [mem_insert, forall_eq_or_imp]
      refine ⟨⟨_, Or.inr hm₀Z, m, Or.inl rfl, hc₀, hc⟩, fun z hz ↦ ?_⟩
      obtain ⟨x, hx, y, hy, hxz, hzy⟩ := hbetween z hz
      exact ⟨x, Or.inr hx, y, Or.inr hy, hxz, hzy⟩
    · simp only [mem_insert]
      rintro x (rfl | hx) y (rfl | hy) hxy
      · exact absurd hxy (lt_irrefl _)
      · exact absurd (hm y hy) (lt_asymm hxy)
      · exact ⟨c, Or.inl rfl, (Z.le_max' x hx).trans_lt hc₀, hc⟩
      · obtain ⟨z, hz, hxz, hzy⟩ := hsep x hx y hy hxy
        exact ⟨z, Or.inr hz, hxz, hzy⟩

/-- **Iterated Rolle's theorem.** Let `F (n + 1)` be the derivative of `F n` for every `n < k`.
Then every finite set `Z` of zeros of `F 0` has at most `k` more points than some finite set of
zeros of `F k`. -/
theorem exists_card_le_card_add_of_hasDerivAt {F : ℕ → ℝ → ℝ} {k : ℕ}
    (hF : ∀ n < k, ∀ x, HasDerivAt (F n) (F (n + 1) x) x) {Z : Finset ℝ}
    (hZ : ∀ x ∈ Z, F 0 x = 0) :
    ∃ Z' : Finset ℝ, (∀ x ∈ Z', F k x = 0) ∧ #Z ≤ #Z' + k := by
  induction k with
  | zero => exact ⟨Z, hZ, le_rfl⟩
  | succ k ih =>
    obtain ⟨Z', hZ', hcard⟩ := ih fun n hn ↦ hF n (hn.trans k.lt_succ_self)
    rcases Z'.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp only [card_empty, zero_add] at hcard; omega⟩
    have hk := hF k k.lt_succ_self
    obtain ⟨Z'', hcard', hderiv, -, -⟩ := exists_finset_deriv_eq_zero hne
      (fun x _ ↦ (hk x).continuousAt.continuousWithinAt) hZ'
    refine ⟨Z'', fun x hx ↦ (hk x).deriv ▸ hderiv x hx, ?_⟩
    omega

/-- If every open gap between two points of a finite set `Z` in a linear order contains a point
of `Z'`, and `Z'` has fewer points than `Z`, then `Z'` is disjoint from `Z`: the points of `Z'`
then fill the `#Z - 1` gaps between consecutive points of `Z`, one in each. -/
theorem disjoint_of_card_lt_of_forall_lt {α : Type*} [LinearOrder α] {Z Z' : Finset α}
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x < y → ∃ z ∈ Z', x < z ∧ z < y) (hcard : #Z' < #Z) :
    Disjoint Z' Z := by
  classical
  have hZ : Z.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hcard)
  set m := Z.max' hZ
  -- Each point `x` of `Z` below `m` is followed by a point `g x` of `Z'` below every larger
  -- point of `Z`.
  have hnext : ∀ x ∈ Z.erase m, ∃ z ∈ Z', x < z ∧ ∀ y ∈ Z, x < y → z < y := by
    intro x hx
    obtain ⟨hxm, hxZ⟩ := mem_erase.mp hx
    have hne : {y ∈ Z | x < y}.Nonempty :=
      ⟨m, mem_filter.mpr ⟨Z.max'_mem hZ, (Z.le_max' x hxZ).lt_of_ne hxm⟩⟩
    obtain ⟨hyZ, hxy⟩ := mem_filter.mp ({y ∈ Z | x < y}.min'_mem hne)
    obtain ⟨z, hz, hxz, hzy⟩ := hsep x hxZ _ hyZ hxy
    exact ⟨z, hz, hxz, fun y hy hxy' ↦ hzy.trans_le (min'_le _ _ (mem_filter.mpr ⟨hy, hxy'⟩))⟩
  choose! g hgZ' hxg hgy using hnext
  -- So `g` embeds `Z.erase m` into `Z' \ Z`, which is therefore all of `Z'`.
  have hmaps : Set.MapsTo g (Z.erase m) (Z' \ Z : Finset α) := fun x hx ↦
    mem_coe.mpr <| mem_sdiff.mpr ⟨hgZ' x hx, fun hgZ ↦ lt_irrefl _ (hgy x hx _ hgZ (hxg x hx))⟩
  have hinj : Set.InjOn g (Z.erase m) := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((hgy x hx y (mem_of_mem_erase hy) h).trans (hxg y hy)).ne hxy
    · exact ((hgy y hy x (mem_of_mem_erase hx) h).trans (hxg x hx)).ne hxy.symm
  have hle := card_le_card_of_injOn g hmaps hinj
  rw [card_erase_of_mem (Z.max'_mem hZ)] at hle
  rw [← Finset.sdiff_eq_self_iff_disjoint]
  exact eq_of_subset_of_card_le sdiff_subset (by omega)

/-- One derivative of Rolle's theorem with multiplicities: if the `k`-th derivative of `g` within
`[a, b]` is continuous on `[a, b]` and `g` has zeros at the points of `Z ⊆ [a, b]` of positive
multiplicities `μ` for its derivatives from order `k` on, with total `T + 1`, then `g` has zeros
in `[a, b]` of total multiplicity `T` for its derivatives from order `k + 1` on. -/
private theorem exists_zeros_iteratedDerivWithin_succ {a b : ℝ} {g : ℝ → ℝ} {k T : ℕ}
    (hc : ContinuousOn (iteratedDerivWithin k g (Set.Icc a b)) (Set.Icc a b)) {Z : Finset ℝ}
    {μ : ℝ → ℕ} (hZ : ∀ x ∈ Z, x ∈ Set.Icc a b) (hμ : ∀ x ∈ Z, 0 < μ x)
    (hsum : ∑ x ∈ Z, μ x = T + 1)
    (hzero : ∀ x ∈ Z, ∀ j < μ x, iteratedDerivWithin (k + j) g (Set.Icc a b) x = 0) :
    ∃ (Z' : Finset ℝ) (μ' : ℝ → ℕ), (∀ x ∈ Z', x ∈ Set.Icc a b) ∧ (∀ x ∈ Z', 0 < μ' x) ∧
      ∑ x ∈ Z', μ' x = T ∧
      ∀ x ∈ Z', ∀ j < μ' x, iteratedDerivWithin (k + 1 + j) g (Set.Icc a b) x = 0 := by
  classical
  have hne : Z.Nonempty := nonempty_of_sum_ne_zero (by rw [hsum]; exact T.succ_ne_zero)
  -- Rolle's theorem places the zeros `Z₁` of the next derivative in the gaps of `Z`.
  obtain ⟨Z₁, hcard, hderiv, hbetween, hsep⟩ := exists_finset_deriv_eq_zero hne
    (hc.mono (Set.Icc_subset_Icc (hZ _ (Z.min'_mem hne)).1 (hZ _ (Z.max'_mem hne)).2))
    fun x hx ↦ by simpa using hzero x hx 0 (hμ x hx)
  have hdisj : Disjoint Z₁ Z := disjoint_of_card_lt_of_forall_lt hsep (by omega)
  have hZ₁ (x) (hx : x ∈ Z₁) : x ∈ Set.Ioo a b := by
    obtain ⟨y, hy, y', hy', hyx, hxy'⟩ := hbetween x hx
    exact ⟨(hZ y hy).1.trans_lt hyx, hxy'.trans_le (hZ y' hy').2⟩
  have hnotZ₁ (x) (hx : x ∈ Z) : x ∉ Z₁ := fun h ↦ disjoint_left.mp hdisj h hx
  -- The new zeros: those of `Z₁`, simple, and those of `Z` with their multiplicity lowered.
  refine ⟨Z₁ ∪ {x ∈ Z | 1 < μ x}, fun x ↦ if x ∈ Z₁ then 1 else μ x - 1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact Set.Ioo_subset_Icc_self (hZ₁ x hx)
    · exact hZ x (mem_filter.mp hx).1
  · intro x hx
    dsimp only
    split_ifs with h
    · exact one_pos
    · have := (mem_filter.mp ((mem_union.mp hx).resolve_left h)).2
      omega
  · dsimp only
    rw [sum_union (hdisj.mono_right (filter_subset _ _))]
    have h₁ : ∑ x ∈ Z₁, (if x ∈ Z₁ then 1 else μ x - 1) = #Z₁ := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun x hx ↦ by simp [hx]
    have h₂ : ∑ x ∈ {x ∈ Z | 1 < μ x}, (if x ∈ Z₁ then 1 else μ x - 1) =
        ∑ x ∈ Z, (μ x - 1) := by
      rw [← sum_filter_of_ne (s := Z) (p := fun x ↦ 1 < μ x) fun x _ h ↦ by omega]
      exact sum_congr rfl fun x hx ↦ by simp [hnotZ₁ x (mem_filter.mp hx).1]
    have h₃ : ∑ x ∈ Z, (μ x - 1) + #Z = T + 1 := by
      rw [← hsum, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hμ x hx)
    omega
  · intro x hx j hj
    dsimp only at hj
    split_ifs at hj with h
    · obtain rfl : j = 0 := by omega
      rw [add_zero, iteratedDerivWithin_succ,
        derivWithin_of_mem_nhds (Icc_mem_nhds (hZ₁ x h).1 (hZ₁ x h).2)]
      exact hderiv x h
    · rw [show k + 1 + j = k + (j + 1) by omega]
      exact hzero x (mem_filter.mp ((mem_union.mp hx).resolve_left h)).1 _ (by omega)

/-- **Rolle's theorem with multiplicities.** Let the derivatives within `[a, b]` of a function
`g : ℝ → ℝ` of order `k < N` be continuous on `[a, b]`, and let `g` have zeros at distinct points
`z i` of `[a, b]` of multiplicities `μ i`: the derivatives within `[a, b]` of order `k < μ i` vanish
at `z i`. If the multiplicities add up to `N + 1`, then the `N`-th derivative of `g` within
`[a, b]` vanishes at some point of `[a, b]`. -/
theorem exists_iteratedDerivWithin_eq_zero_of_continuousOn {a b : ℝ} {N : ℕ} {g : ℝ → ℝ}
    (hg : ∀ k < N, ContinuousOn (iteratedDerivWithin k g (Set.Icc a b)) (Set.Icc a b)) {ι : Type*}
    {s : Finset ι} {z : ι → ℝ} (hz : Set.InjOn z s) (hzab : ∀ i ∈ s, z i ∈ Set.Icc a b) (μ : ι → ℕ)
    (hμ : ∑ i ∈ s, μ i = N + 1)
    (hzero : ∀ i ∈ s, ∀ k < μ i, iteratedDerivWithin k g (Set.Icc a b) (z i) = 0) :
    ∃ ξ ∈ Set.Icc a b, iteratedDerivWithin N g (Set.Icc a b) ξ = 0 := by
  classical
  -- Index the zeros by their points, keeping those of positive multiplicity, and lower the total
  -- multiplicity by one with each derivative.
  set ν : ℝ → ℕ := fun x ↦ ∑ i ∈ s with z i = x, μ i
  have hν (i) (hi : i ∈ s) : ν (z i) = μ i :=
    sum_eq_single_of_mem i (mem_filter.mpr ⟨hi, rfl⟩) fun j hj hji ↦
      absurd (hz (mem_filter.mp hj).1 hi (mem_filter.mp hj).2) hji
  have key (k : ℕ) (hk : k ≤ N) : ∃ (Z : Finset ℝ) (ν' : ℝ → ℕ), (∀ x ∈ Z, x ∈ Set.Icc a b) ∧
      (∀ x ∈ Z, 0 < ν' x) ∧ ∑ x ∈ Z, ν' x = N - k + 1 ∧
      ∀ x ∈ Z, ∀ j < ν' x, iteratedDerivWithin (k + j) g (Set.Icc a b) x = 0 := by
    induction k with
    | zero =>
      refine ⟨{x ∈ s.image z | 0 < ν x}, ν, ?_, fun x hx ↦ (mem_filter.mp hx).2, ?_, ?_⟩
      · simp only [mem_filter, Finset.mem_image]
        rintro _ ⟨⟨i, hi, rfl⟩, -⟩
        exact hzab i hi
      · rw [sum_filter_of_ne fun _ _ h ↦ Nat.pos_of_ne_zero h,
          sum_fiberwise_of_maps_to fun i hi ↦ mem_image_of_mem z hi, hμ, Nat.sub_zero]
      · simp only [mem_filter, Finset.mem_image, zero_add]
        rintro _ ⟨⟨i, hi, rfl⟩, -⟩ j hj
        exact hzero i hi j (hν i hi ▸ hj)
    | succ k ih =>
      obtain ⟨Z, ν', hZ, hpos, hsum, hzero'⟩ := ih (by omega)
      exact exists_zeros_iteratedDerivWithin_succ (hg k (by omega)) hZ hpos
        (hsum.trans (by omega)) hzero'
  obtain ⟨Z, ν', hZ, hpos, hsum, hzero'⟩ := key N le_rfl
  obtain ⟨x, hx⟩ : Z.Nonempty := nonempty_of_sum_ne_zero (by rw [hsum]; omega)
  exact ⟨x, hZ x hx, by simpa using hzero' x hx 0 (hpos x hx)⟩

/-- **Rolle's theorem with multiplicities.** Let `g : ℝ → ℝ` be `N` times continuously
differentiable on `[a, b]`, with zeros at distinct points `z i` of `[a, b]` of multiplicities `μ i`:
the derivatives within `[a, b]` of order `k < μ i` vanish at `z i`. If the multiplicities add up to
`N + 1`, then the `N`-th derivative of `g` within `[a, b]` vanishes at some point of `[a, b]`. -/
theorem exists_iteratedDerivWithin_eq_zero {a b : ℝ} {N : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ N g (Set.Icc a b)) {ι : Type*} {s : Finset ι} {z : ι → ℝ}
    (hz : Set.InjOn z s) (hzab : ∀ i ∈ s, z i ∈ Set.Icc a b) (μ : ι → ℕ)
    (hμ : ∑ i ∈ s, μ i = N + 1)
    (hzero : ∀ i ∈ s, ∀ k < μ i, iteratedDerivWithin k g (Set.Icc a b) (z i) = 0) :
    ∃ ξ ∈ Set.Icc a b, iteratedDerivWithin N g (Set.Icc a b) ξ = 0 := by
  refine exists_iteratedDerivWithin_eq_zero_of_continuousOn (fun k hk ↦ ?_) hz hzab μ hμ hzero
  rcases lt_or_ge a b with hab | hba
  · exact hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hk.le) (uniqueDiffOn_Icc hab)
  · exact (Set.subsingleton_Icc_of_ge hba).continuousOn _

end TauCeti
