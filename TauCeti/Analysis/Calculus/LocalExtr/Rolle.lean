/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Order.UpperLower
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Rolle's theorem on open sets and for finitely many zeros

Rolle's theorem places a zero of `f'` strictly between any two zeros of a function `f : ℝ → ℝ`
continuous between them. Applied to consecutive points of a finite set `Z` of zeros of `f`, it
gives a set of `#Z - 1` zeros of `f'` separating the points of `Z`
(`TauCeti.exists_finset_deriv_eq_zero`).
Iterating along a sequence of functions on an interval, each the derivative of the previous one, a
finite set of zeros of `f` has at most `k` more points than some finite set of zeros of the `k`-th
function (`TauCeti.exists_card_le_card_add_of_hasDerivAt`).

This is how one counts the real zeros of a function by repeatedly differentiating it, as in the
zero estimate for real exponential polynomials `∑ pₖ(x) exp(γₖ x)`.

Counting zeros with multiplicity, where a zero of `g` of multiplicity `μ` at `z` means that the
derivatives of `g` of order `k < μ` vanish at `z`, Rolle's theorem lowers the total multiplicity by
one with each derivative. So if `g` has zeros in an interval `t` of total multiplicity more than
`N`, its `N`-th derivative within `t` vanishes somewhere in `t`
(`TauCeti.exists_iteratedDerivWithin_eq_zero`). This is the step behind the error formula of
Hermite interpolation, where values and derivatives are prescribed at each node.

## Main results

* `TauCeti.exists_hasDerivAt_eq_zero_of_tendsto_cocompact`: Rolle's theorem on an open set,
  including a half-line, with the same limiting value at infinity as on the boundary.
* `TauCeti.exists_finset_deriv_eq_zero`: a nonempty finite set `Z` of zeros of `f`, continuous on
  `[min Z, max Z]`, is separated by a set of `#Z - 1` zeros of `deriv f`.
* `TauCeti.exists_card_le_card_add_of_hasDerivAt`: on an interval `t`, if `F 0` is continuous and
  `F (n + 1)` is the derivative of `F n` in the interior for `n < k`, a finite set `Z ⊆ t` of zeros
  of `F 0` gives a finite set `Z' ⊆ t` of zeros of `F k` with `#Z ≤ #Z' + k`.
* `TauCeti.exists_iteratedDerivWithin_eq_zero_of_continuousOn`,
  `TauCeti.exists_iteratedDerivWithin_eq_zero`: **Rolle's theorem with multiplicities.** If `g`
  has zeros at distinct points of an interval `t` with multiplicities adding up to more than `N`,
  then its `N`-th derivative within `t` vanishes at some point of `t`.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 4, §4.4, Exercise 4.5.
-/

public section

open Finset

namespace TauCeti

open Filter Set in
open scoped Topology in
/-- **Rolle's theorem on a possibly unbounded open set.** If a continuous function on the
closure takes the same value on the boundary and at infinity, its derivative vanishes
somewhere in the open set. -/
theorem exists_hasDerivAt_eq_zero_of_tendsto_cocompact {s : Set ℝ} {f f' : ℝ → ℝ} {c : ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) (hc : ContinuousOn f (closure s))
    (hb : ∀ x ∈ frontier s, f x = c) (hl : Tendsto f (cocompact ℝ ⊓ 𝓟 (closure s)) (𝓝 c))
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) : ∃ x ∈ s, f' x = 0 := by
  by_cases h : ∀ x ∈ s, f x = c
  · obtain ⟨x, hx⟩ := hne
    have he : f =ᶠ[𝓝 x] fun _ ↦ c := (hs.eventually_mem hx).mono h
    exact ⟨x, hx, (hd x hx).unique ((hasDerivAt_const x c).congr_of_eventuallyEq he)⟩
  push Not at h
  obtain ⟨z, hz, hzc⟩ := h
  -- The squared distance to the boundary value has a positive interior maximum.
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hzc)
  have ht : Tendsto (fun y ↦ (f y - c) ^ 2) (cocompact ℝ ⊓ 𝓟 (closure s)) (𝓝 0) := by
    simpa using (hl.sub_const c).pow 2
  obtain ⟨x, hx, hm⟩ := ((hc.sub continuousOn_const).pow 2).exists_isMaxOn'
    isClosed_closure (subset_closure hz) (ht.eventually (ge_mem_nhds hp))
  have hpos : 0 < (f x - c) ^ 2 := hp.trans_le (hm (subset_closure hz))
  have hxc : f x - c ≠ 0 := fun he ↦ by simp [he] at hpos
  have hxs : x ∈ s := by
    by_contra hn
    exact hxc (sub_eq_zero.mpr (hb x ⟨hx, fun hi ↦ hn (interior_subset hi)⟩))
  have hmax := hm.isLocalMax (mem_of_superset (hs.mem_nhds hxs) subset_closure)
  have he := hmax.hasDerivAt_eq_zero (((hd x hxs).sub_const c).pow 2)
  exact ⟨x, hxs, by simpa [hxc] using he⟩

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

/-- **Iterated Rolle's theorem.** Let `t` be an interval of `ℝ` (an order-connected set), let
`F 0` be continuous on `t`, and let `F (n + 1)` be the derivative of `F n` in the interior of `t`
for every `n < k`. Then every finite set `Z ⊆ t` of zeros of `F 0` has at most `k` more points than
some finite set `Z' ⊆ t` of zeros of `F k`. -/
theorem exists_card_le_card_add_of_hasDerivAt {t : Set ℝ} [t.OrdConnected] {F : ℕ → ℝ → ℝ}
    {k : ℕ} (hc : ContinuousOn (F 0) t)
    (hF : ∀ n < k, ∀ x ∈ interior t, HasDerivAt (F n) (F (n + 1) x) x) {Z : Finset ℝ}
    (hZt : ∀ x ∈ Z, x ∈ t) (hZ : ∀ x ∈ Z, F 0 x = 0) :
    ∃ Z' : Finset ℝ, (∀ x ∈ Z', x ∈ t) ∧ (∀ x ∈ Z', F k x = 0) ∧ #Z ≤ #Z' + k := by
  -- After the first derivative the zeros lie in the interior of `t`, where every `F n` with
  -- `n < k` is differentiable, hence continuous.
  suffices ∃ Z' : Finset ℝ, (∀ x ∈ Z', x ∈ t) ∧ (∀ x ∈ Z', F k x = 0) ∧ #Z ≤ #Z' + k ∧
      (k ≠ 0 → ∀ x ∈ Z', x ∈ interior t) by
    obtain ⟨Z', hZ't, hZ', hcard, -⟩ := this
    exact ⟨Z', hZ't, hZ', hcard⟩
  induction k with
  | zero => exact ⟨Z, hZt, hZ, le_rfl, absurd rfl⟩
  | succ k ih =>
    obtain ⟨Z', hZ't, hZ', hcard, hint⟩ := ih fun n hn ↦ hF n (hn.trans k.lt_succ_self)
    rcases Z'.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp only [card_empty, zero_add] at hcard ⊢; omega, by simp⟩
    have hcont : ContinuousOn (F k) (Set.Icc (Z'.min' hne) (Z'.max' hne)) := by
      rcases eq_or_ne k 0 with rfl | hk
      · exact hc.mono (Set.Icc_subset t (hZ't _ (Z'.min'_mem hne)) (hZ't _ (Z'.max'_mem hne)))
      · have := (‹t.OrdConnected›.interior).out (hint hk _ (Z'.min'_mem hne))
          (hint hk _ (Z'.max'_mem hne))
        exact fun x hx ↦ (hF k k.lt_succ_self x (this hx)).continuousAt.continuousWithinAt
    obtain ⟨Z'', hcard', hderiv, hbetween, -⟩ := exists_finset_deriv_eq_zero hne hcont hZ'
    have hZ'' (x) (hx : x ∈ Z'') : x ∈ interior t := by
      obtain ⟨y, hy, y', hy', hyx, hxy'⟩ := hbetween x hx
      exact mem_interior_iff_mem_nhds.mpr <|
        ‹t.OrdConnected›.mem_nhds (hZ't y hy) (hZ't y' hy') hyx hxy'
    refine ⟨Z'', fun x hx ↦ interior_subset (hZ'' x hx),
      fun x hx ↦ (hF k k.lt_succ_self x (hZ'' x hx)).deriv ▸ hderiv x hx, by omega, fun _ ↦ hZ''⟩

/-- One derivative of Rolle's theorem with multiplicities: if the `k`-th derivative of `g` within
an order-connected set `t` is continuous on `t` and `g` has zeros at the points of `Z ⊆ t` of
multiplicities `μ` for its derivatives from order `k` on, with total `T + 1`, then `g` has zeros
in `t` of positive multiplicities with total `T` for its derivatives from order `k + 1` on. -/
private theorem exists_zeros_iteratedDerivWithin_succ {t : Set ℝ} [t.OrdConnected] {g : ℝ → ℝ}
    {k T : ℕ} (hc : ContinuousOn (iteratedDerivWithin k g t) t) {Z : Finset ℝ}
    {μ : ℝ → ℕ} (hZ : ∀ x ∈ Z, x ∈ t) (hsum : ∑ x ∈ Z, μ x = T + 1)
    (hzero : ∀ x ∈ Z, ∀ j < μ x, iteratedDerivWithin (k + j) g t x = 0) :
    ∃ (Z' : Finset ℝ) (μ' : ℝ → ℕ), (∀ x ∈ Z', x ∈ t) ∧ (∀ x ∈ Z', 0 < μ' x) ∧
      ∑ x ∈ Z', μ' x = T ∧
      ∀ x ∈ Z', ∀ j < μ' x, iteratedDerivWithin (k + 1 + j) g t x = 0 := by
  classical
  -- Points of multiplicity `0` carry no condition, so drop them.
  wlog hμ : ∀ x ∈ Z, 0 < μ x generalizing Z
  · refine this (Z := {x ∈ Z | 0 < μ x}) (fun x hx ↦ hZ x (mem_filter.mp hx).1) ?_
      (fun x hx ↦ hzero x (mem_filter.mp hx).1) fun x hx ↦ (mem_filter.mp hx).2
    rwa [sum_filter_of_ne fun _ _ h ↦ Nat.pos_of_ne_zero h]
  have hne : Z.Nonempty := nonempty_of_sum_ne_zero (by rw [hsum]; exact T.succ_ne_zero)
  -- Rolle's theorem places the zeros `Z₁` of the next derivative in the gaps of `Z`.
  obtain ⟨Z₁, hcard, hderiv, hbetween, hsep⟩ := exists_finset_deriv_eq_zero hne
    (hc.mono (Set.Icc_subset t (hZ _ (Z.min'_mem hne)) (hZ _ (Z.max'_mem hne))))
    fun x hx ↦ by simpa using hzero x hx 0 (hμ x hx)
  -- `Z₁` has fewer points than `Z` and meets every gap of `Z`, so it misses `Z`.
  have hdisj : Disjoint Z₁ Z := Finset.sdiff_eq_self_iff_disjoint.mp <|
    eq_of_subset_of_card_le sdiff_subset <| by
      have := card_le_sdiff_of_interleaved (s := Z) fun x hx y hy hxy _ ↦ hsep x hx y hy hxy
      omega
  have hZ₁ (x) (hx : x ∈ Z₁) : t ∈ nhds x := by
    obtain ⟨y, hy, y', hy', hyx, hxy'⟩ := hbetween x hx
    exact ‹t.OrdConnected›.mem_nhds (hZ y hy) (hZ y' hy') hyx hxy'
  have hnotZ₁ (x) (hx : x ∈ Z) : x ∉ Z₁ := fun h ↦ disjoint_left.mp hdisj h hx
  -- The new zeros: those of `Z₁`, simple, and those of `Z` with their multiplicity lowered.
  refine ⟨Z₁ ∪ {x ∈ Z | 1 < μ x}, fun x ↦ if x ∈ Z₁ then 1 else μ x - 1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_of_mem_nhds (hZ₁ x hx)
    · exact hZ x (mem_filter.mp hx).1
  · intro x hx
    dsimp only
    split_ifs with h
    · exact one_pos
    · exact Nat.sub_pos_of_lt (mem_filter.mp ((mem_union.mp hx).resolve_left h)).2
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
      rw [add_zero, iteratedDerivWithin_succ, derivWithin_of_mem_nhds (hZ₁ x h)]
      exact hderiv x h
    · rw [show k + 1 + j = k + (j + 1) by omega]
      exact hzero x (mem_filter.mp ((mem_union.mp hx).resolve_left h)).1 _ (by omega)

/-- **Rolle's theorem with multiplicities.** Let `t` be an interval of `ℝ` (an order-connected
set), let the derivatives within `t` of a function `g : ℝ → ℝ` of order `k < N` be continuous on
`t`, and let `g` have zeros at distinct points `z i` of `t` of multiplicities `μ i`: the derivatives
within `t` of order `k < μ i` vanish at `z i`. If the multiplicities add up to more than `N`, then
the `N`-th derivative of `g` within `t` vanishes at some point of `t`. -/
theorem exists_iteratedDerivWithin_eq_zero_of_continuousOn {t : Set ℝ} [t.OrdConnected] {N : ℕ}
    {g : ℝ → ℝ} (hg : ∀ k < N, ContinuousOn (iteratedDerivWithin k g t) t) {ι : Type*}
    {s : Finset ι} {z : ι → ℝ} (hz : Set.InjOn z s) (hzt : ∀ i ∈ s, z i ∈ t) (μ : ι → ℕ)
    (hμ : N < ∑ i ∈ s, μ i) (hzero : ∀ i ∈ s, ∀ k < μ i, iteratedDerivWithin k g t (z i) = 0) :
    ∃ ξ ∈ t, iteratedDerivWithin N g t ξ = 0 := by
  classical
  -- Index the zeros by their points, keeping those of positive multiplicity, and lower the total
  -- multiplicity by one with each derivative.
  set ν : ℝ → ℕ := fun x ↦ ∑ i ∈ s with z i = x, μ i
  have hν (i) (hi : i ∈ s) : ν (z i) = μ i :=
    sum_eq_single_of_mem i (mem_filter.mpr ⟨hi, rfl⟩) fun j hj hji ↦
      absurd (hz (mem_filter.mp hj).1 hi (mem_filter.mp hj).2) hji
  have key (k : ℕ) (hk : k ≤ N) : ∃ (Z : Finset ℝ) (ν' : ℝ → ℕ), (∀ x ∈ Z, x ∈ t) ∧
      (∀ x ∈ Z, 0 < ν' x) ∧ N - k < ∑ x ∈ Z, ν' x ∧
      ∀ x ∈ Z, ∀ j < ν' x, iteratedDerivWithin (k + j) g t x = 0 := by
    induction k with
    | zero =>
      refine ⟨{x ∈ s.image z | 0 < ν x}, ν, ?_, fun x hx ↦ (mem_filter.mp hx).2, ?_, ?_⟩
      · simp only [mem_filter, Finset.mem_image]
        rintro _ ⟨⟨i, hi, rfl⟩, -⟩
        exact hzt i hi
      · rwa [sum_filter_of_ne fun _ _ h ↦ Nat.pos_of_ne_zero h,
          sum_fiberwise_of_maps_to fun i hi ↦ mem_image_of_mem z hi, Nat.sub_zero]
      · simp only [mem_filter, Finset.mem_image, zero_add]
        rintro _ ⟨⟨i, hi, rfl⟩, -⟩ j hj
        exact hzero i hi j (hν i hi ▸ hj)
    | succ k ih =>
      obtain ⟨Z, ν', hZ, -, hsum, hzero'⟩ := ih (by omega)
      obtain ⟨Z₁, ν₁, hZ₁, hpos₁, hsum₁, hzero₁⟩ := exists_zeros_iteratedDerivWithin_succ
        (hg k (by omega)) hZ (Nat.sub_add_cancel (by omega)).symm hzero'
      exact ⟨Z₁, ν₁, hZ₁, hpos₁, by omega, hzero₁⟩
  obtain ⟨Z, ν', hZ, hpos, hsum, hzero'⟩ := key N le_rfl
  obtain ⟨x, hx⟩ : Z.Nonempty := nonempty_of_sum_ne_zero (f := ν') (by omega)
  exact ⟨x, hZ x hx, by simpa using hzero' x hx 0 (hpos x hx)⟩

/-- **Rolle's theorem with multiplicities.** Let `t` be an interval of `ℝ` (an order-connected
set), and let `g : ℝ → ℝ` be `N` times continuously differentiable on `t`, with zeros at distinct
points `z i` of `t` of multiplicities `μ i`: the derivatives within `t` of order `k < μ i` vanish at
`z i`. If the multiplicities add up to more than `N`, then the `N`-th derivative of `g` within `t`
vanishes at some point of `t`. -/
theorem exists_iteratedDerivWithin_eq_zero {t : Set ℝ} [t.OrdConnected] {N : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ N g t) {ι : Type*} {s : Finset ι} {z : ι → ℝ}
    (hz : Set.InjOn z s) (hzt : ∀ i ∈ s, z i ∈ t) (μ : ι → ℕ) (hμ : N < ∑ i ∈ s, μ i)
    (hzero : ∀ i ∈ s, ∀ k < μ i, iteratedDerivWithin k g t (z i) = 0) :
    ∃ ξ ∈ t, iteratedDerivWithin N g t ξ = 0 := by
  refine exists_iteratedDerivWithin_eq_zero_of_continuousOn (fun k hk ↦ ?_) hz hzt μ hμ hzero
  rcases t.subsingleton_or_nontrivial with ht | ⟨a, ha, b, hb, hab⟩
  · exact ht.continuousOn _
  · exact hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hk.le)
      (‹t.OrdConnected›.isPreconnected.uniqueDiffOn ha hb hab)

end TauCeti
