/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Lebesgue integrals over a union

The Lebesgue integral over the union of finitely many sets is at most the sum of the integrals over
the sets, without any disjointness or measurability assumption. This is the finite form of
`MeasureTheory.lintegral_iUnion_le`, and the subadditive counterpart of
`MeasureTheory.lintegral_biUnion_finset`. It is how a local estimate on finitely many open sets
covering a compact space becomes a global one. In the other direction, the sum of Lebesgue
integrals over disjoint right intervals at separated points is bounded by the integral over the
enclosing interval, and the integrals over the consecutive intervals `(a (k + 1), a k]` of an
antitone sequence add up to the integral over their union.

The same subadditivity bounds an integral by a weighted countable cover. Let `(S i)` be a countable
family of sets with weights `w i`, and suppose almost every point `x` of a set `s` lies in some
`S i` with `f x · ρ (S i) ≤ w i`. The integral of `f` over the points of `S i` where that bound
holds is at most `w i` (`TauCeti.setLIntegral_le_of_measure_le_of_forall_mul_le`), whether or not
`S i` is null, and these points cover almost all of `s`, so `∫_s f dρ ≤ ∑ᵢ w i`. No measurability
of `f`, `s` or the `S i` is needed.

Bounds on pieces also add up. If almost all of `s` is covered by countably many sets `A i ∩ C i`,
with the `A i` null-measurable and pairwise almost everywhere disjoint, then bounds of
`κ · μ (A i ∩ C i)` by the integrals of `g` over the `A i` add up to a bound of `κ · μ s` by the
integral of `g` over the union of the `A i`.

## Main statements

* `TauCeti.lintegral_biUnion_finset_le`: `∫_{⋃ b ∈ s, t b} f ≤ ∑ b ∈ s, ∫_{t b} f`.
* `TauCeti.setLIntegral_le_tsum_of_ae_exists_mul_measure_le`: the bound `∫_s f dρ ≤ ∑ᵢ w i` by a
  weighted countable cover.
* `TauCeti.mul_measure_le_setLIntegral_iUnion`: the bound `κ * μ s ≤ ∫_{⋃ i, A i} g` from the bounds
  `κ * μ (A i ∩ C i) ≤ ∫_{A i} g` on the pieces of a countable cover.
* `TauCeti.sum_lintegral_Ioc_of_antitone`: `∑_{k < K} ∫_{(a (k + 1), a k]} g = ∫_{(a K, a 0]} g`
  for an antitone sequence `a`.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Lebesgue integral over a finite union is at most the sum of the integrals over the sets. -/
theorem lintegral_biUnion_finset_le (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ a in ⋃ b ∈ s, t b, f a ∂μ ≤ ∑ b ∈ s, ∫⁻ a in t b, f a ∂μ := by
  rw [← iUnion_subtype (· ∈ s) fun b ↦ t b]
  refine (lintegral_iUnion_le _ _).trans_eq ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort s fun b ↦ ∫⁻ a in t b, f a ∂μ

/-- **Integrals over a weighted countable cover.** Let `(S i)` be a countable family of sets with
weights `w i`. If almost every `x ∈ s` lies in some `S i` with `f x · μ (S i) ≤ w i`, then
`∫_s f dμ ≤ ∑ᵢ w i`. -/
theorem setLIntegral_le_tsum_of_ae_exists_mul_measure_le {ι : Type*} [Countable ι] {s : Set α}
    {f : α → ℝ≥0∞} {S : ι → Set α} {w : ι → ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, x ∈ s → ∃ i, x ∈ S i ∧ f x * μ (S i) ≤ w i) :
    ∫⁻ x in s, f x ∂μ ≤ ∑' i, w i := by
  -- The points of `S i` where the bound holds cover almost all of `s`.
  let T (i : ι) : Set α := {x | x ∈ S i ∧ f x * μ (S i) ≤ w i}
  have h_cover : s ≤ᵐ[μ] ⋃ i, T i :=
    h.mono fun x hx hxs ↦ mem_iUnion.2 (hx hxs)
  calc ∫⁻ x in s, f x ∂μ
    _ ≤ ∫⁻ x in ⋃ i, T i, f x ∂μ := lintegral_mono_set' h_cover
    _ ≤ ∑' i, ∫⁻ x in T i, f x ∂μ := lintegral_iUnion_le T f
    _ ≤ ∑' i, w i := tsum_le_tsum fun i ↦
        setLIntegral_le_of_measure_le_of_forall_mul_le (measure_mono fun _ hx ↦ hx.1)
          fun _ hx ↦ hx.2

/-- If almost all of `s` is covered by countably many sets `A i ∩ C i`, with the `A i`
null-measurable and pairwise a.e. disjoint, then bounds for `κ * μ (A i ∩ C i)` by the integrals of
`g` over the `A i` add up to a bound for `κ * μ s` by the integral of `g` over the union of the
`A i`. No measurability of `s`, `g` or the `C i` is needed. -/
theorem mul_measure_le_setLIntegral_iUnion {ι : Type*} [Countable ι] {κ : ℝ≥0∞} {g : α → ℝ≥0∞}
    {A C : ι → Set α} {s : Set α} (hA : ∀ i, NullMeasurableSet (A i) μ)
    (hd : Pairwise (Function.onFun (AEDisjoint μ) A))
    (hs : ∀ᵐ x ∂μ, x ∈ s → ∃ i, x ∈ A i ∧ x ∈ C i)
    (h : ∀ i, κ * μ (A i ∩ C i) ≤ ∫⁻ x in A i, g x ∂μ) :
    κ * μ s ≤ ∫⁻ x in ⋃ i, A i, g x ∂μ :=
  calc κ * μ s ≤ κ * ∑' i, μ (A i ∩ C i) := by
        gcongr
        exact (measure_mono_ae (hs.mono fun x hx hxs ↦ mem_iUnion.2 (hx hxs))).trans
          (measure_iUnion_le _)
    _ = ∑' i, κ * μ (A i ∩ C i) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i, ∫⁻ x in A i, g x ∂μ := tsum_le_tsum h
    _ = ∫⁻ x in ⋃ i, A i, g x ∂μ := (lintegral_iUnion₀ hA hd g).symm

/-- The Lebesgue integrals over the consecutive intervals `(a (k + 1), a k]`, `k < K`, of an
antitone sequence `a` add up to the integral over `(a K, a 0]`. -/
theorem sum_lintegral_Ioc_of_antitone [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    [OpensMeasurableSpace α] (g : α → ℝ≥0∞) {a : ℕ → α} (ha : Antitone a) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∫⁻ x in Ioc (a (k + 1)) (a k), g x ∂μ =
      ∫⁻ x in Ioc (a K) (a 0), g x ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, ← Ioc_union_Ioc_eq_Ioc (ha K.le_succ) (ha K.zero_le),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), add_comm]

end TauCeti

namespace Finset

open MeasureTheory
open scoped ENNReal

/-- The right intervals of width `δ` at separated points in `[a, b]` have total
nonnegative integral at most that of `[a, b + δ]`. -/
theorem sum_lintegral_Ioc_add_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b δ : ℝ} (hx : ∀ i ∈ s, x i ∈ Set.Icc a b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|) (g : ℝ → ℝ≥0∞) {μ : Measure ℝ} :
    ∑ i ∈ s, ∫⁻ t in Set.Ioc (x i) (x i + δ), g t ∂μ ≤ ∫⁻ t in Set.Icc a (b + δ), g t ∂μ := by
  have hd : (↑s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioc (x i) (x i + δ)) := by
    intro i hi j hj hij
    rcases le_abs.mp (hsep i hi j hj hij) with h | h
    · exact (Set.Ioc_disjoint_Ioc_of_le (by linarith)).symm
    · exact Set.Ioc_disjoint_Ioc_of_le (by linarith)
  rw [← lintegral_biUnion_finset hd (fun _ _ ↦ measurableSet_Ioc)]
  exact lintegral_mono_set (Set.iUnion₂_subset fun i hi ↦
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (hx i hi).1 (add_le_add_left (hx i hi).2 δ)))

end Finset
