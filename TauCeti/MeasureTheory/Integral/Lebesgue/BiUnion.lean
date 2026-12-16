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
enclosing interval, and the integrals over the consecutive dyadic intervals `(ε / 2ᵏ⁺¹, ε / 2ᵏ]`
add up to the integral over their union.

The same subadditivity bounds an integral by a weighted countable cover. Let `(S i)` be a countable
family of sets with weights `w i`, and suppose almost every point `x` of a set `s` lies in some
`S i` with `f x · ρ (S i) ≤ w i`. The integral of `f` over the points of `S i` where that bound
holds is at most `w i` (`TauCeti.setLIntegral_le_of_measure_le_of_forall_mul_le`), whether or not
`S i` is null, and these points cover almost all of `s`, so `∫_s f dρ ≤ ∑ᵢ w i`. No measurability
of `f`, `s` or the `S i` is needed.

## Main statements

* `TauCeti.lintegral_biUnion_finset_le`: `∫_{⋃ b ∈ s, t b} f ≤ ∑ b ∈ s, ∫_{t b} f`.
* `TauCeti.setLIntegral_le_tsum_of_ae_exists_mul_measure_le`: the bound `∫_s f dρ ≤ ∑ᵢ w i` by a
  weighted countable cover.
* `TauCeti.sum_lintegral_Ioc_div_pow`: `∑_{k < K} ∫_{(ε / 2ᵏ⁺¹, ε / 2ᵏ]} g = ∫_{(ε / 2ᴷ, ε]} g`.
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

/-- The Lebesgue integrals over the consecutive dyadic intervals `(ε / 2ᵏ⁺¹, ε / 2ᵏ]`, `k < K`,
add up to the integral over `(ε / 2ᴷ, ε]`. -/
theorem sum_lintegral_Ioc_div_pow (g : ℝ → ℝ≥0∞) {μ : Measure ℝ} {ε : ℝ} (K : ℕ) :
    ∑ k ∈ Finset.range K, ∫⁻ x in Ioc (ε / 2 ^ (k + 1)) (ε / 2 ^ k), g x ∂μ =
      ∫⁻ x in Ioc (ε / 2 ^ K) ε, g x ∂μ := by
  rcases lt_or_ge ε 0 with hε | hε
  · -- For `ε < 0` every interval is empty.
    have h (k : ℕ) : ε / 2 ^ k ≤ ε / 2 ^ (k + 1) := by
      rw [pow_succ, ← div_div]
      linarith [div_neg_of_neg_of_pos hε (pow_pos two_pos k)]
    have hK : ε ≤ ε / 2 ^ K := by
      rw [le_div_iff₀ (pow_pos two_pos K)]
      nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := K)]
    simp [Ioc_eq_empty_of_le hK, fun k ↦ Ioc_eq_empty_of_le (h k)]
  induction K with
  | zero => simp
  | succ K ih =>
    have h₁ : ε / 2 ^ (K + 1) ≤ ε / 2 ^ K :=
      div_le_div_of_nonneg_left hε (by positivity) (pow_le_pow_right₀ one_le_two K.le_succ)
    have h₂ : ε / 2 ^ K ≤ ε := div_le_self hε (one_le_pow₀ one_le_two)
    rw [Finset.sum_range_succ, ih, ← Ioc_union_Ioc_eq_Ioc h₁ h₂,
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
