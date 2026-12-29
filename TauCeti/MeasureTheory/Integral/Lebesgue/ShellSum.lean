/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Integral.Lebesgue.Support

/-!
# Geometric and dyadic shell summation for Lebesgue integrals

When the support of a function `f : α → ℝ≥0∞` is covered by a countable family of shells `S i`
(`i : ℕ`) on which the restricted Lebesgue integral decays geometrically, the global integral is
bounded by the geometric series times the common envelope:

* `TauCeti.mul_lintegral_le_of_shells`: if `f.support ⊆ ⋃ i, S i` and
  `c * ∫⁻ x in S i, f x ∂μ ≤ r ^ i * B` for all `i : ℕ`, then
  `c * ∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B`.
* `TauCeti.lintegral_le_of_shells`: the `c = 1` case.
* `TauCeti.mul_lintegral_le_of_dyadic_shells`: the dyadic case `r = 2⁻¹`, giving
  `c * ∫⁻ x, f x ∂μ ≤ 2 * B`.
* `TauCeti.lintegral_le_of_dyadic_shells`: the `c = 1`, dyadic case `∫⁻ x, f x ∂μ ≤ 2 * B`.

The shells may also be cut out by the values of a function `F : α → ℝ≥0∞`: the sets where `F` lies
in the geometric intervals `(r ^ k, r ^ (k + 1)]`, `k : ℤ`, are pairwise disjoint for `r > 1`
(`TauCeti.pairwise_disjoint_preimage_Ioc_zpow`), and they carry the whole integral of a
function vanishing where `F` is `0` or `∞`
(`TauCeti.lintegral_le_tsum_setLIntegral_preimage_Ioc_zpow`).

## Provenance

Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean>, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`), file `src/New/Spanning/Frames/Shells.lean`,
declaration `New.Floors.Gauge.lintegral_le_of_shells`, abstracted from `PlaceData`/`Gauge` to an
arbitrary measure space `(α, μ)` and arbitrary geometric ratio `r : ℝ≥0∞`. The statements and
proofs of `TauCeti.mul_lintegral_le_of_shells`, `TauCeti.mul_lintegral_le_of_dyadic_shells` and
`TauCeti.lintegral_le_of_dyadic_shells` are adapted from Tau Ceti PR #47747 by weiwensangsang. The
geometric decomposition by the values of a function
(`TauCeti.pairwise_disjoint_preimage_Ioc_zpow`,
`TauCeti.lintegral_le_tsum_setLIntegral_preimage_Ioc_zpow`) is not from these sources.
-/

public section

namespace TauCeti

open MeasureTheory ENNReal

/-- If `f.support ⊆ ⋃ i, S i` and `c * ∫⁻ x in S i, f x ∂μ ≤ r ^ i * B` for every `i : ℕ`, then
`c * ∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B`. -/
theorem mul_lintegral_le_of_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {c r B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, c * ∫⁻ x in S i, f x ∂μ ≤ r ^ i * B) :
    c * ∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B := by
  calc c * ∫⁻ x, f x ∂μ
      = c * ∫⁻ x in ⋃ i, S i, f x ∂μ := by
        rw [setLIntegral_eq_of_support_subset h_cover]
    _ ≤ c * ∑' i : ℕ, ∫⁻ x in S i, f x ∂μ :=
        mul_le_mul_right (lintegral_iUnion_le S f) c
    _ = ∑' i : ℕ, c * ∫⁻ x in S i, f x ∂μ := (ENNReal.tsum_mul_left).symm
    _ ≤ ∑' i : ℕ, r ^ i * B := tsum_le_tsum h_shell
    _ = (∑' i : ℕ, r ^ i) * B := ENNReal.tsum_mul_right
    _ = (1 - r)⁻¹ * B := by rw [ENNReal.tsum_geometric]

/-- If `f.support ⊆ ⋃ i, S i` and `∫⁻ x in S i, f x ∂μ ≤ r ^ i * B` for every `i : ℕ`, then
`∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B`. -/
theorem lintegral_le_of_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {r B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, ∫⁻ x in S i, f x ∂μ ≤ r ^ i * B) :
    ∫⁻ x, f x ∂μ ≤ (1 - r)⁻¹ * B := by
  simpa using mul_lintegral_le_of_shells (c := 1) h_cover (by simpa using h_shell)

/-- Dyadic shell summation: if `f.support ⊆ ⋃ i, S i` and
`c * ∫⁻ x in S i, f x ∂μ ≤ (2 ^ i)⁻¹ * B` for every `i : ℕ`, then `c * ∫⁻ x, f x ∂μ ≤ 2 * B`. -/
theorem mul_lintegral_le_of_dyadic_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {c B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, c * ∫⁻ x in S i, f x ∂μ ≤ ((2 : ℝ≥0∞) ^ i)⁻¹ * B) :
    c * ∫⁻ x, f x ∂μ ≤ 2 * B := by
  have h_inv : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by rw [ENNReal.one_sub_inv_two, inv_inv]
  rw [← h_inv]
  refine mul_lintegral_le_of_shells h_cover fun i ↦ ?_
  simpa [ENNReal.inv_pow] using h_shell i

/-- Dyadic shell summation: if `f.support ⊆ ⋃ i, S i` and
`∫⁻ x in S i, f x ∂μ ≤ (2 ^ i)⁻¹ * B` for every `i : ℕ`, then `∫⁻ x, f x ∂μ ≤ 2 * B`. -/
theorem lintegral_le_of_dyadic_shells {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ℕ → Set α} {B : ℝ≥0∞} (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (h_shell : ∀ i : ℕ, ∫⁻ x in S i, f x ∂μ ≤ ((2 : ℝ≥0∞) ^ i)⁻¹ * B) :
    ∫⁻ x, f x ∂μ ≤ 2 * B := by
  simpa using mul_lintegral_le_of_dyadic_shells (c := 1) h_cover (by simpa using h_shell)

/-- The sets on which a function `F` lies in the geometric intervals `(r ^ k, r ^ (k + 1)]`, for
integers `k`, are pairwise disjoint. -/
theorem pairwise_disjoint_preimage_Ioc_zpow {α : Type*} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (F : α → ℝ≥0∞) :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      F ⁻¹' Set.Ioc (r ^ k) (r ^ (k + 1))) := fun _ _ hij ↦
  ((ENNReal.monotone_zpow hr).pairwise_disjoint_on_Ioc_succ hij).preimage F

/-- **Geometric decomposition of a lower integral by the values of `F`.**
If `1 < r` and `h` vanishes almost everywhere where `F` is `0` or `∞`, then its integral is at most
the sum of its integrals over the sets where `F` lies in the geometric intervals
`(r ^ k, r ^ (k + 1)]`, for integers `k`. -/
theorem lintegral_le_tsum_setLIntegral_preimage_Ioc_zpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F h : α → ℝ≥0∞} {r : ℝ≥0∞} (hr : 1 < r)
    (hh : ∀ᵐ x ∂μ, F x = 0 ∨ F x = ⊤ → h x = 0) :
    ∫⁻ x, h x ∂μ ≤ ∑' k : ℤ,
      ∫⁻ x in F ⁻¹' Set.Ioc (r ^ k) (r ^ (k + 1)), h x ∂μ := by
  rw [← setLIntegral_eq_lintegral_of_ae_compl_eq_zero
    (s := ⋃ k : ℤ, F ⁻¹' Set.Ioc (r ^ k) (r ^ (k + 1))) (f := h) (μ := μ) ?_]
  · exact lintegral_iUnion_le _ h
  filter_upwards [hh] with x hx hxU
  by_contra h0
  obtain ⟨n, hn⟩ := ENNReal.exists_mem_Ioc_zpow (fun h ↦ h0 (hx (.inl h)))
    (fun h ↦ h0 (hx (.inr h))) hr
  exact hxU (Set.mem_iUnion.2 ⟨n, hn⟩)

end TauCeti
