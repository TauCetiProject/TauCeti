/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Ordered
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Stopping-time cut for descending multiplicative convolutions

This file proves an abstract downward-induction bound for iterated descending convolutions
`TauCeti.descConv`: given a decreasing sequence of submonoids `H : ℕ → Submonoid G`, s-finite
measures `μ : ℕ → Measure G` supported on `H l`, and left-invariant measurable trigger sets
`S : Fin n → Set G`, a quantity `Q l g` bounded by the `μ l`-integral of `F l (σ * g)` splits at
the first active index `a ≥ l` into the sum of `descConv μ l (a - l + 1)`-integrals of
`(S a).indicator (F a)`.

* `TauCeti.lintegral_descConv_succ_mul`: splitting the first step `μ l` out of a descending
  convolution integral `∫⁻ σ, f (σ * g) ∂descConv μ l (k + 1)`.
* `TauCeti.measurable_lintegral_descConv_mul`: measurability of
  `σ ↦ ∫⁻ τ, f (τ * (σ * g)) ∂descConv μ l k`.
* `TauCeti.le_sum_lintegral_descConv_indicator`: the stopping-time cut inequality.

## Provenance

Adapted from `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus` in
`grh/src/New/Spanning/Frames/Gains.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), abstracted from `PlaceData`,
`floorGroup`, and `deepModulus` to arbitrary measurable monoids, antitone submonoids, and
`TauCeti.descConv`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

section DescConv

variable {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G] {μ : ℕ → Measure G}

/-- Measurability of `σ ↦ ∫⁻ τ, f (τ * (σ * g)) ∂descConv μ l k` for measurable `f`. -/
theorem measurable_lintegral_descConv_mul {f : G → ℝ≥0∞} (hf : Measurable f) (l k : ℕ) (g : G) :
    Measurable fun σ : G ↦ ∫⁻ τ : G, f (τ * (σ * g)) ∂descConv μ l k :=
  Measurable.lintegral_prod_right' (hf.comp
    (measurable_mul.comp (measurable_snd.prodMk (measurable_fst.mul_const g))))

variable [∀ l, SFinite (μ l)]

/-- Splitting the first step `μ l` out of a descending convolution integral of `σ ↦ f (σ * g)`. -/
theorem lintegral_descConv_succ_mul {f : G → ℝ≥0∞} (hf : Measurable f) (l k : ℕ) (g : G) :
    ∫⁻ σ : G, f (σ * g) ∂descConv μ l (k + 1) =
      ∫⁻ σ : G, ∫⁻ τ : G, f (τ * (σ * g)) ∂descConv μ (l + 1) k ∂μ l := by
  have hm : Measurable fun σ : G ↦ f (σ * g) := hf.comp (measurable_mul_const g)
  rw [descConv_succ, Measure.lintegral_mconv hm]
  refine (lintegral_lintegral_swap ?_).trans (lintegral_congr fun σ ↦ lintegral_congr fun τ ↦ ?_)
  · exact (hf.comp (measurable_mul.comp (measurable_mul.prodMk measurable_const))).aemeasurable
  · rw [mul_assoc]

/-- **Stopping-time cut for descending convolutions.** Let `H : ℕ → Submonoid G` be antitone with
`μ l` s-finite and supported almost everywhere on `H l`. Let `S : Fin n → Set G` be measurable
trigger sets such that `S a` is left-invariant under `H (a.val + 1)`, and let `F : Fin n → G → ℝ≥0∞`
be measurable with `Q l.val g ≤ ∫⁻ σ, F l (σ * g) ∂μ l.val` and
`y ∉ S l → F l y ≤ Q (l.val + 1) y`. If `Q n g = 0` whenever `R (σ * g)` fails for all `σ ∈ H n`,
and every `σ ∈ H l` with `R (σ * g)` triggers some `S a` with `l ≤ a`, then `Q l g` is bounded by
the sum over `a ≥ l` of the `descConv μ l (a - l + 1)`-integrals of `(S a).indicator (F a)`. -/
theorem le_sum_lintegral_descConv_indicator {n : ℕ} {H : ℕ → Submonoid G} (hH_anti : Antitone H)
    (hμ_mem : ∀ l, ∀ᵐ σ : G ∂μ l, σ ∈ H l) {S : Fin n → Set G} (hS_meas : ∀ a, MeasurableSet (S a))
    (hS_inv : ∀ (a : Fin n), ∀ τ ∈ H (a.val + 1), ∀ y : G, τ * y ∈ S a ↔ y ∈ S a)
    {F : Fin n → G → ℝ≥0∞} (hF_meas : ∀ a, Measurable (F a)) {Q : ℕ → G → ℝ≥0∞} {R : G → Prop}
    (hQ_end : ∀ g : G, (∀ σ ∈ H n, ¬ R (σ * g)) → Q n g = 0)
    (hQ_le : ∀ (l : Fin n) (g : G), Q l.val g ≤ ∫⁻ σ : G, F l (σ * g) ∂μ l.val)
    (hF_le : ∀ (l : Fin n) (y : G), y ∉ S l → F l y ≤ Q (l.val + 1) y)
    {l : ℕ} (hl : l ≤ n) {g : G}
    (h_trig : ∀ σ ∈ H l, R (σ * g) → ∃ a : Fin n, l ≤ a.val ∧ σ * g ∈ S a) :
    Q l g ≤ ∑ a : Fin n with l ≤ a.val,
      ∫⁻ σ : G, (S a).indicator (F a) (σ * g) ∂descConv μ l (a.val - l + 1) := by
  induction h_gap : n - l generalizing l g with
  | zero =>
    obtain rfl : l = n := by omega
    simp [hQ_end g fun σ hσ hR ↦ by obtain ⟨a, hla, -⟩ := h_trig σ hσ hR; omega]
  | succ i ih =>
    let l' : Fin n := ⟨l, by omega⟩
    rw [Finset.sum_congr rfl fun a _ ↦
          lintegral_descConv_succ_mul ((hF_meas a).indicator (hS_meas a)) l (a.val - l) g,
      ← lintegral_finsetSum _ fun a _ ↦
        measurable_lintegral_descConv_mul ((hF_meas a).indicator (hS_meas a)) (l + 1) (a.val - l) g]
    refine (hQ_le l' g).trans (lintegral_mono_ae ((hμ_mem l).mono fun σ hσ ↦ ?_))
    by_cases h_first : σ * g ∈ S l'
    · refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (a := l') (by simp [l']))
      have hm : Measurable fun τ : G ↦ (S l').indicator (F l') (τ * (σ * g)) :=
        ((hF_meas l').indicator (hS_meas l')).comp (measurable_mul_const (σ * g))
      simp [l', lintegral_dirac' _ hm, Set.indicator_of_mem h_first]
    · have h_later : ∀ τ ∈ H (l + 1), R (τ * (σ * g)) →
          ∃ a : Fin n, l + 1 ≤ a.val ∧ τ * (σ * g) ∈ S a := by
        intro τ hτ hR
        obtain ⟨a, hla, haS⟩ :=
          h_trig (τ * σ) (Submonoid.mul_mem _ (hH_anti (Nat.le_succ l) hτ) hσ) (by rwa [mul_assoc])
        refine ⟨a, Nat.lt_of_le_of_ne hla fun h_eq ↦ h_first ?_, by rwa [← mul_assoc]⟩
        have ha_eq : a = l' := Fin.ext h_eq.symm
        rw [ha_eq, mul_assoc] at haS
        exact (hS_inv l' τ hτ (σ * g)).mp haS
      refine (hF_le l' (σ * g) h_first).trans ((ih (by omega) h_later (by omega)).trans ?_)
      rw [Finset.sum_congr rfl fun a ha ↦ by
        have hla : l + 1 ≤ a.val := (Finset.mem_filter.mp ha).right
        have hlen : a.val - (l + 1) + 1 = a.val - l := by omega
        rw [hlen]]
      exact Finset.sum_le_sum_of_subset
        (Finset.monotone_filter_right _ fun _ _ h ↦ Nat.le_of_succ_le h)

end DescConv

end TauCeti
