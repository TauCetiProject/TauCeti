/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Ordered

/-!
# Stopping-time cut for descending multiplicative convolutions

This file proves an abstract downward-induction bound for iterated descending convolutions
`TauCeti.descConv`. Suppose a quantity `Q l g` satisfies a one-step bound
`Q l g ≤ ∫⁻ σ, F l (σ * g) ∂μ l`, and that `F l y ≤ Q (l + 1) y` off a trigger set `S l`.
Iterating the one-step bound until a trigger set is hit controls `Q l g` by integrals over the
trigger sets. The data are submonoids `H j` of `G` decreasing for `j ≤ n`, s-finite measures `μ j`
supported on `H j` for `j < n`, measurable functions `F a`, and measurable trigger sets
`S : Fin n → Set G` with `τ * y ∈ S a → y ∈ S a` for `τ ∈ H (a + 1)`. Suppose that, for a
condition `R` on `G`, `Q n g = 0` whenever `R (σ * g)` fails for all `σ ∈ H n`. Then for `l ≤ n`
and any `g` such that every `σ ∈ H l` with `R (σ * g)` has `σ * g ∈ S a` for some `a ≥ l`,
`Q l g` is bounded by the sum over all `a ≥ l` of the `descConv μ l (a - l + 1)`-integrals of
`σ ↦ (S a).indicator (F a) (σ * g)`. The trigger sets may overlap; the bound is not a
decomposition. This is the shape of a bound on an iterated averaging operator over a descending
chain of subgroups, cut at the first level where the orbit point enters a region where a direct
estimate is available.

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

/-- **Stopping-time cut for descending convolutions.** Let `H : ℕ → Submonoid G` be antitone on
the indices `j ≤ n`, and for `j < n` let `μ j` be s-finite and supported almost everywhere on
`H j`. Let `S : Fin n → Set G` be measurable trigger sets such that `τ * y ∈ S a → y ∈ S a` for
`τ ∈ H (a.val + 1)`, and let `F : Fin n → G → ℝ≥0∞` be measurable with
`Q l.val g ≤ ∫⁻ σ, F l (σ * g) ∂μ l.val` and `y ∉ S l → F l y ≤ Q (l.val + 1) y`. Suppose
`Q n g = 0` whenever `R (σ * g)` fails for all `σ ∈ H n`. Then for `l ≤ n`, if every `σ ∈ H l`
with `R (σ * g)` has `σ * g ∈ S a` for some `a` with `l ≤ a`, `Q l g` is bounded by the sum over
`a ≥ l` of the `descConv μ l (a - l + 1)`-integrals of `σ ↦ (S a).indicator (F a) (σ * g)`. -/
theorem le_sum_lintegral_descConv_indicator {n : ℕ} (hμ_sf : ∀ j < n, SFinite (μ j))
    {H : ℕ → Submonoid G} (hH_anti : AntitoneOn H (Set.Iic n))
    (hμ_mem : ∀ j < n, ∀ᵐ σ : G ∂μ j, σ ∈ H j)
    {S : Fin n → Set G} (hS_meas : ∀ a, MeasurableSet (S a))
    (hS_inv : ∀ (a : Fin n), ∀ τ ∈ H (a.val + 1), ∀ y : G, τ * y ∈ S a → y ∈ S a)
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
    have := hμ_sf l (by omega)
    rw [Finset.sum_congr rfl fun a _ ↦ lintegral_descConv_succ l (a.val - l)
      (f := fun x ↦ (S a).indicator (F a) (x * g))
      (((hF_meas a).indicator (hS_meas a)).comp (measurable_mul_const g)).aemeasurable]
    simp only [mul_assoc]
    rw [← lintegral_finsetSum _ (f := fun a x ↦
        ∫⁻ τ : G, (S a).indicator (F a) (τ * (x * g)) ∂descConv μ (l + 1) (a.val - l))
        fun a _ ↦ (((hF_meas a).indicator (hS_meas a)).comp
          measurable_mul).lintegral_prod_left'.comp (measurable_mul_const g)]
    refine (hQ_le l' g).trans (lintegral_mono_ae ((hμ_mem l (by omega)).mono fun σ hσ ↦ ?_))
    by_cases h_first : σ * g ∈ S l'
    · refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (a := l') (by simp [l']))
      have hm : Measurable fun τ : G ↦ (S l').indicator (F l') (τ * (σ * g)) :=
        ((hF_meas l').indicator (hS_meas l')).comp (measurable_mul_const (σ * g))
      simp [l', lintegral_dirac' _ hm, Set.indicator_of_mem h_first]
    · have h_later : ∀ τ ∈ H (l + 1), R (τ * (σ * g)) →
          ∃ a : Fin n, l + 1 ≤ a.val ∧ τ * (σ * g) ∈ S a := by
        intro τ hτ hR
        have hτ' : τ ∈ H l :=
          hH_anti (Set.mem_Iic.2 hl) (Set.mem_Iic.2 (by omega)) (Nat.le_succ l) hτ
        obtain ⟨a, hla, haS⟩ := h_trig (τ * σ) (mul_mem hτ' hσ) (by rwa [mul_assoc])
        refine ⟨a, Nat.lt_of_le_of_ne hla fun h_eq ↦ h_first ?_, by rwa [← mul_assoc]⟩
        have ha_eq : a = l' := Fin.ext h_eq.symm
        rw [ha_eq, mul_assoc] at haS
        exact hS_inv l' τ hτ (σ * g) haS
      refine (hF_le l' (σ * g) h_first).trans ((ih (by omega) h_later (by omega)).trans ?_)
      refine (Finset.sum_le_sum_of_subset
        (Finset.monotone_filter_right _ fun _ _ h ↦ Nat.le_of_succ_le h)).trans'
        (Finset.sum_congr rfl fun a ha ↦ ?_).le
      have hla : l + 1 ≤ a.val := (Finset.mem_filter.mp ha).right
      rw [show a.val - (l + 1) + 1 = a.val - l by omega]

end DescConv

end TauCeti
