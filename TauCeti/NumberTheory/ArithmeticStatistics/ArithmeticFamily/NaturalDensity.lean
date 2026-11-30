/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Density
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card

/-!
# Natural density on `ℕ`

A subset `J : Set ℕ` has *natural density* `d : ℝ` (`TauCeti.HasNaturalDensity J d`) when it has
relative density `d` in `Set.univ` for the identity height `ArithmeticFamily.ofNat (id : ℕ → ℕ)`.
Equivalently (`TauCeti.hasNaturalDensity_iff`), the proportion `#(J ∩ range N) / N` converges to
`d` as `N → ∞`.

## Main definitions

* `TauCeti.HasNaturalDensity`: natural density of a subset of `ℕ`, specializing
  `ArithmeticFamily.HasDensity`.

## Main results

* `TauCeti.hasNaturalDensity_iff`, `TauCeti.hasNaturalDensity_iff_tendsto_cesaro`: the discrete
  `Finset.range N` and Cesàro characterizations of natural density on `ℕ`.
* `TauCeti.HasNaturalDensity.compl`: the complement of a set of natural density `d` has natural
  density `1 - d`.
* `TauCeti.HasNaturalDensity.neBot_inf_principal`: sets of nonzero natural density are cofinally
  frequent (`(atTop ⊓ 𝓟 J).NeBot`).
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- A subset `J : Set ℕ` has *natural density* `d` if it has relative density `d` in `Set.univ`
with respect to `ArithmeticFamily.ofNat (id : ℕ → ℕ)`. -/
abbrev HasNaturalDensity (J : Set ℕ) (d : ℝ) : Prop :=
  (ArithmeticFamily.ofNat (id : ℕ → ℕ)).HasDensity J Set.univ d

/-- Natural density on `ℕ` is equivalent to convergence of the `Finset.range N` proportion. -/
theorem hasNaturalDensity_iff (J : Set ℕ) [DecidablePred (· ∈ J)] (d : ℝ) :
    HasNaturalDensity J d ↔
      Tendsto (fun N : ℕ ↦ ((Finset.range N).filter (· ∈ J)).card / (N : ℝ)) atTop (𝓝 d) := by
  rw [HasNaturalDensity, ArithmeticFamily.hasDensity_iff_tendsto_ratioLT]
  have hratio : ∀ X : ℝ, (ArithmeticFamily.ofNat (id : ℕ → ℕ)).ratioLT J Set.univ X =
      ((Finset.range ⌈X⌉₊).filter (· ∈ J)).card / (⌈X⌉₊ : ℝ) := fun X ↦ by
    have hcount (S : Set ℕ) [DecidablePred (· ∈ S)] :
        (ArithmeticFamily.ofNat (id : ℕ → ℕ)).countLT S X =
          ((Finset.range ⌈X⌉₊).filter (· ∈ S)).card := by
      rw [ArithmeticFamily.countLT_eq_ncard, ← Set.ncard_coe_finset]
      congr 1
      ext n
      simp only [Set.mem_ofPred_eq, ArithmeticFamily.height_ofNat, id_eq, Nat.lt_ceil,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact and_comm
    rw [ArithmeticFamily.ratioLT_apply, Set.inter_univ, hcount J, hcount Set.univ]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_range]
  rw [funext hratio]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_nat_ceil_atTop⟩
  simpa only [Function.comp_def, Nat.ceil_natCast] using h.comp tendsto_natCast_atTop_atTop

/-- Natural density expressed as a Cesàro mean of the indicator of `J`. -/
theorem hasNaturalDensity_iff_tendsto_cesaro (J : Set ℕ) [DecidablePred (· ∈ J)] (d : ℝ) :
    HasNaturalDensity J d ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, if n ∈ J then (1 : ℝ) else 0)
        atTop (𝓝 d) := by
  simp only [hasNaturalDensity_iff, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, div_eq_inv_mul]

/-- The complement of a set of natural density `d` has natural density `1 - d`. -/
theorem HasNaturalDensity.compl {J : Set ℕ} {d : ℝ} (h : HasNaturalDensity J d) :
    HasNaturalDensity Jᶜ (1 - d) := by
  simpa only [Set.compl_eq_univ_sdiff] using h.sdiff Set.univ_nonempty

/-- A set of nonzero natural density meets every tail `{n | M ≤ n}` (so `atTop ⊓ 𝓟 J` is
nontrivial). -/
theorem HasNaturalDensity.neBot_inf_principal {J : Set ℕ} {d : ℝ}
    (h : HasNaturalDensity J d) (hd : d ≠ 0) : (atTop ⊓ 𝓟 J).NeBot := by
  have hinf : J.Infinite := fun hfin ↦
    hd (h.unique (ArithmeticFamily.hasDensity_zero_of_finite hfin Set.infinite_univ))
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨M, hM⟩ := mem_atTop_sets.mp hs
  obtain ⟨n, hnJ, hMn⟩ := hinf.exists_gt M
  exact ⟨n, hM n hMn.le, hnJ⟩

end TauCeti
