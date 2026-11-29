/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card

/-!
# Natural density and discrete Cesàro characterizations

A subset `J : Set ℕ` has *natural density* `d : ℝ` (`TauCeti.HasNaturalDensity J d`) when the
proportion `#(J ∩ range N) / N` converges to `d` as `N → ∞`.

For a bounded sequence `a : ℕ → ℝ` with `0 ≤ a n ≤ C`, the Koopman–von Neumann lemma
(`TauCeti.tendsto_cesaro_iff_exists_hasNaturalDensity_one`) characterizes Cesàro convergence
`N⁻¹ ∑_{n < N} a n → 0` by the existence of a set `J` of natural density `1` along which
`a n → 0` (`Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0)`), and equivalently by Cesàro convergence of the squares
`N⁻¹ ∑_{n < N} (a n)² → 0` (`TauCeti.tendsto_cesaro_iff_tendsto_cesaro_sq`).

## Main definitions

* `TauCeti.HasNaturalDensity`: natural density of a subset of `ℕ`.

## Main results

* `TauCeti.HasNaturalDensity.compl`, `TauCeti.HasNaturalDensity.inter_one`: Boolean operations on
  natural density; `TauCeti.HasNaturalDensity.neBot_inf_principal`: sets of positive density are
  cofinally frequent.
* `TauCeti.tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub`: Cesàro limit of a product when one factor
  converges to a constant in Cesàro mean of absolute differences and the other is bounded with a
  Cesàro limit.
* `TauCeti.tendsto_cesaro_iff_tendsto_cesaro_sq`: equivalence between `N⁻¹ ∑_{n < N} a n → 0` and
  `N⁻¹ ∑_{n < N} (a n)² → 0` for bounded nonnegative sequences.
* `TauCeti.tendsto_cesaro_iff_exists_hasNaturalDensity_one`: the Koopman–von Neumann lemma for
  bounded nonnegative sequences, and its centered form
  `TauCeti.tendsto_cesaro_abs_sub_iff_exists_hasNaturalDensity_one`.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-! ### Natural density -/

open Classical in
/-- A subset `J : Set ℕ` has *natural density* `d` if the proportion `#(J ∩ range N) / N` converges
to `d` as `N → ∞`. -/
def HasNaturalDensity (J : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((Finset.range N).filter (· ∈ J)).card / (N : ℝ)) atTop (𝓝 d)

open Classical in
/-- Unfolding `TauCeti.HasNaturalDensity`. -/
theorem hasNaturalDensity_iff (J : Set ℕ) (d : ℝ) :
    HasNaturalDensity J d ↔
      Tendsto (fun N : ℕ ↦ ((Finset.range N).filter (· ∈ J)).card / (N : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

open Classical in
/-- Natural density expressed as a Cesàro mean of the indicator of `J`. -/
theorem hasNaturalDensity_iff_tendsto_cesaro (J : Set ℕ) (d : ℝ) :
    HasNaturalDensity J d ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, if n ∈ J then (1 : ℝ) else 0)
        atTop (𝓝 d) := by
  simp only [HasNaturalDensity, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, div_eq_inv_mul]

/-- The natural density of a set is unique. -/
theorem HasNaturalDensity.unique {J : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasNaturalDensity J d₁) (h₂ : HasNaturalDensity J d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Natural density is nonnegative. -/
theorem HasNaturalDensity.nonneg {J : Set ℕ} {d : ℝ} (h : HasNaturalDensity J d) : 0 ≤ d :=
  ge_of_tendsto h (Eventually.of_forall fun _ ↦ by positivity)

/-- Natural density is at most `1`. -/
theorem HasNaturalDensity.le_one {J : Set ℕ} {d : ℝ} (h : HasNaturalDensity J d) : d ≤ 1 := by
  classical
  refine le_of_tendsto h (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_one hN0]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

/-- The empty set has natural density `0`. -/
@[simp]
theorem hasNaturalDensity_empty : HasNaturalDensity ∅ 0 := by
  simp [HasNaturalDensity]

/-- `Set.univ` has natural density `1`. -/
@[simp]
theorem hasNaturalDensity_univ : HasNaturalDensity Set.univ 1 := by
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) tendsto_const_nhds
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  simp [div_self hN0]

/-- The complement of a set of natural density `d` has natural density `1 - d`. -/
theorem HasNaturalDensity.compl {J : Set ℕ} {d : ℝ} (h : HasNaturalDensity J d) :
    HasNaturalDensity Jᶜ (1 - d) := by
  classical
  have hces := (hasNaturalDensity_iff_tendsto_cesaro J d).mp h
  rw [hasNaturalDensity_iff_tendsto_cesaro]
  have heq : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, if n ∈ Jᶜ then (1 : ℝ) else 0) =
        1 - (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, if n ∈ J then (1 : ℝ) else 0) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    have hsum : (∑ n ∈ Finset.range N, if n ∈ Jᶜ then (1 : ℝ) else 0) +
        (∑ n ∈ Finset.range N, if n ∈ J then (1 : ℝ) else 0) = N := by
      rw [← Finset.sum_add_distrib]
      trans ∑ _n ∈ Finset.range N, (1 : ℝ)
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n ∈ J <;> simp [hn]
      · simp
    field_simp [hN0]
    linarith
  refine (tendsto_const_nhds.sub hces).congr' ?_
  filter_upwards [heq] with N hN
  convert hN.symm

/-- A set whose complement has natural density `0` has natural density `1`. -/
theorem hasNaturalDensity_one_of_compl_zero {J : Set ℕ} (h : HasNaturalDensity Jᶜ 0) :
    HasNaturalDensity J 1 := by
  simpa using h.compl

/-- The intersection of two sets of natural density `1` has natural density `1`. -/
theorem HasNaturalDensity.inter_one {J₁ J₂ : Set ℕ}
    (h₁ : HasNaturalDensity J₁ 1) (h₂ : HasNaturalDensity J₂ 1) :
    HasNaturalDensity (J₁ ∩ J₂) 1 := by
  classical
  refine hasNaturalDensity_one_of_compl_zero ?_
  have hc₁ : HasNaturalDensity J₁ᶜ 0 := by simpa using h₁.compl
  have hc₂ : HasNaturalDensity J₂ᶜ 0 := by simpa using h₂.compl
  rw [hasNaturalDensity_iff_tendsto_cesaro] at hc₁ hc₂ ⊢
  refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
    (by simpa only [add_zero] using hc₁.add hc₂)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases hn₁ : n ∈ J₁ <;> by_cases hn₂ : n ∈ J₂ <;> simp [hn₁, hn₂]

/-- A set of positive natural density meets every tail `{n | M ≤ n}` (so `atTop ⊓ 𝓟 J` is
nontrivial). -/
theorem HasNaturalDensity.neBot_inf_principal {J : Set ℕ} {d : ℝ}
    (h : HasNaturalDensity J d) (hd : d ≠ 0) : (atTop ⊓ 𝓟 J).NeBot := by
  classical
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨M, hM⟩ := mem_atTop_sets.mp hs
  by_contra hdisj
  have hle : ∀ N : ℕ, ((Finset.range N).filter (· ∈ J)).card ≤ M := fun N ↦ by
    calc
      ((Finset.range N).filter (· ∈ J)).card
          ≤ (Finset.range M).card := by
            refine Finset.card_le_card fun n hn ↦ ?_
            rw [Finset.mem_filter, Finset.mem_range] at hn
            rw [Finset.mem_range]
            by_contra hge
            exact hdisj ⟨n, hM n (not_lt.mp hge), hn.2⟩
      _ = M := Finset.card_range M
  have hzero : HasNaturalDensity J 0 := by
    rw [hasNaturalDensity_iff]
    refine squeeze_zero (fun _ ↦ by positivity)
      (fun N ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle N)) (Nat.cast_nonneg _)) ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact hd (h.unique hzero)

/-! ### Discrete Cesàro means -/

/-- If `c₁` is Cesàro close to `α` in absolute value, `N⁻¹ ∑_{n < N} |c₁ n - α| → 0`, and
`c₂` is bounded with Cesàro limit `β`, then `c₁ * c₂` has Cesàro limit `α * β`. -/
theorem tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub {c₁ c₂ : ℕ → ℝ} {C α β : ℝ}
    (hc₂ : ∀ n, |c₂ n| ≤ C)
    (hα : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |c₁ n - α|) atTop (𝓝 0))
    (hβ : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₂ n) atTop (𝓝 β)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₁ n * c₂ n) atTop (𝓝 (α * β)) := by
  have hsplit : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₁ n * c₂ n =
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c₁ n - α) * c₂ n) +
        α * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₂ n) := fun N ↦ by
    have : ∑ n ∈ Finset.range N, c₁ n * c₂ n =
        (∑ n ∈ Finset.range N, (c₁ n - α) * c₂ n) + α * ∑ n ∈ Finset.range N, c₂ n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [this, mul_add]
    ring
  simp_rw [hsplit]
  rw [← zero_add (α * β)]
  refine Tendsto.add ?_ (hβ.const_mul α)
  have hlim : Tendsto (fun N : ℕ ↦ |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c₁ n - α) * c₂ n|)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
      (by simpa only [mul_zero] using hα.const_mul C)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc
      |∑ n ∈ Finset.range N, (c₁ n - α) * c₂ n|
          ≤ ∑ n ∈ Finset.range N, |(c₁ n - α) * c₂ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, C * |c₁ n - α| := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hc₂ n) (abs_nonneg _)
      _ = C * ∑ n ∈ Finset.range N, |c₁ n - α| := (Finset.mul_sum _ _ _).symm
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hlim ε hε
  exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq, sub_zero, abs_abs] using hN₀ N hN⟩

/-- For a bounded nonnegative sequence `a`, `N⁻¹ ∑_{n < N} a n → 0` implies
`N⁻¹ ∑_{n < N} (a n)² → 0`. -/
theorem tendsto_cesaro_sq_of_tendsto_cesaro {a : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun N ↦ ?_)
    (by simpa only [mul_zero] using h.const_mul C)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (haC n) (ha0 n)

/-- If the Cesàro means of `(a n)²` tend to `0`, then the Cesàro means of `a n` (for `a n ≥ 0`)
tend to `0`, by Cauchy–Schwarz. -/
theorem tendsto_cesaro_of_tendsto_cesaro_sq {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  have hsq : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ ?_) h
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := a)
      rw [Finset.card_range] at hcs
      rw [mul_pow, pow_two ((N : ℝ)⁻¹)]
      calc
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, a n) ^ 2
            ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ((N : ℝ) * ∑ n ∈ Finset.range N, a n ^ 2) := by
              gcongr
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2 := by
              field_simp [hN0.ne']
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ ↦ ha0 n)
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, ← abs_of_nonneg hnonneg,
    ← abs_of_pos hε]
  exact sq_lt_sq.mp (by simpa [sq_abs] using hlt)

/-- For a bounded nonnegative sequence `a`, Cesàro convergence of `a` to `0` is equivalent to
Cesàro convergence of `a²` to `0`. -/
theorem tendsto_cesaro_iff_tendsto_cesaro_sq {a : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0) :=
  ⟨tendsto_cesaro_sq_of_tendsto_cesaro ha0 haC, tendsto_cesaro_of_tendsto_cesaro_sq ha0⟩

/-- If `a : ℕ → ℝ` is nonnegative and `k ≥ 1`, then Cesàro convergence of `a` to `0` passes to
`n ↦ a (k * n)`. -/
theorem tendsto_cesaro_mul_nat_of_nonneg {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0))
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a (k * n)) atTop (𝓝 0) := by
  have hk_mul : Tendsto (fun N : ℕ ↦ (k : ℝ) * (((k * N : ℕ) : ℝ)⁻¹ *
      ∑ m ∈ Finset.range (k * N), a m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (h.comp (tendsto_id.const_mul_atTop' hk)).const_mul (k : ℝ)
  refine squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ ha0 _)) (fun N ↦ ?_) hk_mul
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsum : ∑ n ∈ Finset.range N, a (k * n) ≤ ∑ m ∈ Finset.range (k * N), a m := by
      rw [← Finset.sum_image (f := a) (g := (k * ·))
        (fun x _ y _ hxy ↦ Nat.mul_left_cancel hk hxy)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ ha0 m)
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      rw [Finset.mem_range] at hn ⊢
      exact Nat.mul_lt_mul_of_pos_left hn hk
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a (k * n)
          ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range (k * N), a m :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN0.le)
      _ = (k : ℝ) * (((k * N : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (k * N), a m) := by
            push_cast
            field_simp [hN0.ne', hk0.ne']

/-! ### Koopman–von Neumann lemma -/

/-- **Koopman–von Neumann lemma (forward direction).** For a nonnegative sequence `a : ℕ → ℝ`
whose Cesàro means tend to `0`, there exists a subset `J ⊆ ℕ` of natural density `1` along which
`a n → 0`. -/
theorem exists_hasNaturalDensity_one_tendsto_of_tendsto_cesaro {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) :
    ∃ J : Set ℕ, HasNaturalDensity J 1 ∧ Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0) := by
  classical
  -- Superlevel sets `B k = {n | 1 / (k + 1) ≤ a n}` are monotone in `k` and have density `0`.
  let B : ℕ → Set ℕ := fun k ↦ {n | 1 / ((k : ℝ) + 1) ≤ a n}
  have hBmono : Monotone B := fun j k hjk n hn ↦ by
    have hk : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le hk (by exact_mod_cast Nat.add_le_add_right hjk 1)
    exact hle.trans hn
  have hBdens : ∀ k : ℕ, HasNaturalDensity (B k) 0 := fun k ↦ by
    rw [hasNaturalDensity_iff]
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
      (by simpa only [mul_zero] using h.const_mul ((k : ℝ) + 1))
    rw [div_eq_inv_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    by_cases hn : n ∈ B k
    · simp only [hn, ↓reduceIte, Nat.cast_one]
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc
        (1 : ℝ) = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp [hpos.ne']
        _ ≤ ((k : ℝ) + 1) * a n := mul_le_mul_of_nonneg_left hn hpos.le
    · simp only [hn, ↓reduceIte, Nat.cast_zero]
      exact mul_nonneg (by positivity) (ha0 n)
  have hN0 : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Finset.range N).filter (· ∈ B k)).card / (N : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦
    (Metric.tendsto_atTop.mp (hBdens k) (1 / ((k : ℝ) + 1)) (by positivity)).imp fun N₀ hN₀ N hN ↦
      by
        have := hN₀ N hN
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  choose N₀ hN₀ using hN0
  -- Choose strictly increasing thresholds `M k` with `M 0 = 0` so that above `M k` the density
  -- of `B k` is below `1 / (k + 1)`.
  let M : ℕ → ℕ := Nat.rec 0 fun k mk ↦ max (mk + 1) (N₀ (k + 1))
  have hM0 : M 0 = 0 := rfl
  have hMsucc : ∀ k, M k < M (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hMstrict : StrictMono M := strictMono_nat_of_lt_succ hMsucc
  have hMN : ∀ {k : ℕ}, 0 < k → ∀ N ≥ M k,
      ((Finset.range N).filter (· ∈ B k)).card / (N : ℝ) < 1 / ((k : ℝ) + 1) := by
    rintro (_ | k) hk N hN
    · exact absurd hk (lt_irrefl 0)
    · exact hN₀ (k + 1) N ((le_max_right (M k + 1) (N₀ (k + 1))).trans hN)
  -- Excise `B k` on each block `[M k, M (k + 1))`.
  let Bad : Set ℕ := ⋃ k : ℕ, (B k ∩ Set.Ico (M k) (M (k + 1)))
  let J : Set ℕ := Badᶜ
  have hM_cov : ∀ n : ℕ, ∃ j : ℕ, n ∈ Set.Ico (M j) (M (j + 1)) := fun n ↦ by
    have hex : ∃ k : ℕ, n < M (k + 1) := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n)
      (hMstrict.id_le (n + 1))⟩
    set j := Nat.find hex
    refine ⟨j, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos j with hj | hj
    · rw [hj, hM0]; exact Nat.zero_le n
    · have hmin := not_lt.mp (Nat.find_min hex (Nat.pred_lt hj.ne'))
      change M (j.pred + 1) ≤ n at hmin
      rwa [Nat.pred_eq_sub_one, Nat.sub_add_cancel hj] at hmin
  refine ⟨J, hasNaturalDensity_one_of_compl_zero ?_, ?_⟩
  · -- Show `Bad` has natural density `0`.
    rw [compl_compl, hasNaturalDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hε
    let K := max K₁ 1
    have hKpos : 0 < K := le_max_right K₁ 1
    have hKε : 1 / ((K : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left K₁ 1) 1)).trans_lt hK₁
    refine ⟨M K, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    obtain ⟨k, hklo, hkhi⟩ := hM_cov N
    have hKk : K ≤ k := by
      by_contra hlt
      exact absurd hN (not_le.mpr (lt_of_lt_of_le hkhi
        (hMstrict.monotone (Nat.succ_le_of_lt (not_le.mp hlt)))))
    have hsub : (Finset.range N).filter (· ∈ Bad) ⊆ (Finset.range N).filter (· ∈ B k) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn ⊢
      obtain ⟨hnN, hnBad⟩ := hn
      rw [Set.mem_iUnion] at hnBad
      obtain ⟨j, hnj, hjlo, _⟩ := hnBad
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (hMstrict.lt_iff_lt.mp (lt_of_le_of_lt hjlo
        (hnN.trans hkhi)))
      exact ⟨hnN, hBmono hjk hnj⟩
    have hcard : (((Finset.range N).filter (· ∈ Bad)).card : ℝ) / N ≤
        ((Finset.range N).filter (· ∈ B k)).card / N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
    have hkε : (1 : ℝ) / ((k : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hKk 1)).trans_lt hKε
    exact hcard.trans_lt ((hMN (lt_of_lt_of_le hKpos hKk) N hklo).trans hkε)
  · -- Show `a n → 0` along `atTop ⊓ 𝓟 J`.
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨M k, fun n hn hnJ ↦ ?_⟩
    obtain ⟨j, hjlo, hjhi⟩ := hM_cov n
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (hMstrict.lt_iff_lt.mp (lt_of_le_of_lt hn hjhi))
    have hnot : n ∉ B j := fun hnj ↦
      hnJ (Set.mem_iUnion.mpr ⟨j, hnj, hjlo, hjhi⟩)
    rw [Set.mem_ofPred_eq, not_le] at hnot
    have hjε : a n < ε := hnot.trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hkj 1)).trans hk.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)]
    exact hjε

/-- **Koopman–von Neumann lemma (backward direction).** For a bounded nonnegative sequence `a`,
if `a n → 0` along a set `J` of natural density `1`, then the Cesàro means of `a` tend to `0`. -/
theorem tendsto_cesaro_of_exists_hasNaturalDensity_one {a : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C) {J : Set ℕ} (hJ : HasNaturalDensity J 1)
    (haJ : Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  classical
  have hC0 : 0 ≤ C := (ha0 0).trans (haC 0)
  have hJc : HasNaturalDensity Jᶜ 0 := by simpa using hJ.compl
  rw [hasNaturalDensity_iff] at hJc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ≥ M, n ∈ J → dist (a n) 0 < ε / 3 :=
    Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp
      (Metric.tendsto_nhds.mp haJ (ε / 3) (by positivity)))
  have hC1 : 0 < C + 1 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hJc (ε / (3 * (C + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds (x := (M : ℝ) * C).div_atTop tendsto_natCast_atTop_atTop) (ε / 3)
    (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hN)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hN₁' := hN₁ N ((le_max_left N₁ N₂).trans (le_of_max_le_left hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₁'
  have hN₂' := hN₂ N ((le_max_right N₁ N₂).trans (le_of_max_le_left hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₂'
  have havg_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n :=
    mul_nonneg (inv_nonneg.mpr hN0.le) (Finset.sum_nonneg fun n _ ↦ ha0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nonneg]
  have hpt : ∀ n : ℕ, a n ≤ ε / 3 +
      ((if n < M then C else 0) + (if n ∈ Jᶜ then C else 0)) := fun n ↦ by
    by_cases hnM : n < M
    · have := haC n
      have : 0 ≤ (if n ∈ Jᶜ then C else 0) := by split_ifs <;> linarith
      simp only [hnM, ↓reduceIte]
      linarith
    · by_cases hnJ : n ∈ J
      · have hdist := hM n (not_lt.mp hnM) hnJ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)] at hdist
        simp [hnM, Set.mem_compl_iff, hnJ, hdist.le]
      · have := haC n
        simp [hnM, Set.mem_compl_iff, hnJ]
        linarith
  have hsum : ∑ n ∈ Finset.range N, a n ≤
      (N : ℝ) * (ε / 3) + (M : ℝ) * C + C * ((Finset.range N).filter (· ∈ Jᶜ)).card := by
    calc
      ∑ n ∈ Finset.range N, a n
          ≤ ∑ n ∈ Finset.range N,
              (ε / 3 + ((if n < M then C else 0) + (if n ∈ Jᶜ then C else 0))) :=
            Finset.sum_le_sum fun n _ ↦ hpt n
      _ = (N : ℝ) * (ε / 3) +
            ((∑ n ∈ Finset.range N, if n < M then C else 0) +
              ∑ n ∈ Finset.range N, if n ∈ Jᶜ then C else 0) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (ε / 3) + ((M : ℝ) * C + C * ((Finset.range N).filter (· ∈ Jᶜ)).card) := by
            gcongr
            · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ hC0
              norm_cast
              exact ((Finset.card_le_card fun n hn ↦ by
                rw [Finset.mem_filter] at hn; exact Finset.mem_range.mpr hn.2).trans_eq
                  (Finset.card_range M))
            · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = (N : ℝ) * (ε / 3) + (M : ℝ) * C + C * ((Finset.range N).filter (· ∈ Jᶜ)).card := by ring
  have hdiv : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ≤
      ε / 3 + (M : ℝ) * C / N + C * (((Finset.range N).filter (· ∈ Jᶜ)).card / N) := by
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n
          ≤ (N : ℝ)⁻¹ *
              ((N : ℝ) * (ε / 3) + (M : ℝ) * C + C * ((Finset.range N).filter (· ∈ Jᶜ)).card) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN0.le)
      _ = ε / 3 + (M : ℝ) * C / N + C * (((Finset.range N).filter (· ∈ Jᶜ)).card / N) := by
            field_simp [hN0.ne']
  have hJc_term : C * (((Finset.range N).filter (· ∈ Jᶜ)).card / N) < ε / 3 := by
    calc
      C * (((Finset.range N).filter (· ∈ Jᶜ)).card / N)
          ≤ (C + 1) * (((Finset.range N).filter (· ∈ Jᶜ)).card / N) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (C + 1) * (ε / (3 * (C + 1))) := mul_lt_mul_of_pos_left (by convert hN₁') hC1
      _ = ε / 3 := by field_simp [hC1.ne']
  linarith

/-- **Koopman–von Neumann lemma.** A bounded nonnegative sequence `a : ℕ → ℝ` satisfies
`N⁻¹ ∑_{n < N} a n → 0` if and only if there exists a set `J ⊆ ℕ` of natural density `1` along
which `a n → 0`. -/
theorem tendsto_cesaro_iff_exists_hasNaturalDensity_one {a : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) ↔
      ∃ J : Set ℕ, HasNaturalDensity J 1 ∧ Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0) :=
  ⟨exists_hasNaturalDensity_one_tendsto_of_tendsto_cesaro ha0,
    fun ⟨_, hJ, haJ⟩ ↦ tendsto_cesaro_of_exists_hasNaturalDensity_one ha0 haC hJ haJ⟩

/-- **Centered Koopman–von Neumann lemma.** A bounded sequence `c : ℕ → ℝ` satisfies
`N⁻¹ ∑_{n < N} |c n - l| → 0` if and only if there exists a set `J ⊆ ℕ` of natural density `1`
along which `c n → l`. -/
theorem tendsto_cesaro_abs_sub_iff_exists_hasNaturalDensity_one {c : ℕ → ℝ} {C l : ℝ}
    (hc : ∀ n, |c n| ≤ C) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |c n - l|) atTop (𝓝 0) ↔
      ∃ J : Set ℕ, HasNaturalDensity J 1 ∧ Tendsto c (atTop ⊓ 𝓟 J) (𝓝 l) := by
  refine (tendsto_cesaro_iff_exists_hasNaturalDensity_one (a := fun n ↦ |c n - l|) (C := C + |l|)
    (fun _ ↦ abs_nonneg _) (fun n ↦ (abs_sub _ _).trans (by gcongr; exact hc n))).trans ?_
  refine exists_congr fun J ↦ and_congr_right fun _ ↦ ?_
  simpa only [← Real.dist_eq] using tendsto_iff_dist_tendsto_zero.symm

end TauCeti
