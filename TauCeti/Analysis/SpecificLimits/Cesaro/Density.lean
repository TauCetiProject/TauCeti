/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Density
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card

/-!
# Natural density and discrete Cesàro characterizations

A subset `J : Set ℕ` has *natural density* `d : ℝ` (`TauCeti.HasNaturalDensity J d`) when it has
relative density `d` in `Set.univ` for the identity height
`ArithmeticFamily.ofNat (id : ℕ → ℕ)`. Equivalently (`TauCeti.hasNaturalDensity_iff`), the
proportion `#(J ∩ range N) / N` converges to `d` as `N → ∞`.

For a bounded sequence `a : ℕ → ℝ` with `0 ≤ a n ≤ C`, the Koopman–von Neumann lemma
(`TauCeti.tendsto_cesaro_iff_exists_hasNaturalDensity_one`) characterizes Cesàro convergence
`N⁻¹ ∑_{n < N} a n → 0` by the existence of a set `J` of natural density `1` along which
`a n → 0` (`Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0)`), and equivalently by Cesàro convergence of the squares
`N⁻¹ ∑_{n < N} (a n)² → 0` (`TauCeti.tendsto_cesaro_iff_tendsto_cesaro_sq`).

## Main definitions

* `TauCeti.HasNaturalDensity`: natural density of a subset of `ℕ`, specializing
  `ArithmeticFamily.HasDensity`.

## Main results

* `TauCeti.hasNaturalDensity_iff`, `TauCeti.hasNaturalDensity_iff_tendsto_cesaro`: the discrete
  `Finset.range N` and Cesàro characterizations of natural density on `ℕ`.
* `TauCeti.HasNaturalDensity.neBot_inf_principal`: sets of positive natural density are cofinally
  frequent (`(atTop ⊓ 𝓟 J).NeBot`).
* `TauCeti.cesaro_const`, `TauCeti.tendsto_cesaro_const`: Cesàro means of constant sequences.
* `TauCeti.tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub`: Cesàro limit of a product when one factor
  converges to a constant in Cesàro mean of absolute differences and the other is bounded with a
  Cesàro limit.
* `TauCeti.tendsto_cesaro_iff_tendsto_cesaro_sq`: equivalence between `N⁻¹ ∑_{n < N} a n → 0` and
  `N⁻¹ ∑_{n < N} (a n)² → 0` for bounded nonnegative sequences.
* `TauCeti.tendsto_cesaro_iff_exists_hasNaturalDensity_one`: the Koopman–von Neumann lemma for
  bounded nonnegative sequences, and its centered form
  `TauCeti.tendsto_cesaro_abs_sub_iff_exists_hasNaturalDensity_one`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Theorem 3.2 (2 ⇔ 4), p. 91.
* P. Walters, *An Introduction to Ergodic Theory*, Springer GTM 79, 1982, Theorem 1.20.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-! ### Natural density -/

/-- A subset `J : Set ℕ` has *natural density* `d` if it has relative density `d` in `Set.univ`
with respect to `ArithmeticFamily.ofNat (id : ℕ → ℕ)`. -/
abbrev HasNaturalDensity (J : Set ℕ) (d : ℝ) : Prop :=
  (ArithmeticFamily.ofNat (id : ℕ → ℕ)).HasDensity J Set.univ d

open Classical in
/-- Natural density on `ℕ` is equivalent to convergence of the `Finset.range N` proportion. -/
theorem hasNaturalDensity_iff (J : Set ℕ) (d : ℝ) :
    HasNaturalDensity J d ↔
      Tendsto (fun N : ℕ ↦ ((Finset.range N).filter (· ∈ J)).card / (N : ℝ)) atTop (𝓝 d) := by
  rw [HasNaturalDensity, ArithmeticFamily.hasDensity_iff_tendsto_ratioLT]
  have hratio : ∀ X : ℝ, (ArithmeticFamily.ofNat (id : ℕ → ℕ)).ratioLT J Set.univ X =
      ((Finset.range ⌈X⌉₊).filter (· ∈ J)).card / (⌈X⌉₊ : ℝ) := fun X ↦ by
    have hcount (S : Set ℕ) : (ArithmeticFamily.ofNat (id : ℕ → ℕ)).countLT S X =
        ((Finset.range ⌈X⌉₊).filter (· ∈ S)).card := by
      rw [ArithmeticFamily.countLT_eq_ncard, ← Set.ncard_coe_finset]
      congr 1
      ext n
      simp only [Set.mem_ofPred_eq, ArithmeticFamily.height_ofNat, id_eq, Nat.lt_ceil,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact and_comm
    rw [ArithmeticFamily.ratioLT_apply, hcount (J ∩ Set.univ), Set.inter_univ, hcount Set.univ]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_range]
  rw [funext hratio]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_nat_ceil_atTop⟩
  simpa only [Function.comp_def, Nat.ceil_natCast] using h.comp tendsto_natCast_atTop_atTop

open Classical in
/-- Natural density expressed as a Cesàro mean of the indicator of `J`. -/
theorem hasNaturalDensity_iff_tendsto_cesaro (J : Set ℕ) (d : ℝ) :
    HasNaturalDensity J d ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, if n ∈ J then (1 : ℝ) else 0)
        atTop (𝓝 d) := by
  simp only [hasNaturalDensity_iff, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, div_eq_inv_mul]

/-- A set of positive natural density meets every tail `{n | M ≤ n}` (so `atTop ⊓ 𝓟 J` is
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

/-! ### Discrete Cesàro means -/

/-- For `N ≥ 1`, the Cesàro mean of a constant `c` is `c`. -/
theorem cesaro_const (c : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, c = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- The Cesàro means of a constant sequence converge to that constant. -/
theorem tendsto_cesaro_const (c : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, c) atTop (𝓝 c) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun _ hN ↦ (cesaro_const c hN).symm⟩)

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
  refine Tendsto.add ((tendsto_zero_iff_abs_tendsto_zero _).mpr ?_) (hβ.const_mul α)
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
    (by simpa only [mul_zero] using hα.const_mul C)
  dsimp only [Function.comp_def]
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
tend to `0`. -/
theorem tendsto_cesaro_of_tendsto_cesaro_sq {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  -- By Cauchy–Schwarz, the squared Cesàro means tend to `0`.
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
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2 := by field_simp [hN0.ne']
  have hnonneg : ∀ N : ℕ, 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n := fun N ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ ↦ ha0 n)
  simpa only [Function.comp_def, Real.sqrt_sq (hnonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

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

private theorem hasNaturalDensity_superlevel_zero {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) (k : ℕ) :
    HasNaturalDensity {n | 1 / ((k : ℝ) + 1) ≤ a n} 0 := by
  classical
  rw [hasNaturalDensity_iff]
  refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
    (by simpa only [mul_zero] using h.const_mul ((k : ℝ) + 1))
  rw [div_eq_inv_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  by_cases hn : 1 / ((k : ℝ) + 1) ≤ a n
  · simp only [Set.mem_ofPred_eq, hn, ↓reduceIte, Nat.cast_one]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc
      (1 : ℝ) = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp [hpos.ne']
      _ ≤ ((k : ℝ) + 1) * a n := mul_le_mul_of_nonneg_left hn hpos.le
  · simp only [Set.mem_ofPred_eq, hn, ↓reduceIte, Nat.cast_zero]
    exact mul_nonneg (by positivity) (ha0 n)

open Classical in
private theorem exists_strictMono_threshold_of_hasNaturalDensity_zero {B : ℕ → Set ℕ}
    (hB : ∀ k : ℕ, HasNaturalDensity (B k) 0) :
    ∃ M : ℕ → ℕ, M 0 = 0 ∧ StrictMono M ∧
      ∀ {k : ℕ}, 0 < k → ∀ N ≥ M k,
        ((Finset.range N).filter (· ∈ B k)).card / (N : ℝ) < 1 / ((k : ℝ) + 1) := by
  have hN0 : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Finset.range N).filter (· ∈ B k)).card / (N : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦
    (Metric.tendsto_atTop.mp ((hasNaturalDensity_iff (B k) 0).mp (hB k))
      (1 / ((k : ℝ) + 1)) (by positivity)).imp fun N₀ hN₀ N hN ↦ by
        have := hN₀ N hN
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  choose N₀ hN₀ using hN0
  let M : ℕ → ℕ := Nat.rec 0 fun k mk ↦ max (mk + 1) (N₀ (k + 1))
  refine ⟨M, rfl, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _), ?_⟩
  rintro (_ | k) hk N hN
  · exact absurd hk (lt_irrefl 0)
  · exact hN₀ (k + 1) N ((le_max_right (M k + 1) (N₀ (k + 1))).trans hN)

private theorem nat_mem_Ico_of_strictMono {M : ℕ → ℕ} (hM0 : M 0 = 0) (hM : StrictMono M)
    (n : ℕ) : ∃ j : ℕ, n ∈ Set.Ico (M j) (M (j + 1)) := by
  classical
  have hex : ∃ k : ℕ, n < M (k + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM.id_le (n + 1))⟩
  set j := Nat.find hex
  refine ⟨j, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [hj, hM0]; exact Nat.zero_le n
  · have hmin : M (j.pred + 1) ≤ n := not_lt.mp (Nat.find_min hex (Nat.pred_lt hj.ne'))
    rwa [← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hj] at hmin

open Classical in
private theorem hasNaturalDensity_iUnion_block_zero {B : ℕ → Set ℕ} (hBmono : Monotone B)
    {M : ℕ → ℕ} (hM0 : M 0 = 0) (hMstrict : StrictMono M)
    (hMN : ∀ {k : ℕ}, 0 < k → ∀ N ≥ M k,
      ((Finset.range N).filter (· ∈ B k)).card / (N : ℝ) < 1 / ((k : ℝ) + 1)) :
    HasNaturalDensity (⋃ k : ℕ, B k ∩ Set.Ico (M k) (M (k + 1))) 0 := by
  let Bad : Set ℕ := ⋃ k : ℕ, B k ∩ Set.Ico (M k) (M (k + 1))
  rw [hasNaturalDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hε
  let K := max K₁ 1
  have hKpos : 0 < K := le_max_right K₁ 1
  have hKε : 1 / ((K : ℝ) + 1) < ε :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_left K₁ 1) 1)).trans_lt hK₁
  refine ⟨M K, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  obtain ⟨k, hklo, hkhi⟩ := nat_mem_Ico_of_strictMono hM0 hMstrict N
  have hKk : K ≤ k := by
    by_contra hlt
    exact absurd hN (not_le.mpr (lt_of_lt_of_le hkhi
      (hMstrict.monotone (Nat.succ_le_of_lt (not_le.mp hlt)))))
  have hsub : (Finset.range N).filter (· ∈ Bad) ⊆ (Finset.range N).filter (· ∈ B k) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn ⊢
    obtain ⟨hnN, hnBad⟩ := hn
    obtain ⟨j, hnj, hjlo, _⟩ := Set.mem_iUnion.mp hnBad
    have hjk : j ≤ k :=
      Nat.lt_succ_iff.mp (hMstrict.lt_iff_lt.mp (lt_of_le_of_lt hjlo (hnN.trans hkhi)))
    exact ⟨hnN, hBmono hjk hnj⟩
  have hcard : (((Finset.range N).filter (· ∈ Bad)).card : ℝ) / N ≤
      ((Finset.range N).filter (· ∈ B k)).card / N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
  have hkε : (1 : ℝ) / ((k : ℝ) + 1) < ε :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hKk 1)).trans_lt hKε
  exact hcard.trans_lt ((hMN (lt_of_lt_of_le hKpos hKk) N hklo).trans hkε)

/-- **Koopman–von Neumann lemma (forward direction).** For a nonnegative sequence `a : ℕ → ℝ`
whose Cesàro means tend to `0`, there exists a subset `J ⊆ ℕ` of natural density `1` along which
`a n → 0`. -/
theorem exists_hasNaturalDensity_one_tendsto_of_tendsto_cesaro {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) :
    ∃ J : Set ℕ, HasNaturalDensity J 1 ∧ Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0) := by
  -- Superlevel sets `B k = {n | 1 / (k + 1) ≤ a n}` are monotone in `k` and have density `0`.
  let B : ℕ → Set ℕ := fun k ↦ {n | 1 / ((k : ℝ) + 1) ≤ a n}
  have hBmono : Monotone B := fun j k hjk n hn ↦ by
    have hle : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hn
  obtain ⟨M, hM0, hMstrict, hMN⟩ := exists_strictMono_threshold_of_hasNaturalDensity_zero
    (hasNaturalDensity_superlevel_zero ha0 h)
  -- Excise `B k` on each block `[M k, M (k + 1))`.
  let Bad : Set ℕ := ⋃ k : ℕ, B k ∩ Set.Ico (M k) (M (k + 1))
  let J : Set ℕ := Badᶜ
  have hBad : HasNaturalDensity Bad 0 :=
    hasNaturalDensity_iUnion_block_zero hBmono hM0 hMstrict hMN
  have hJ : HasNaturalDensity J 1 := by
    simpa [J, Set.compl_eq_univ_sdiff] using hBad.sdiff Set.univ_nonempty
  refine ⟨J, hJ, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨M k, fun n hn hnJ ↦ ?_⟩
  obtain ⟨j, hjlo, hjhi⟩ := nat_mem_Ico_of_strictMono hM0 hMstrict n
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (hMstrict.lt_iff_lt.mp (lt_of_le_of_lt hn hjhi))
  have hnot : n ∉ B j := fun hnj ↦ hnJ (Set.mem_iUnion.mpr ⟨j, hnj, hjlo, hjhi⟩)
  rw [Set.mem_ofPred_eq, not_le] at hnot
  have hle : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkj 1
  have hjε : a n < ε :=
    hnot.trans_le ((one_div_le_one_div_of_le (by positivity) hle).trans hk.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)]
  exact hjε

open Classical in
private theorem cesaro_sum_le_of_eventually_lt {a : ℕ → ℝ} {C ε : ℝ} (hC0 : 0 ≤ C) (hε : 0 ≤ ε)
    (haC : ∀ n, a n ≤ C) {J : Set ℕ} {M : ℕ} (hM : ∀ n ≥ M, n ∈ J → a n < ε) (N : ℕ) :
    ∑ n ∈ Finset.range N, a n ≤
      (N : ℝ) * ε + (M : ℝ) * C + C * ((Finset.range N).filter (· ∈ Jᶜ)).card := by
  have hpt : ∀ n : ℕ, a n ≤ ε + ((if n < M then C else 0) + (if n ∈ Jᶜ then C else 0)) := by
    intro n
    have hJc : 0 ≤ if n ∈ Jᶜ then C else 0 := by split_ifs <;> first | exact hC0 | exact le_rfl
    by_cases hnM : n < M
    · simp only [hnM, ↓reduceIte]; linarith [haC n]
    · by_cases hnJ : n ∈ J
      · simp only [hnM, ↓reduceIte, Set.mem_compl_iff, hnJ, not_true_eq_false, add_zero]
        exact (hM n (not_lt.mp hnM) hnJ).le
      · simp only [hnM, ↓reduceIte, Set.mem_compl_iff, hnJ, not_false_eq_true, zero_add]
        linarith [haC n]
  calc
    ∑ n ∈ Finset.range N, a n
        ≤ ∑ n ∈ Finset.range N, (ε + ((if n < M then C else 0) + (if n ∈ Jᶜ then C else 0))) :=
          Finset.sum_le_sum fun n _ ↦ hpt n
    _ = (N : ℝ) * ε +
          ((∑ n ∈ Finset.range N, if n < M then C else 0) +
            ∑ n ∈ Finset.range N, if n ∈ Jᶜ then C else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ε + ((M : ℝ) * C + C * ((Finset.range N).filter (· ∈ Jᶜ)).card) := by
          gcongr
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ hC0
            norm_cast
            exact (Finset.card_le_card fun n hn ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp hn).2).trans_eq (Finset.card_range M)
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = (N : ℝ) * ε + (M : ℝ) * C + C * ((Finset.range N).filter (· ∈ Jᶜ)).card := by ring

/-- **Koopman–von Neumann lemma (backward direction).** For a bounded nonnegative sequence `a`,
if `a n → 0` along a set `J` of natural density `1`, then the Cesàro means of `a` tend to `0`. -/
theorem tendsto_cesaro_of_exists_hasNaturalDensity_one {a : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C) {J : Set ℕ} (hJ : HasNaturalDensity J 1)
    (haJ : Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  classical
  -- Decompose the average into three `< ε / 3` parts: tail on `J`, head `< M`, and `Jᶜ`.
  have hC0 : 0 ≤ C := (ha0 0).trans (haC 0)
  have hJc : HasNaturalDensity Jᶜ 0 := by
    simpa [Set.compl_eq_univ_sdiff] using hJ.sdiff Set.univ_nonempty
  rw [hasNaturalDensity_iff] at hJc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ≥ M, n ∈ J → a n < ε / 3 := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp
      (Metric.tendsto_nhds.mp haJ (ε / 3) (by positivity)))
    exact ⟨M, fun n hn hnJ ↦ by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)] using hM n hn hnJ⟩
  have hC1 : 0 < C + 1 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hJc (ε / (3 * (C + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds (x := (M : ℝ) * C).div_atTop tendsto_natCast_atTop_atTop) (ε / 3)
    (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hN))
  have hN₁' := hN₁ N ((le_max_left N₁ N₂).trans (le_of_max_le_left hN))
  have hN₂' := hN₂ N ((le_max_right N₁ N₂).trans (le_of_max_le_left hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₁' hN₂'
  have havg_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n :=
    mul_nonneg (inv_nonneg.mpr hN0.le) (Finset.sum_nonneg fun n _ ↦ ha0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nonneg]
  have hdiv : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ≤
      ε / 3 + (M : ℝ) * C / N + C * (((Finset.range N).filter (· ∈ Jᶜ)).card / N) :=
    (mul_le_mul_of_nonneg_left (cesaro_sum_le_of_eventually_lt hC0 (by positivity) haC hM N)
      (inv_nonneg.mpr hN0.le)).trans_eq (by field_simp [hN0.ne'])
  have hJc_term : C * (((Finset.range N).filter (· ∈ Jᶜ)).card / N) < ε / 3 := calc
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
