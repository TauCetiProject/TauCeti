/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic

import Mathlib.Analysis.Analytic.Within
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Analysis.Normed.Field.AtInfinity

/-!
# Poincaré asymptotic expansions and scales

This file supplements `TauCeti.Analysis.Asymptotics.Expansion.Basic` with Poincaré asymptotic
scales and expansions at infinity and at finite points (NIST DLMF §2.1): uniqueness on unbounded
sets and accumulation points, DLMF 2.1.15 ratio-limit characterization, convergent series in
inverse powers, independent even and odd truncations, and convergent power series.

## Main results

* `Asymptotics.HasAsymptoticExpansion.isBigO_sub_even_add_odd`: keeping `N` even and `M` odd
  terms of an inverse-power expansion gives error `O(‖w‖^{-2N} + ‖w‖^{-(2M+1)})`.
* `Asymptotics.isAsymptoticScale_inv_pow_cobounded`,
  `Asymptotics.isAsymptoticScale_inv_pow_atTop`,
  `Asymptotics.isAsymptoticScale_sub_pow_nhdsWithin`: inverse-power and shifted-power scales.
* `Asymptotics.HasAsymptoticExpansion.unique_inv_pow_cobounded`,
  `Asymptotics.HasAsymptoticExpansion.unique_inv_pow_atTop`,
  `Asymptotics.HasAsymptoticExpansion.unique_sub_pow_nhdsWithin`: coefficient uniqueness for
  Poincaré scales.
* `Asymptotics.hasAsymptoticExpansion_inv_pow_iff_tendsto`: DLMF 2.1.15 characterization of
  Poincaré expansions at infinity.
* `Asymptotics.exists_norm_le_mul_pow_of_summable`, `Asymptotics.norm_sub_sum_le_of_hasSum`, and
  `Asymptotics.hasAsymptoticExpansion_of_hasSum`: coefficient and tail estimates for convergent
  inverse-power series, showing that a series `∑ (z ^ s)⁻¹ • a s` converging outside a ball is
  the Poincaré expansion of its sum along `Bornology.cobounded`.
* `HasFPowerSeriesWithinAt.hasAsymptoticExpansion`, `HasFPowerSeriesAt.hasAsymptoticExpansion`,
  `HasFPowerSeriesAt.hasAsymptoticExpansion_zero`: a convergent power series at `c` (within `s`,
  on a neighborhood, or at `0`) is the Poincaré expansion of its sum along `𝓝[s] c` (or `𝓝 c` or
  `𝓝 0`).

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.1, <https://dlmf.nist.gov/2.1>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 1.
-/

public section

open Filter Topology Finset Set

namespace Asymptotics

/-! ### Poincaré scales -/

section Scale

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The inverse-power scale `z ↦ (z ^ n)⁻¹` at infinity in a subset `X`. -/
theorem isAsymptoticScale_inv_pow_cobounded (X : Set 𝕜) :
    IsAsymptoticScale (Bornology.cobounded 𝕜 ⊓ 𝓟 X) (fun n z => (z ^ n)⁻¹) := by
  have hw : Tendsto (Inv.inv : 𝕜 → 𝕜) (Bornology.cobounded 𝕜 ⊓ 𝓟 X) (𝓝 0) :=
    (Filter.tendsto_inv₀_cobounded (α := 𝕜)).mono_left inf_le_left
  exact (isAsymptoticScale_pow hw).congr' fun n =>
    Eventually.of_forall fun z => by simp [inv_pow]

/-- The inverse-power scale `x ↦ (x ^ n)⁻¹` along `atTop` on `ℝ`. -/
theorem isAsymptoticScale_inv_pow_atTop :
    IsAsymptoticScale atTop (fun n (x : ℝ) => (x ^ n)⁻¹) := by
  have hw : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  exact (isAsymptoticScale_pow hw).congr' fun n =>
    Eventually.of_forall fun x => by simp [inv_pow]

/-- The power scale `z ↦ (z - c) ^ n` near a finite point `c` within a subset `X`
(DLMF 2.1.16). -/
theorem isAsymptoticScale_sub_pow_nhdsWithin (X : Set 𝕜) (c : 𝕜) :
    IsAsymptoticScale (𝓝[X] c) (fun n z => (z - c) ^ n) := by
  have hw : Tendsto (fun z : 𝕜 => z - c) (𝓝[X] c) (𝓝 0) := by
    have h : Tendsto (fun z : 𝕜 => z - c) (𝓝 c) (𝓝 0) := by
      simpa using (continuous_sub_right c).tendsto c
    exact h.mono_left nhdsWithin_le_nhds
  exact isAsymptoticScale_pow hw

end Scale

/-! ### Poincaré expansions -/

section Poincare

variable {𝕜 E : Type*}

/-- The absolute form of an expansion of `Q g` in the powers of `w⁻¹`: if `C P Q = 1`, then
`g = C P (∑_{k < N} c k w^{-k} + O(|w|^{-N}))`. -/
theorem HasAsymptoticExpansion.isBigO_sub_mul_sum {α : Type*} [NormedField 𝕜]
    {l : Filter α} {c : ℕ → 𝕜} {w g P Q : α → 𝕜} {C : 𝕜}
    (h : HasAsymptoticExpansion l (fun k z ↦ (w z ^ k)⁻¹) c (fun z ↦ Q z * g z))
    (hPQ : ∀ᶠ z in l, C * P z * Q z = 1) (N : ℕ) :
    (fun z ↦ g z - C * P z * ∑ k ∈ Finset.range N, c k / w z ^ k) =O[l]
      fun z ↦ ‖P z‖ / ‖w z‖ ^ N := by
  refine ((((isBigO_refl P l).const_mul_left C).mul (h.isBigO N)).norm_right).congr' ?_
    (.of_forall fun z ↦ by simp only [norm_mul, norm_inv, norm_pow, div_eq_mul_inv])
  filter_upwards [hPQ] with z hz
  simp only [smul_eq_mul, mul_comm _ (c _), ← div_eq_mul_inv]
  linear_combination g z * hz

/-- Uniqueness of Poincaré expansions at infinity on an unbounded subset `X`
(`(Bornology.cobounded 𝕜 ⊓ 𝓟 X).NeBot`). -/
theorem HasAsymptoticExpansion.unique_inv_pow_cobounded [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {X : Set 𝕜}
    [(Bornology.cobounded 𝕜 ⊓ 𝓟 X).NeBot] {a b : ℕ → E} {f : 𝕜 → E}
    (ha : HasAsymptoticExpansion (Bornology.cobounded 𝕜 ⊓ 𝓟 X) (fun n z => (z ^ n)⁻¹) a f)
    (hb : HasAsymptoticExpansion (Bornology.cobounded 𝕜 ⊓ 𝓟 X) (fun n z => (z ^ n)⁻¹) b f) :
    a = b :=
  ha.unique (isAsymptoticScale_inv_pow_cobounded X)
    (fun n =>
      ((TauCeti.eventually_inv_pow_ne_zero_cobounded 𝕜 n).filter_mono inf_le_left).frequently)
    hb

/-- Uniqueness of Poincaré expansions along `atTop` on `ℝ`. -/
theorem HasAsymptoticExpansion.unique_inv_pow_atTop [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ → E} {f : ℝ → E}
    (ha : HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x ^ n)⁻¹) a f)
    (hb : HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x ^ n)⁻¹) b f) :
    a = b := by
  refine ha.unique isAsymptoticScale_inv_pow_atTop (fun n => ?_) hb
  refine Filter.Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact inv_ne_zero (pow_ne_zero n hx.ne')

/-- Uniqueness of Poincaré expansions at an accumulation point `c` of `X`
(`(𝓝[X \ {c}] c).NeBot`, DLMF 2.1.16). -/
theorem HasAsymptoticExpansion.unique_sub_pow_nhdsWithin [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {X : Set 𝕜} {c : 𝕜}
    [hX : (𝓝[X \ {c}] c).NeBot] {a b : ℕ → E} {f : 𝕜 → E}
    (ha : HasAsymptoticExpansion (𝓝[X \ {c}] c) (fun n z => (z - c) ^ n) a f)
    (hb : HasAsymptoticExpansion (𝓝[X \ {c}] c) (fun n z => (z - c) ^ n) b f) :
    a = b := by
  refine ha.unique (isAsymptoticScale_sub_pow_nhdsWithin (X \ {c}) c) (fun n => ?_) hb
  refine Filter.Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact pow_ne_zero n (sub_ne_zero.mpr hz.2)

/-- DLMF 2.1.15: the Poincaré expansion at infinity in `X` is equivalent to the limits
`z ^ n • (f z - ∑_{s < n} (z ^ s)⁻¹ • a s) → a n`. -/
theorem hasAsymptoticExpansion_inv_pow_iff_tendsto [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (X : Set 𝕜) (a : ℕ → E) (f : 𝕜 → E) :
    HasAsymptoticExpansion (Bornology.cobounded 𝕜 ⊓ 𝓟 X) (fun n z => (z ^ n)⁻¹) a f ↔
      ∀ n, Tendsto (fun z => z ^ n • (f z - ∑ s ∈ range n, (z ^ s)⁻¹ • a s))
        (Bornology.cobounded 𝕜 ⊓ 𝓟 X) (𝓝 (a n)) :=
  ((isAsymptoticScale_inv_pow_cobounded X).hasAsymptoticExpansion_iff_tendsto
    (fun n => (TauCeti.eventually_inv_pow_ne_zero_cobounded 𝕜 n).filter_mono inf_le_left)).trans
    (forall_congr' fun _ => by simp only [inv_inv])

/-- A summable inverse-power series at `z₀ ≠ 0` has coefficients bounded by `M * ‖z₀‖ ^ s`. -/
theorem exists_norm_le_mul_pow_of_summable [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {z₀ : 𝕜} (hz₀ : 0 < ‖z₀‖) {a : ℕ → E}
    (hs : Summable fun s => (z₀ ^ s)⁻¹ • a s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖a s‖ ≤ M * ‖z₀‖ ^ s := by
  obtain ⟨A, hA⟩ := hs.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  refine ⟨max A 0, le_max_right A 0, fun s => ?_⟩
  have h1 : ‖(z₀ ^ s)⁻¹ • a s‖ ≤ max A 0 := (hA ⟨s, rfl⟩).trans (le_max_left A 0)
  rwa [norm_smul, norm_inv, norm_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hz₀ s)] at h1

/-- Geometric tail bound for a convergent inverse-power series: when `‖z‖ ≥ 2 * ‖z₀‖` and
`‖a s‖ ≤ M * ‖z₀‖ ^ s`, the remainder after `N` terms is bounded by
`2 * M * ‖z₀‖ ^ N * ‖(z ^ N)⁻¹‖`. -/
theorem norm_sub_sum_le_of_hasSum [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {z₀ z : 𝕜} {M : ℝ} (hz₀ : 0 < ‖z₀‖) (hz : 2 * ‖z₀‖ ≤ ‖z‖)
    {a : ℕ → E} {v : E} (hcoeff : ∀ s, ‖a s‖ ≤ M * ‖z₀‖ ^ s)
    (hf : HasSum (fun s => (z ^ s)⁻¹ • a s) v) (N : ℕ) :
    ‖v - ∑ s ∈ range N, (z ^ s)⁻¹ • a s‖ ≤ 2 * M * ‖z₀‖ ^ N * ‖(z ^ N)⁻¹‖ := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (by simpa using hcoeff 0)
  have hz_pos : 0 < ‖z‖ := by linarith
  have hratio : ‖z₀‖ / ‖z‖ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hz_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbound : ∀ s : ℕ, ‖(z ^ s)⁻¹ • a s‖ ≤ M * (‖z₀‖ / ‖z‖) ^ s := fun s => by
    calc
      ‖(z ^ s)⁻¹ • a s‖ = (‖z‖ ^ s)⁻¹ * ‖a s‖ := by rw [norm_smul, norm_inv, norm_pow]
      _ ≤ (‖z‖ ^ s)⁻¹ * (M * ‖z₀‖ ^ s) := by gcongr; exact hcoeff s
      _ = M * (‖z₀‖ / ‖z‖) ^ s := by rw [div_pow]; ring
  have hgeom := norm_sub_le_of_geometric_bound_of_hasSum
    (hr := hratio.trans_lt (by norm_num)) hbound hf N
  rw [norm_sub_rev] at hgeom
  calc
    ‖v - ∑ s ∈ range N, (z ^ s)⁻¹ • a s‖
        ≤ M * (‖z₀‖ / ‖z‖) ^ N / (1 - ‖z₀‖ / ‖z‖) := hgeom
    _ ≤ M * (‖z₀‖ / ‖z‖) ^ N / (1 / 2) := by
          gcongr
          linarith
    _ = 2 * M * ‖z₀‖ ^ N * ‖(z ^ N)⁻¹‖ := by
          rw [div_pow, norm_inv, norm_pow]
          ring

/-- A series `∑ (z ^ s)⁻¹ • a s` convergent for `‖z‖ > R` is the Poincaré asymptotic expansion
of its sum along `Bornology.cobounded 𝕜`. -/
theorem hasAsymptoticExpansion_of_hasSum [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {R : ℝ} {a : ℕ → E} {f : 𝕜 → E}
    (hf : ∀ z : 𝕜, R < ‖z‖ → HasSum (fun s => (z ^ s)⁻¹ • a s) (f z)) :
    HasAsymptoticExpansion (Bornology.cobounded 𝕜) (fun n z => (z ^ n)⁻¹) a f := by
  rw [hasAsymptoticExpansion_iff]
  intro N
  by_cases hex : ∃ z₀ : 𝕜, max R 0 < ‖z₀‖
  · -- Pick a nonzero point `z₀` in the convergence region to bound `‖a s‖ ≤ M * ‖z₀‖ ^ s`.
    obtain ⟨z₀, hz₀⟩ := hex
    have hrR : R < ‖z₀‖ := (le_max_left R 0).trans_lt hz₀
    have hr0 : 0 < ‖z₀‖ := (le_max_right R 0).trans_lt hz₀
    obtain ⟨M, -, hcoeff⟩ :=
      exists_norm_le_mul_pow_of_summable hr0 (hf z₀ hrR).summable
    -- For `‖z‖ ≥ 2 * ‖z₀‖`, sum the geometric tail starting at index `N`.
    refine IsBigO.of_bound (2 * M * ‖z₀‖ ^ N) ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 * ‖z₀‖)] with z hz
    exact norm_sub_sum_le_of_hasSum hr0 hz hcoeff (hf z (by linarith)) N
  · -- If no `z₀` has `‖z₀‖ > max R 0`, `𝕜` is bounded and `cobounded 𝕜 = ⊥`.
    push Not at hex
    have hbot : Bornology.cobounded 𝕜 = ⊥ := by
      rw [Bornology.cobounded_eq_bot_iff]
      refine ⟨(Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := max R 0)).subset fun z _ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hex z
    rw [hbot]
    exact isBigO_bot _ _

/-- A convergent power series at `c` within `s` is the Poincaré asymptotic expansion of its sum
along `𝓝[s] c` in shifted powers (DLMF 2.1.8, 2.1.16). -/
theorem _root_.HasFPowerSeriesWithinAt.hasAsymptoticExpansion [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}
    {p : FormalMultilinearSeries 𝕜 𝕜 E} {s : Set 𝕜} {c : 𝕜}
    (hf : HasFPowerSeriesWithinAt f p s c) :
    HasAsymptoticExpansion (𝓝[s] c) (fun n z => (z - c) ^ n) p.coeff f := by
  rw [hasAsymptoticExpansion_iff]
  intro N
  have h0 : (fun y : 𝕜 => f (c + y) - ∑ n ∈ range N, y ^ n • p.coeff n)
      =O[𝓝[(fun y => c + y) ⁻¹' insert c s] 0] fun y : 𝕜 => y ^ N := by
    rw [← isBigO_norm_right]
    refine (hf.isBigO_sub_partialSum_pow N).congr'
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · dsimp only
      congr 1
      simp only [FormalMultilinearSeries.partialSum]
      refine sum_congr rfl fun n _ => ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    · dsimp only
      rw [norm_pow]
  have hsub : Tendsto (fun z : 𝕜 => z - c) (𝓝[s] c) (𝓝[(fun y => c + y) ⁻¹' insert c s] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun z : 𝕜 => z - c) (𝓝 c) (𝓝 0) := by
        simpa using (continuous_sub_right c).tendsto c
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Set.mem_preimage, add_sub_cancel]
      exact mem_insert_of_mem c hz
  have hcomp := h0.comp_tendsto hsub
  refine hcomp.congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [Function.comp_apply, add_sub_cancel]

/-- A convergent power series at `c` is the Poincaré asymptotic expansion of its sum along `𝓝 c`
(DLMF 2.1.8, 2.1.16). -/
theorem _root_.HasFPowerSeriesAt.hasAsymptoticExpansion [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}
    {p : FormalMultilinearSeries 𝕜 𝕜 E} {c : 𝕜} (hf : HasFPowerSeriesAt f p c) :
    HasAsymptoticExpansion (𝓝 c) (fun n z => (z - c) ^ n) p.coeff f := by
  simpa only [nhdsWithin_univ] using
    (hasFPowerSeriesWithinAt_univ.mpr hf).hasAsymptoticExpansion

/-- A convergent power series at `0` is the Poincaré asymptotic expansion of its sum along `𝓝 0`
in the scale `z ↦ z ^ n` (DLMF 2.1.8, 2.1.16). -/
theorem _root_.HasFPowerSeriesAt.hasAsymptoticExpansion_zero [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}
    {p : FormalMultilinearSeries 𝕜 𝕜 E} (hf : HasFPowerSeriesAt f p 0) :
    HasAsymptoticExpansion (𝓝 (0 : 𝕜)) (fun n z => z ^ n) p.coeff f :=
  hf.hasAsymptoticExpansion.congr_scale fun _ =>
    Eventually.of_forall fun z => by dsimp only; rw [sub_zero]

/-! ### Checks and examples -/

/-- The inverse-power sequence `x ↦ (x ^ n)⁻¹` is not an asymptotic scale along `𝓝[>] (0 : ℝ)`. -/
theorem not_isAsymptoticScale_inv_pow_nhdsGT_zero :
    ¬ IsAsymptoticScale (𝓝[>] (0 : ℝ)) (fun n x => (x ^ n)⁻¹) := by
  intro h
  have h0 := (h.isLittleO 0).bound zero_lt_one
  obtain ⟨x, hxpos, hbd⟩ := ((eventually_mem_nhdsWithin.and
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually
      (Iio_mem_nhds zero_lt_one))).and h0).exists
  have hx0 : 0 < x := hxpos.1
  have hx1 : x < 1 := hxpos.2
  simp only [zero_add, pow_zero, pow_one, inv_one, Real.norm_eq_abs, abs_one, mul_one,
    abs_inv, abs_of_pos hx0] at hbd
  have : 1 < x⁻¹ := one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
  linarith

-- Rescaling check: `1` has expansion `(1, 0, …)` in `x⁻ⁿ` and `(1/2, 0, …)` in `2 x⁻ⁿ`,
-- while `(1, 0, …)` does not expand `1` in `2 x⁻ⁿ`.
example :
    HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x ^ n)⁻¹)
      (Pi.single (M := fun _ : ℕ => ℝ) 0 1) (fun _ : ℝ => (1 : ℝ)) ∧
    HasAsymptoticExpansion atTop (fun n (x : ℝ) => 2 * (x ^ n)⁻¹)
      (Pi.single (M := fun _ : ℕ => ℝ) 0 2⁻¹) (fun _ : ℝ => (1 : ℝ)) ∧
    ¬ HasAsymptoticExpansion atTop (fun n (x : ℝ) => 2 * (x ^ n)⁻¹)
      (Pi.single (M := fun _ : ℕ => ℝ) 0 1) (fun _ : ℝ => (1 : ℝ)) := by
  have h1 : HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x ^ n)⁻¹)
      (Pi.single (M := fun _ : ℕ => ℝ) 0 1) (fun _ : ℝ => (1 : ℝ)) :=
    (HasAsymptoticExpansion.single_zero (1 : ℝ)).congr' (Eventually.of_forall fun _ => by simp)
  have h2 : HasAsymptoticExpansion atTop (fun n (x : ℝ) => 2 * (x ^ n)⁻¹)
      (Pi.single (M := fun _ : ℕ => ℝ) 0 2⁻¹) (fun _ : ℝ => (1 : ℝ)) := by
    have hr := h1.smul_scale (ψ := fun n (x : ℝ) => 2 * (x ^ n)⁻¹) (κ := fun _ => 2⁻¹)
      (fun n => Eventually.of_forall fun x => by ring)
    refine hr.congr_coeff fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Pi.single_eq_of_ne hn]
  refine ⟨h1, h2, fun hbad => ?_⟩
  have hscale : IsAsymptoticScale atTop (fun n (x : ℝ) => 2 * (x ^ n)⁻¹) :=
    isAsymptoticScale_inv_pow_atTop.const_mul (fun _ => two_ne_zero)
  have hne : ∀ n, ∃ᶠ x : ℝ in atTop, 2 * (x ^ n)⁻¹ ≠ 0 := fun n =>
    Filter.Eventually.frequently <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
      mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero n hx.ne'))
  have heq := h2.unique hscale hne hbad
  have h0 := congrFun heq 0
  norm_num at h0

-- Unpunctured singleton check: on `𝓝[{c}] c`, uniqueness fails since `(z - c) ^ n = 0`
-- for `n ≥ 1`.
example {𝕜 : Type*} [NormedField 𝕜] (c : 𝕜) (f : 𝕜 → 𝕜) (a : ℕ → 𝕜) (ha0 : a 0 = f c) :
    HasAsymptoticExpansion (𝓝[{c}] c) (fun n z => (z - c) ^ n) a f := by
  rw [hasAsymptoticExpansion_iff]
  intro N
  cases N with
  | zero =>
    refine IsBigO.of_bound ‖f c‖ ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mem_singleton_iff.mp hz]
    simp
  | succ N =>
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mem_singleton_iff.mp hz]
    have hsum : ∑ n ∈ range (N + 1), ((c - c) ^ n) • a n = f c := by
      rw [Finset.sum_eq_single 0]
      · simp [ha0]
      · intro b _ hb; simp [zero_pow hb]
      · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos N)) h0
    rw [hsum, sub_self]

-- Geometric series check: `1 / (z - 1) ~ ∑_{s ≥ 1} z⁻ˢ` along `cobounded 𝕜`.
example {𝕜 : Type*} [NormedField 𝕜] :
    HasAsymptoticExpansion (Bornology.cobounded 𝕜) (fun n z => (z ^ n)⁻¹)
      (fun s => if s = 0 then (0 : 𝕜) else 1) (fun z => (z - 1)⁻¹) := by
  refine hasAsymptoticExpansion_of_hasSum (R := 1) fun z hz => ?_
  have hzne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hnorm : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro h; rw [h, norm_one] at hz; exact lt_irrefl _ hz)
  have h2 : (1 : 𝕜) - z⁻¹ ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have := congrArg norm h
    simp only [norm_one, norm_inv] at this
    linarith [inv_lt_one_of_one_lt₀ hz])
  have hgeom : HasSum (fun k : ℕ => (z⁻¹) ^ k) (1 - z⁻¹)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, smul_zero, sub_zero]
  have hmul : HasSum (fun k : ℕ => z⁻¹ * (z⁻¹) ^ k) (z⁻¹ * (1 - z⁻¹)⁻¹) :=
    hgeom.mul_left z⁻¹
  have hval : z⁻¹ * (1 - z⁻¹)⁻¹ = (z - 1)⁻¹ := by
    field_simp [hzne, h1, h2]
  rw [hval] at hmul
  refine hmul.congr_fun fun k => ?_
  simp [smul_eq_mul, pow_succ', inv_pow, mul_comm]

end Poincare

/-- If `G ∼ ∑ a_k w^{-k}` along `l`, subtracting the first `N` even-index terms and the first
`M` odd-index terms from `G` leaves an error of order `O(‖w‖^{-2N} + ‖w‖^{-(2M+1)})`. -/
theorem HasAsymptoticExpansion.isBigO_sub_even_add_odd {α 𝕜 : Type*} [NormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {l : Filter α} {w : α → 𝕜} {G : α → E} {a : ℕ → E}
    (hG : HasAsymptoticExpansion l (fun k z ↦ (w z ^ k)⁻¹) a G) (N M : ℕ) :
    (fun z ↦ G z - (∑ k ∈ range N, (w z ^ (2 * k))⁻¹ • a (2 * k) +
        ∑ k ∈ range M, (w z ^ (2 * k + 1))⁻¹ • a (2 * k + 1))) =O[l]
      fun z ↦ ‖w z‖ ^ (-(2 * N : ℤ)) + ‖w z‖ ^ (-(2 * M + 1 : ℤ)) := by
  -- the powers between the two that bound the error are bounded by their sum
  have hbd (n : ℕ) (h₁ : min (2 * N) (2 * M + 1) ≤ n) (h₂ : n ≤ max (2 * N) (2 * M + 1)) :
      (fun z ↦ (w z ^ n)⁻¹) =O[l]
        fun z ↦ ‖w z‖ ^ (-(2 * N : ℤ)) + ‖w z‖ ^ (-(2 * M + 1 : ℤ)) := by
    refine IsBigO.of_bound 1 (.of_forall fun z ↦ ?_)
    have e₁ : ‖w z‖ ^ (-(2 * N : ℤ)) = ‖w z‖⁻¹ ^ (2 * N) := by
      rw [zpow_neg, inv_pow, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have e₂ : ‖w z‖ ^ (-(2 * M + 1 : ℤ)) = ‖w z‖⁻¹ ^ (2 * M + 1) := by
      rw [zpow_neg, inv_pow, ← zpow_natCast, Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat]
    rw [one_mul, e₁, e₂, Real.norm_of_nonneg (by positivity), norm_inv, norm_pow, ← inv_pow]
    refine (TauCeti.pow_le_max_pow_pow (by positivity) h₁ h₂).trans ?_
    exact max_le_add_of_nonneg (by positivity) (by positivity)
  let K := max N M
  have htail (m : ℕ) (f : ℕ → ℕ)
      (hf : ∀ k ∈ Finset.Ico m K, min (2 * N) (2 * M + 1) ≤ f k ∧
        f k ≤ max (2 * N) (2 * M + 1)) :
      (fun z ↦ ∑ k ∈ Finset.Ico m K, (w z ^ f k)⁻¹ • a (f k)) =O[l]
        fun z ↦ ‖w z‖ ^ (-(2 * N : ℤ)) + ‖w z‖ ^ (-(2 * M + 1 : ℤ)) := by
    refine IsBigO.fun_sum fun k hk ↦ ?_
    exact (isBigO_smul_const_self _ (a (f k)) (norm_smul_le · _)).trans
      (hbd _ (hf k hk).1 (hf k hk).2)
  have he := htail N (2 * ·) (by intro k hk; rw [Finset.mem_Ico] at hk; unfold K at hk; omega)
  have ho := htail M (2 * · + 1) (by intro k hk; rw [Finset.mem_Ico] at hk; unfold K at hk; omega)
  have hr := (hG.isBigO (2 * K)).trans (hbd _ (by unfold K; omega) (by unfold K; omega))
  refine ((hr.add he).add ho).congr_left fun z ↦ ?_
  rw [sum_range_two_mul, ← sum_range_add_sum_Ico _ (le_max_left N M),
    ← sum_range_add_sum_Ico (fun k ↦ (w z ^ (2 * k + 1))⁻¹ • a (2 * k + 1)) (le_max_right N M)]
  abel

end Asymptotics
