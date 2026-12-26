/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic

import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Probability.Moments.Chebyshev

/-!
# Tight Borel measures on `ℓ^∞(T)` and intrinsic semimetrics

Every tight Borel measure `L` on `ℓ^∞(T)` is concentrated on the closed separable subspace
`TauCeti.BoundedFn.uniformContinuousSet ρ` of bounded `ρ`-uniformly continuous functions for some
totally bounded semimetric `ρ` on `T` (`TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`).
For any finite Borel measure concentrated on `UC(T, ρ)`, the closures of the modulus events
`{∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}` have measure tending to `0`
(`TauCeti.BoundedFn.tendsto_measure_closure_modulus_zero`).

When the increments `z ↦ z s - z t` of a tight Borel measure `L` have a uniform lower tail at scale
`ρ s t`, `(T, ρ)` is itself totally bounded
(`TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_le_measure`). If in addition `L` is
finite, `ρ` is a semimetric, and the increments are equicontinuous in `L`-probability with respect
to `ρ`, then `L` is concentrated on `UC(T, ρ)`
(`TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet`). In
particular, when the increments lie in `L²(L)`, the intrinsic `L²` distance
`ρ(s, t) = √(∫ (z s - z t)² dL)` satisfies the triangle inequality
(`TauCeti.BoundedFn.sqrt_integral_sq_sub_triangle`) and `L`-probability equicontinuity via
Chebyshev's inequality, yielding concentration on `UC(T, ρ)` from a lower tail bound alone
(`TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_memLp`).

## Main results

* `TauCeti.BoundedFn.tendsto_measure_closure_modulus_zero`: for a finite Borel measure concentrated
  on `UC(T, ρ)`, the closures of the modulus events have measure tending to `0`.
* `TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`: every tight Borel measure on `ℓ^∞(T)`
  is concentrated on `UC(T, ρ)` for some totally bounded semimetric `ρ` on `T`.
* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_le_measure`: total boundedness of
  `(T, ρ)` from tightness of `L` and a uniform lower tail at scale `ρ s t`.
* `TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet`:
  concentration of a tight finite Borel measure `L` on `UC(T, ρ)` under a uniform lower tail and
  equicontinuity in `L`-probability.
* `TauCeti.BoundedFn.sqrt_integral_sq_sub_triangle`: triangle inequality for the `L²` increment
  semimetric `ρ(s, t) = √(∫ (z s - z t)² dL)`.
* `TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_memLp`:
  concentration on `UC(T, ρ)` for a tight finite Borel measure with `L²` increments and a uniform
  lower tail at scale `ρ(s, t) = √(∫ (z s - z t)² dL)`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Theorem 18.14 and Lemma 18.15, pp. 261–263.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.5, Theorem 1.5.7, p. 36.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace UniformSpace
open scoped ENNReal NNReal

namespace TauCeti.BoundedFn

variable {T : Type*}

/-! ### Modulus events and existence of a totally bounded semimetric -/

/-- For a finite Borel measure `L` on `ℓ^∞(T)` concentrated on `UC(T, ρ)` and any `ε > 0`, the
closures of the modulus events `{z | ∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}` have
`L`-measure tending to `0`. -/
theorem tendsto_measure_closure_modulus_zero {L : Measure (BoundedFn T)} [IsFiniteMeasure L]
    {ρ : T → T → ℝ} (hUC : L (uniformContinuousSet ρ)ᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ L (closure
      {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|})) atTop (𝓝 0) := by
  let F : ℕ → Set (BoundedFn T) := fun k ↦
    closure {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|}
  have hFanti : Antitone F := fun k₁ k₂ hk ↦ closure_mono fun z ⟨s, t, hst, hgt⟩ ↦
    ⟨s, t, hst.trans_le (inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)), hgt⟩
  have hFinter : (⋂ k, F k) ⊆ (uniformContinuousSet ρ)ᶜ := by
    intro z hz hUCz
    obtain ⟨δ, hδ, hst⟩ := (mem_uniformContinuousSet_iff.1 hUCz) (ε / 2) (half_pos hε)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    rw [one_div] at hk
    obtain ⟨w, ⟨s, t, hρst, hgt⟩, hzw⟩ :=
      Metric.mem_closure_iff.1 (mem_iInter.1 hz k) (ε / 4) (by positivity)
    rw [dist_eq_norm] at hzw
    have h1 : |w s - z s| < ε / 4 := by
      rw [abs_sub_comm]
      exact (lp.infty_abs_apply_sub_le_norm z w s).trans_lt hzw
    have h2 : |z t - w t| < ε / 4 := (lp.infty_abs_apply_sub_le_norm z w t).trans_lt hzw
    linarith [abs_sub_le (w s) (z s) (w t), abs_sub_le (z s) (z t) (w t), hst s t (hρst.trans hk)]
  rw [← measure_mono_null hFinter hUC]
  exact tendsto_measure_iInter_atTop (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
    hFanti ⟨0, measure_ne_top L _⟩

/-- For a bounded set `K` in `ℓ^∞(T)` and fixed `s, t`, the values `|z s - z t|` for `z ∈ K` are
bounded above. -/
private theorem bddAbove_abs_sub_of_isBounded {K : Set (BoundedFn T)}
    (hK : Bornology.IsBounded K) (s t : T) :
    BddAbove (range fun z : K ↦ |z.val s - z.val t|) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_norm
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz : ‖z.val‖ ≤ C := hC (mem_image_of_mem _ z.property)
  linarith [abs_sub (z.val s) (z.val t), lp.infty_abs_apply_le_norm z.val s,
    lp.infty_abs_apply_le_norm z.val t]

/-- Truncated oscillation of functions in `K ⊆ ℓ^∞(T)` between `s` and `t`. -/
private noncomputable def compactOsc (K : Set (BoundedFn T)) (s t : T) : ℝ :=
  min 1 (⨆ z : K, |z.val s - z.val t|)

private theorem compactOsc_nonneg (K : Set (BoundedFn T)) (s t : T) : 0 ≤ compactOsc K s t :=
  le_min zero_le_one (Real.iSup_nonneg fun _ ↦ abs_nonneg _)

private theorem compactOsc_le_one (K : Set (BoundedFn T)) (s t : T) : compactOsc K s t ≤ 1 :=
  min_le_left _ _

/-- The truncated supremum oscillation on a bounded set `K` satisfies the triangle inequality. -/
private theorem compactOsc_triangle {K : Set (BoundedFn T)} (hK : Bornology.IsBounded K)
    (r s t : T) :
    compactOsc K r t ≤ compactOsc K r s + compactOsc K s t := by
  have hnonneg (a b : T) : 0 ≤ ⨆ z : K, |z.val a - z.val b| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  dsimp only [compactOsc]
  by_cases h1 : 1 ≤ ⨆ z : K, |z.val r - z.val s|
  · exact (min_le_left _ _).trans (by linarith [le_min zero_le_one (hnonneg s t), min_eq_left h1])
  by_cases h2 : 1 ≤ ⨆ z : K, |z.val s - z.val t|
  · exact (min_le_left _ _).trans (by linarith [le_min zero_le_one (hnonneg r s), min_eq_left h2])
  push Not at h1 h2
  rw [min_eq_right h1.le, min_eq_right h2.le]
  refine (min_le_right _ _).trans <|
    Real.iSup_le (fun z ↦ ?_) (add_nonneg (hnonneg r s) (hnonneg s t))
  exact (abs_sub_le (z.val r) (z.val s) (z.val t)).trans <| add_le_add
    (le_ciSup (bddAbove_abs_sub_of_isBounded hK r s) z)
    (le_ciSup (bddAbove_abs_sub_of_isBounded hK s t) z)

/-- The weighted oscillation semimetric associated with a sequence of subsets `K n ⊆ ℓ^∞(T)`. -/
private noncomputable def compactSemimetric (K : ℕ → Set (BoundedFn T)) (s t : T) : ℝ :=
  ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * compactOsc (K n) s t

private theorem summable_inv_two_pow_succ : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) :=
  (summable_geometric_two.comp_injective Nat.succ_injective).congr fun n ↦ by simp [one_div]

private theorem summable_compactSemimetric (K : ℕ → Set (BoundedFn T)) (s t : T) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * compactOsc (K n) s t :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (compactOsc_nonneg (K n) s t))
    (fun n ↦ mul_le_of_le_one_right (by positivity) (compactOsc_le_one (K n) s t))
    summable_inv_two_pow_succ

/-- Total boundedness of `compactSemimetric K` for a sequence of compact sets `K n ⊆ ℓ^∞(T)`. -/
private theorem totallyBounded_compactSemimetric {K : ℕ → Set (BoundedFn T)}
    (hKc : ∀ n, IsCompact (K n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T, ∀ t, ∃ s ∈ S, compactSemimetric K s t < δ := by
  have htsum_one : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
    simp_rw [pow_succ', ← one_div]
    rw [tsum_mul_left, tsum_geometric_two]
    norm_num
  obtain ⟨N, hN⟩ := (summable_inv_two_pow_succ.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (by linarith [htsum_one] : 1 - δ / 2 < ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)))).exists
  have hKN : IsCompact (⋃ n < N, K n) := (finite_lt_nat N).isCompact_biUnion fun n _ ↦ hKc n
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_totallyBounded hKN.totallyBounded
    (half_pos hδ)
  refine ⟨S, fun t ↦ ?_⟩
  obtain ⟨s, hsS, hst⟩ := hS t
  refine ⟨s, hsS, ?_⟩
  have hhead : ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1) * compactOsc (K n) s t ≤ δ / 2 := by
    have hdle (n : ℕ) (hn : n < N) : compactOsc (K n) s t ≤ δ / 2 :=
      (min_le_right _ _).trans <| Real.iSup_le (fun z ↦
        (hst z.val (mem_iUnion₂.2 ⟨n, hn, z.property⟩)).le) (half_pos hδ).le
    calc ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1) * compactOsc (K n) s t
        ≤ ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1) * (δ / 2) :=
          Finset.sum_le_sum fun n hn ↦
            mul_le_mul_of_nonneg_left (hdle n (Finset.mem_range.1 hn)) (by positivity)
      _ = (∑ n ∈ Finset.range N, (2⁻¹ : ℝ) ^ (n + 1)) * (δ / 2) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (δ / 2) := by
          gcongr
          exact htsum_one ▸ summable_inv_two_pow_succ.sum_le_tsum (Finset.range N)
            (fun _ _ ↦ by positivity)
      _ = δ / 2 := one_mul _
  have htail : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + N + 1) * compactOsc (K (n + N)) s t < δ / 2 := by
    have hgeom_tail : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + N + 1) < δ / 2 := by
      linarith [summable_inv_two_pow_succ.sum_add_tsum_nat_add N, htsum_one, hN]
    refine lt_of_le_of_lt ?_ hgeom_tail
    refine ((summable_compactSemimetric K s t).comp_injective (add_left_injective N)).tsum_le_tsum
      (fun n ↦ mul_le_of_le_one_right (by positivity) (compactOsc_le_one (K (n + N)) s t))
      (summable_inv_two_pow_succ.comp_injective (add_left_injective N))
  rw [compactSemimetric, ← (summable_compactSemimetric K s t).sum_add_tsum_nat_add N]
  linarith

/-- **Every tight Borel measure on `ℓ^∞(T)` is concentrated on `UC(T, ρ)` for a totally bounded
semimetric `ρ`.** -/
theorem exists_semimetric_of_isTightMeasureSet {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L}) :
    ∃ ρ : T → T → ℝ, (∀ t, ρ t t = 0) ∧ (∀ s t, ρ s t = ρ t s) ∧
      (∀ r s t, ρ r t ≤ ρ r s + ρ s t) ∧
      (∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ) ∧
      L (uniformContinuousSet ρ)ᶜ = 0 := by
  obtain ⟨K, hKc, -, hKcar⟩ := hL.exists_seq_isCompact_measure_compl_le
  refine ⟨compactSemimetric K, fun t ↦ by simp [compactSemimetric, compactOsc],
    fun s t ↦ by simp [compactSemimetric, compactOsc, abs_sub_comm], fun r s t ↦ ?_,
    fun δ hδ ↦ totallyBounded_compactSemimetric hKc hδ, ?_⟩
  · calc compactSemimetric K r t
        ≤ ∑' n, ((2⁻¹ : ℝ) ^ (n + 1) * compactOsc (K n) r s +
            (2⁻¹ : ℝ) ^ (n + 1) * compactOsc (K n) s t) :=
          (summable_compactSemimetric K r t).tsum_le_tsum (fun n ↦ by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (compactOsc_triangle (hKc n).isBounded r s t)
              (by positivity))
            ((summable_compactSemimetric K r s).add (summable_compactSemimetric K s t))
      _ = compactSemimetric K r s + compactSemimetric K s t :=
          (summable_compactSemimetric K r s).tsum_add (summable_compactSemimetric K s t)
  · refine measure_mono_null (compl_subset_compl.2 ?_) (hKcar L rfl)
    intro z hz
    rw [mem_uniformContinuousSet_iff]
    intro ε hε
    obtain ⟨n, hzn⟩ := mem_iUnion.1 hz
    refine ⟨(2⁻¹ : ℝ) ^ (n + 1) * min (1 / 2) ε, by positivity, fun s t hst ↦ ?_⟩
    have hterm : (2⁻¹ : ℝ) ^ (n + 1) * compactOsc (K n) s t ≤ compactSemimetric K s t :=
      (summable_compactSemimetric K s t).le_tsum n
        (fun m _ ↦ mul_nonneg (by positivity) (compactOsc_nonneg (K m) s t))
    have hdlt : compactOsc (K n) s t < min (1 / 2) ε :=
      lt_of_mul_lt_mul_left (hterm.trans_lt hst) (by positivity)
    have hlt1 : (⨆ w : K n, |w.val s - w.val t|) < min (1 / 2) ε := by
      by_contra! hge
      exact hdlt.not_ge (le_min ((min_le_left _ _).trans (by norm_num)) hge)
    exact (le_ciSup (bddAbove_abs_sub_of_isBounded (hKc n).isBounded s t) ⟨z, hzn⟩).trans_lt
      (hlt1.trans_le (min_le_right _ _))

/-! ### General tightness-to-intrinsic-semimetric transfer -/

/-- **Total boundedness from tightness and a lower tail bound.** If `L` is a tight Borel measure on
`ℓ^∞(T)` and there is `c > 0` such that `c ≤ L {z | ρ s t ≤ |z s - z t|}` whenever `0 < ρ s t`,
then `(T, ρ)` is totally bounded. -/
theorem totallyBounded_of_isTightMeasureSet_of_le_measure {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L}) {ρ : T → T → ℝ}
    (hlow : ∃ c > 0, ∀ s t, 0 < ρ s t → c ≤ L {z | ρ s t ≤ |z s - z t|}) :
    ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ := by
  obtain ⟨c, hc, hle⟩ := hlow
  obtain ⟨c', hc'pos, hc'lt⟩ := exists_between hc
  obtain ⟨K, hKc, hLK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hL c' hc'pos
  intro δ hδ
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_totallyBounded hKc.totallyBounded hδ
  refine ⟨S, fun t ↦ ?_⟩
  obtain ⟨s, hsS, hst⟩ := hS t
  refine ⟨s, hsS, ?_⟩
  by_contra! hge
  have hsub : {z : BoundedFn T | ρ s t ≤ |z s - z t|} ⊆ Kᶜ := fun z hz hzK ↦
    (hst z hzK).not_ge (hge.trans hz)
  have hlt : L {z : BoundedFn T | ρ s t ≤ |z s - z t|} < c :=
    ((measure_mono hsub).trans (hLK L rfl)).trans_lt hc'lt
  exact hlt.not_ge (hle s t (hδ.trans_le hge))

/-- Wrapper equipping `T` with a pseudometric induced by an explicit semimetric `ρ : T → T → ℝ`. -/
private structure WithSemimetric (ρ : T → T → ℝ) where
  val : T

@[instance_reducible]
private def pseudoMetricSpaceWithSemimetric {ρ : T → T → ℝ}
    (hρ0 : ∀ t, ρ t t = 0) (hρsymm : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ r s t, ρ r t ≤ ρ r s + ρ s t) : PseudoMetricSpace (WithSemimetric ρ) where
  dist a b := ρ a.val b.val
  dist_self a := hρ0 a.val
  dist_comm a b := hρsymm a.val b.val
  dist_triangle a b c := hρtri a.val b.val c.val

/-- An element of `UC(T, ρ₀)` defines a uniformly continuous function on `WithSemimetric ρ₀`. -/
private theorem uniformContinuous_withSemimetric_of_mem {ρ₀ : T → T → ℝ}
    [PseudoMetricSpace (WithSemimetric ρ₀)]
    (hdist : ∀ a b : WithSemimetric ρ₀, dist a b = ρ₀ a.val b.val)
    {z : BoundedFn T} (hz : z ∈ uniformContinuousSet ρ₀) :
    UniformContinuous (fun x : WithSemimetric ρ₀ ↦ z x.val) :=
  Metric.uniformContinuous_iff.2 fun ε hε ↦ by
    obtain ⟨δ, hδ, hst⟩ := (mem_uniformContinuousSet_iff.1 hz) ε hε
    exact ⟨δ, hδ, fun x y hxy ↦ by simpa [Real.dist_eq] using hst x.val y.val (hdist x y ▸ hxy)⟩

/-- If `L` is finite and concentrated on `UC(T, ρ₀)` and has a uniform lower tail at scale `ρ s t`
for a symmetric `ρ` satisfying the triangle inequality, then `ρ` is uniformly continuous as a
two-variable map on `WithSemimetric ρ₀`. -/
private theorem uniformContinuous₂_of_uniformContinuousSet {L : Measure (BoundedFn T)}
    [IsFiniteMeasure L] {ρ₀ ρ : T → T → ℝ} [PseudoMetricSpace (WithSemimetric ρ₀)]
    (hdist : ∀ a b : WithSemimetric ρ₀, dist a b = ρ₀ a.val b.val)
    (hUC₀ : L (uniformContinuousSet ρ₀)ᶜ = 0)
    (hρsymm : ∀ s t, ρ s t = ρ t s) (hρtri : ∀ r s t, ρ r t ≤ ρ r s + ρ s t)
    (hlow : ∃ c > 0, ∀ s t, 0 < ρ s t → c ≤ L {z | ρ s t ≤ |z s - z t|}) :
    UniformContinuous₂ (fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val) := by
  obtain ⟨c, hc, hle⟩ := hlow
  rw [UniformContinuous₂, Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_measure_closure_modulus_zero hUC₀
    (by positivity : 0 < ε / 4)).eventually (gt_mem_nhds hc)).exists
  have hsmall (s t : T) (hst : ρ₀ s t < ((k : ℝ) + 1)⁻¹) : ρ s t < ε / 2 := by
    by_contra! hge
    have hsub : {z : BoundedFn T | ρ s t ≤ |z s - z t|} ⊆
        closure {z : BoundedFn T | ∃ s' t', ρ₀ s' t' < ((k : ℝ) + 1)⁻¹ ∧ ε / 4 < |z s' - z t'|} :=
      fun z hz ↦ subset_closure ⟨s, t, hst, (by linarith : ε / 4 < ε / 2).trans_le (hge.trans hz)⟩
    exact ((measure_mono hsub).trans_lt hk).not_ge (hle s t ((half_pos hε).trans_le hge))
  refine ⟨((k : ℝ) + 1)⁻¹, by positivity, fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ hpq ↦ ?_⟩
  have h1 : ρ p₁.val q₁.val < ε / 2 := hsmall _ _ (hdist p₁ q₁ ▸ (le_max_left _ _).trans_lt hpq)
  have h2 : ρ p₂.val q₂.val < ε / 2 := hsmall _ _ (hdist p₂ q₂ ▸ (le_max_right _ _).trans_lt hpq)
  have hdiff : |ρ p₁.val p₂.val - ρ q₁.val q₂.val| ≤ ρ p₁.val q₁.val + ρ p₂.val q₂.val :=
    abs_sub_le_iff.2 ⟨by
        linarith [hρtri p₁.val q₁.val p₂.val, hρtri q₁.val q₂.val p₂.val, hρsymm p₂.val q₂.val],
      by
        linarith [hρtri q₁.val p₁.val q₂.val, hρtri p₁.val p₂.val q₂.val, hρsymm p₁.val q₁.val]⟩
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  linarith

/-- Given sequences `(s' n)` and `(t' n)` converging in the completion to `a` and `b` with
`ρ (s' n) (t' n) → 0`, the set of `z ∈ UC(T, ρ₀)` whose extensions differ at `a, b` by at least
`2 * η` has `L`-measure `0` under `L`-probability equicontinuity. -/
private theorem measure_ext_abs_sub_ge_eq_zero
    {L : Measure (BoundedFn T)} {ρ₀ ρ : T → T → ℝ} [PseudoMetricSpace (WithSemimetric ρ₀)]
    (hdist : ∀ a b : WithSemimetric ρ₀, dist a b = ρ₀ a.val b.val)
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η)
    {a b : Completion (WithSemimetric ρ₀)} {s' t' : ℕ → WithSemimetric ρ₀}
    (hs'_lim : Tendsto (fun n ↦ (s' n : Completion (WithSemimetric ρ₀))) atTop (𝓝 a))
    (ht'_lim : Tendsto (fun n ↦ (t' n : Completion (WithSemimetric ρ₀))) atTop (𝓝 b))
    (hρ_lim : Tendsto (fun n ↦ ρ (s' n).val (t' n).val) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    L {z : BoundedFn T | z ∈ uniformContinuousSet ρ₀ ∧
      2 * η ≤ |Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) a -
        Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) b|} = 0 := by
  let B : ℕ → Set (BoundedFn T) := fun n ↦ {z : BoundedFn T | η ≤ |z (s' n).val - z (t' n).val|}
  have hB_tend : Tendsto (fun n ↦ L (B n)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero.2 fun τ hτ ↦ ?_
    obtain ⟨δ, hδ, hδle⟩ := hprob η hη τ hτ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hρ_lim.eventually (gt_mem_nhds hδ))
    exact ⟨N, fun n hn ↦ hδle (s' n).val (t' n).val (hN n hn)⟩
  have hsub : {z : BoundedFn T | z ∈ uniformContinuousSet ρ₀ ∧
      2 * η ≤ |Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) a -
        Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) b|} ⊆
      ⋃ N : ℕ, ⋂ n ≥ N, B n := by
    rintro z ⟨hzUC, hge⟩
    have hzuc := uniformContinuous_withSemimetric_of_mem hdist hzUC
    have hlim : Tendsto (fun n ↦ |z (s' n).val - z (t' n).val|) atTop
        (𝓝 |Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) a -
          Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) b|) := by
      have h1 := ((Completion.continuous_extension
        (f := fun x : WithSemimetric ρ₀ ↦ z x.val)).tendsto a).comp hs'_lim
      have h2 := ((Completion.continuous_extension
        (f := fun x : WithSemimetric ρ₀ ↦ z x.val)).tendsto b).comp ht'_lim
      simpa only [Function.comp_def, Completion.extension_coe hzuc] using (h1.sub h2).abs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (show η < _ by linarith)))
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn ↦ (hN n hn).le⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N ↦ ?_)
  exact nonpos_iff_eq_zero.1 <| ge_of_tendsto hB_tend <| eventually_atTop.2
    ⟨N, fun n hn ↦ measure_mono (iInter₂_subset n hn)⟩

/-- Suppose `ρ` is uniformly continuous in two variables on `(T, ρ₀)` and `L`-probability
equicontinuity holds. Then for any fixed pair `(a, b)` in the completion of `(T, ρ₀)` where the
continuous extension of `ρ` vanishes, the set of `z ∈ UC(T, ρ₀)` whose continuous extensions differ
at `a` and `b` is `L`-null. -/
private theorem measure_ext_ne_eq_zero_of_extension₂_eq_zero
    {L : Measure (BoundedFn T)} {ρ₀ ρ : T → T → ℝ} [PseudoMetricSpace (WithSemimetric ρ₀)]
    (hdist : ∀ a b : WithSemimetric ρ₀, dist a b = ρ₀ a.val b.val)
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η)
    (hρuc : UniformContinuous₂ (fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val))
    {a b : Completion (WithSemimetric ρ₀)}
    (hab : Completion.extension₂ (fun x y : WithSemimetric ρ₀ ↦ ρ x.val y.val) a b = 0) :
    L {z : BoundedFn T | z ∈ uniformContinuousSet ρ₀ ∧
      Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) a ≠
        Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) b} = 0 := by
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.1
    ((Completion.denseRange_coe (X := WithSemimetric ρ₀)).closure_eq ▸ mem_univ a)
  obtain ⟨t, ht_mem, ht_lim⟩ := mem_closure_iff_seq_limit.1
    ((Completion.denseRange_coe (X := WithSemimetric ρ₀)).closure_eq ▸ mem_univ b)
  choose s' hs' using hs_mem
  choose t' ht' using ht_mem
  have hs'_lim : Tendsto (fun n ↦ (s' n : Completion (WithSemimetric ρ₀))) atTop (𝓝 a) := by
    simpa only [hs'] using hs_lim
  have ht'_lim : Tendsto (fun n ↦ (t' n : Completion (WithSemimetric ρ₀))) atTop (𝓝 b) := by
    simpa only [ht'] using ht_lim
  have hρ_lim : Tendsto (fun n ↦ ρ (s' n).val (t' n).val) atTop (𝓝 0) := by
    have hcont : Continuous (Function.uncurry
        (Completion.extension₂ (fun x y : WithSemimetric ρ₀ ↦ ρ x.val y.val))) :=
      UniformContinuous.continuous
        (Completion.uniformContinuous_extension₂ (fun x y : WithSemimetric ρ₀ ↦ ρ x.val y.val))
    have := (hcont.tendsto (a, b)).comp (hs'_lim.prodMk_nhds ht'_lim)
    simpa only [Function.comp_def, Function.uncurry_apply_pair,
      Completion.extension₂_coe_coe hρuc, hab] using this
  refine measure_mono_null (fun z ⟨hzUC, hne⟩ ↦ ?_) (measure_iUnion_null fun m : ℕ ↦
    measure_ext_abs_sub_ge_eq_zero hdist hprob hs'_lim ht'_lim hρ_lim
      (η := ((m : ℝ) + 1)⁻¹) (by positivity))
  have hpos : 0 < |Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) a -
      Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) b| :=
    abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hpos)
  rw [one_div] at hm
  exact mem_iUnion.2 ⟨m, hzUC, by linarith⟩

/-- For a semimetric `ρ` that is uniformly continuous in two variables on `(T, ρ₀)`, if the
completion of `(T, ρ₀)` is compact and a function `z ∈ UC(T, ρ₀)` has continuous extension
respecting the zero set of the extended `ρ`, then `z ∈ UC(T, ρ)`. -/
private theorem mem_uniformContinuousSet_of_extension_eq_on_zero
    {ρ₀ ρ : T → T → ℝ} [PseudoMetricSpace (WithSemimetric ρ₀)]
    [CompactSpace (Completion (WithSemimetric ρ₀))]
    (hdist : ∀ a b : WithSemimetric ρ₀, dist a b = ρ₀ a.val b.val)
    (hρ0 : ∀ t, ρ t t = 0) (hρsymm : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ r s t, ρ r t ≤ ρ r s + ρ s t)
    (hρuc : UniformContinuous₂ (fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val))
    {z : BoundedFn T} (hzUC₀ : z ∈ uniformContinuousSet ρ₀)
    (hzeq : ∀ p : Completion (WithSemimetric ρ₀) × Completion (WithSemimetric ρ₀),
      Completion.extension₂ (fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val) p.1 p.2 = 0 →
      Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) p.1 =
        Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) p.2) :
    z ∈ uniformContinuousSet ρ := by
  have hzuc := uniformContinuous_withSemimetric_of_mem hdist hzUC₀
  by_contra hnot
  rw [mem_uniformContinuousSet_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose s t hρst hge using fun n : ℕ ↦ hbad ((n : ℝ) + 1)⁻¹ (by positivity)
  let seq : ℕ → Completion (WithSemimetric ρ₀) × Completion (WithSemimetric ρ₀) :=
    fun n ↦ (WithSemimetric.mk (ρ := ρ₀) (s n), WithSemimetric.mk (ρ := ρ₀) (t n))
  obtain ⟨p, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ mem_univ _)
  let ρbar : Completion (WithSemimetric ρ₀) × Completion (WithSemimetric ρ₀) → ℝ :=
    Function.uncurry (Completion.extension₂ fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val)
  have hρp : ρbar p = 0 := by
    have h1 := ((UniformContinuous.continuous (Completion.uniformContinuous_extension₂
      (f := fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val))).tendsto p).comp hlim
    have h2 : Tendsto (fun n ↦ ρbar (seq (φ n))) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      · dsimp only [ρbar, seq, Function.uncurry_apply_pair]
        rw [Completion.extension₂_coe_coe hρuc]
        linarith [hρ0 (s (φ n)), hρsymm (s (φ n)) (t (φ n)), hρtri (s (φ n)) (t (φ n)) (s (φ n))]
      · dsimp only [ρbar, seq, Function.uncurry_apply_pair]
        rw [Completion.extension₂_coe_coe hρuc]
        simpa [one_div] using (hρst (φ n)).le
    exact tendsto_nhds_unique h1 h2
  have hdiff_lim : Tendsto (fun n ↦ |z (s (φ n)) - z (t (φ n))|) atTop (𝓝 0) := by
    have hcont : Continuous (fun q : Completion (WithSemimetric ρ₀) ×
        Completion (WithSemimetric ρ₀) ↦
        |Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) q.1 -
          Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) q.2|) :=
      ((Completion.continuous_extension.comp continuous_fst).sub
        (Completion.continuous_extension.comp continuous_snd)).abs
    have h0 := (hcont.tendsto p).comp hlim
    simp only [Function.comp_def, seq, Completion.extension_coe hzuc, hzeq p hρp, sub_self,
      abs_zero] at h0
    exact h0
  exact (ge_of_tendsto hdiff_lim (.of_forall fun n ↦ hge (φ n))).not_gt hε

/-- **Concentration on `UC(T, ρ)` for a tight finite Borel measure.** Let `L` be a tight finite
Borel measure on `ℓ^∞(T)` and `ρ` a semimetric on `T`. Suppose there exists `c > 0` such that
`c ≤ L {z | ρ s t ≤ |z s - z t|}` whenever `0 < ρ s t`, and for all `ε > 0` and `η > 0` there
exists `δ > 0` such that `L {z | ε ≤ |z s - z t|} ≤ η` whenever `ρ s t < δ`. Then
`L (UC(T, ρ))ᶜ = 0`. -/
theorem measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet
    {L : Measure (BoundedFn T)} [IsFiniteMeasure L] (hL : IsTightMeasureSet {L})
    {ρ : T → T → ℝ} (hρ0 : ∀ t, ρ t t = 0) (hρsymm : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ r s t, ρ r t ≤ ρ r s + ρ s t)
    (hlow : ∃ c > 0, ∀ s t, 0 < ρ s t → c ≤ L {z | ρ s t ≤ |z s - z t|})
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η) :
    L (uniformContinuousSet ρ)ᶜ = 0 := by
  obtain ⟨ρ₀, hρ₀0, hρ₀symm, hρ₀tri, htb₀, hUC₀⟩ := exists_semimetric_of_isTightMeasureSet hL
  let : PseudoMetricSpace (WithSemimetric ρ₀) :=
    pseudoMetricSpaceWithSemimetric hρ₀0 hρ₀symm hρ₀tri
  have htb_univ : TotallyBounded (univ : Set (WithSemimetric ρ₀)) :=
    Metric.totallyBounded_iff.2 fun δ hδ ↦ by
      obtain ⟨S, hS⟩ := htb₀ δ hδ
      refine ⟨WithSemimetric.mk '' (S : Set T), S.finite_toSet.image _, fun x _ ↦ ?_⟩
      obtain ⟨s, hsS, hst⟩ := hS x.val
      exact mem_iUnion₂.2 ⟨⟨s⟩, mem_image_of_mem _ hsS, by
        rw [Metric.mem_ball, dist_comm]
        exact hst⟩
  have : CompactSpace (Completion (WithSemimetric ρ₀)) := by
    refine isCompact_univ_iff.1 (isCompact_iff_totallyBounded_isComplete.2 ⟨?_, isComplete_univ⟩)
    rw [← (Completion.denseRange_coe (X := WithSemimetric ρ₀)).closure_eq, ← image_univ]
    exact (htb_univ.image (Completion.uniformContinuous_coe (WithSemimetric ρ₀))).closure
  have hρuc : UniformContinuous₂ (fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val) :=
    uniformContinuous₂_of_uniformContinuousSet (fun _ _ ↦ rfl) hUC₀ hρsymm hρtri hlow
  let E : Set (Completion (WithSemimetric ρ₀) × Completion (WithSemimetric ρ₀)) :=
    {p | Completion.extension₂ (fun a b : WithSemimetric ρ₀ ↦ ρ a.val b.val) p.1 p.2 = 0}
  obtain ⟨E₀, hE₀sub, hE₀c, hE₀dense⟩ :=
    (IsSeparable.of_separableSpace E).exists_countable_dense_subset
  let N : Set (BoundedFn T) := ⋃ p ∈ E₀, {z : BoundedFn T | z ∈ uniformContinuousSet ρ₀ ∧
    Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) p.1 ≠
      Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) p.2}
  have hNnull : L N = 0 := (measure_biUnion_null_iff hE₀c).2 fun p hp ↦
    measure_ext_ne_eq_zero_of_extension₂_eq_zero (fun _ _ ↦ rfl) hprob hρuc (hE₀sub hp)
  refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null hUC₀ hNnull)
  by_contra hgood
  rw [mem_union, not_or, mem_compl_iff, not_not] at hgood
  obtain ⟨hzUC₀, hzN⟩ := hgood
  refine hz (mem_uniformContinuousSet_of_extension_eq_on_zero (fun _ _ ↦ rfl)
    hρ0 hρsymm hρtri hρuc hzUC₀ fun p hp ↦ ?_)
  have hcl : IsClosed {q : Completion (WithSemimetric ρ₀) × Completion (WithSemimetric ρ₀) |
      Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) q.1 =
        Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) q.2} :=
    isClosed_eq (Completion.continuous_extension.comp continuous_fst)
      (Completion.continuous_extension.comp continuous_snd)
  have hE₀eq : E₀ ⊆ {q | Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) q.1 =
      Completion.extension (fun x : WithSemimetric ρ₀ ↦ z x.val) q.2} := fun q hq ↦ by
    by_contra hne
    exact hzN (mem_biUnion hq ⟨hzUC₀, hne⟩)
  exact (closure_minimal hE₀eq hcl) (hE₀dense hp)

/-! ### Intrinsic `L²` increment semimetric on `ℓ^∞(T)` -/

/-- **Triangle inequality for the `L²` increment semimetric on `ℓ^∞(T)`.** If the increments
`z ↦ z r - z s` and `z ↦ z s - z t` lie in `L²(L)`, then
`√(∫ (z r - z t)² dL) ≤ √(∫ (z r - z s)² dL) + √(∫ (z s - z t)² dL)`. -/
theorem sqrt_integral_sq_sub_triangle {L : Measure (BoundedFn T)} {r s t : T}
    (hrs : MemLp (fun z : BoundedFn T ↦ z r - z s) 2 L)
    (hst : MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L) :
    √(∫ z, (z r - z t) ^ 2 ∂L) ≤ √(∫ z, (z r - z s) ^ 2 ∂L) + √(∫ z, (z s - z t) ^ 2 ∂L) := by
  simpa only [Pi.add_apply, sub_add_sub_cancel, Real.norm_eq_abs, sq_abs] using
    hrs.sqrt_integral_norm_add_sq_le hst

/-- Probability equicontinuity with respect to `√(∫ (z s - z t)² dL)` for increments in `L²(L)`,
by Chebyshev's inequality. -/
private theorem measure_abs_sub_le_of_memLp {L : Measure (BoundedFn T)}
    (h2 : ∀ s t : T, MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ s t, √(∫ z, (z s - z t) ^ 2 ∂L) < δ → L {z | ε ≤ |z s - z t|} ≤ η := by
  obtain ⟨η', -, hη'pos, hη'le⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  replace hη'pos : 0 < η' := ENNReal.ofReal_pos.1 hη'pos
  refine ⟨ε * √η', by positivity, fun s t hlt ↦ ?_⟩
  have hsq_int : Integrable (fun z : BoundedFn T ↦ |z s - z t| ^ 2) L := by
    simpa only [sq_abs] using (h2 s t).integrable_sq
  have hcheb : L {z | ε ≤ |z s - z t|} ≤ ENNReal.ofReal ((∫ z, (z s - z t) ^ 2 ∂L) / ε ^ 2) := by
    simpa only [sq_abs] using meas_ge_le_integral_sq_div_sq hsq_int hε
  have hint_le : ∫ z, (z s - z t) ^ 2 ∂L ≤ ε ^ 2 * η' := by
    have h0 : 0 ≤ ∫ z, (z s - z t) ^ 2 ∂L := integral_nonneg fun _ ↦ sq_nonneg _
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hlt.le
    rw [Real.mul_self_sqrt h0] at hmul
    calc ∫ z, (z s - z t) ^ 2 ∂L ≤ (ε * √η') * (ε * √η') := hmul
      _ = ε ^ 2 * (√η' * √η') := by ring
      _ = ε ^ 2 * η' := by rw [Real.mul_self_sqrt hη'pos.le]
  exact hcheb.trans <| (ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (sq_pos_of_pos hε)).2 (by linarith))).trans hη'le.le

/-- **Concentration on `UC(T, ρ)` for a tight finite Borel measure with `L²` increments.** If `L`
is a tight finite Borel measure on `ℓ^∞(T)` whose increments `z ↦ z s - z t` lie in `L²(L)` and
have a uniform lower tail at scale `ρ(s, t) = √(∫ (z s - z t)² dL)`, then `L (UC(T, ρ))ᶜ = 0`. -/
theorem measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_memLp
    {L : Measure (BoundedFn T)} [IsFiniteMeasure L] (hL : IsTightMeasureSet {L})
    (h2 : ∀ s t : T, MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L)
    (hlow : ∃ c > 0, ∀ s t, 0 < √(∫ z, (z s - z t) ^ 2 ∂L) →
      c ≤ L {z | √(∫ z, (z s - z t) ^ 2 ∂L) ≤ |z s - z t|}) :
    L (uniformContinuousSet fun s t ↦ √(∫ z, (z s - z t) ^ 2 ∂L))ᶜ = 0 :=
  measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet hL
    (fun t ↦ by simp)
    (fun s t ↦ by congr 1; exact integral_congr_ae (.of_forall fun z ↦ by ring))
    (fun r s t ↦ sqrt_integral_sq_sub_triangle (h2 r s) (h2 s t))
    hlow
    (fun _ hε _ hη ↦ measure_abs_sub_le_of_memLp h2 hε hη)

end TauCeti.BoundedFn
