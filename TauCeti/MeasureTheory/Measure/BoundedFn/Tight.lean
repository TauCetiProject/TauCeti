/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic
public import TauCeti.Probability.RandomField.CanonicalDist

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.PiNat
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
particular, when the increments lie in `L²(L)`, the canonical distance
`ρ = TauCeti.canonicalDist (fun t z ↦ z t) L` satisfies the triangle inequality
(`TauCeti.canonicalDist_triangle_of_memLp`) and `L`-probability equicontinuity via Chebyshev's
inequality, yielding concentration on `UC(T, ρ)` from a lower tail bound alone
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
* `TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_memLp`:
  concentration on `UC(T, ρ)` for a tight finite Borel measure with `L²` increments and a uniform
  lower tail at scale `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`.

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
    linarith [lp.infty_abs_apply_sub_apply_le w z s t, norm_sub_rev z w, hst s t (hρst.trans hk)]
  rw [← measure_mono_null hFinter hUC]
  exact tendsto_measure_iInter_atTop (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
    hFanti ⟨0, measure_ne_top L _⟩

/-- **Every tight Borel measure on `ℓ^∞(T)` is concentrated on `UC(T, ρ)` for a totally bounded
semimetric `ρ`.** -/
theorem exists_semimetric_of_isTightMeasureSet {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L}) :
    ∃ ρ : T → T → ℝ, (∀ t, ρ t t = 0) ∧ (∀ s t, ρ s t = ρ t s) ∧
      (∀ r s t, ρ r t ≤ ρ r s + ρ s t) ∧
      (∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ) ∧
      L (uniformContinuousSet ρ)ᶜ = 0 := by
  classical
  obtain ⟨K, hKc, -, hKcar⟩ := hL.exists_seq_isCompact_measure_compl_le
  have (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.1 (hKc n)
  let φ (t : T) (n : ℕ) : C(K n, ℝ) :=
    ⟨fun z ↦ z.val t, (lp.evalCLM ℝ (fun _ : T ↦ ℝ) ∞ t).continuous.comp continuous_subtypeVal⟩
  have hφ (t : T) (n : ℕ) (z : K n) : φ t n z = z.val t := rfl
  let : PseudoMetricSpace (∀ n : ℕ, C(K n, ℝ)) := PiCountable.pseudoMetricSpace
  let : PseudoMetricSpace T := PseudoMetricSpace.induced φ inferInstance
  have hdist (s t : T) : dist s t = dist (φ s) (φ t) := rfl
  refine ⟨dist, dist_self, dist_comm, dist_triangle, fun δ hδ ↦ ?_, ?_⟩
  · have htb_fac (n : ℕ) : TotallyBounded (range fun t : T ↦ φ t n) :=
      Metric.totallyBounded_iff.2 fun r hr ↦ by
        obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_totallyBounded (hKc n).totallyBounded
          (half_pos hr)
        refine ⟨(fun s ↦ φ s n) '' (S : Set T), S.finite_toSet.image _, ?_⟩
        rintro _ ⟨t, rfl⟩
        obtain ⟨s, hsS, hst⟩ := hS t
        refine mem_iUnion₂.2 ⟨φ s n, mem_image_of_mem _ hsS, Metric.mem_ball.2 ?_⟩
        refine ((ContinuousMap.dist_le (half_pos hr).le).2 fun z ↦ ?_).trans_lt (half_lt_self hr)
        rw [Real.dist_eq, hφ, hφ, abs_sub_comm]
        exact (hst z.val z.property).le
    have htb_range : TotallyBounded (range φ) := by
      refine (isCompact_univ_pi fun n ↦ isCompact_iff_totallyBounded_isComplete.2
        ⟨(htb_fac n).closure, isClosed_closure.isComplete⟩).totallyBounded.subset ?_
      rintro _ ⟨t, rfl⟩ n _
      exact subset_closure ⟨t, rfl⟩
    obtain ⟨u, hu, hufin, hcov⟩ := Metric.finite_approx_of_totallyBounded htb_range δ hδ
    choose g hg using fun y : u ↦ hu y.property
    have := hufin.fintype
    refine ⟨Finset.univ.image g, fun t ↦ ?_⟩
    obtain ⟨y, hyu, hty⟩ := mem_iUnion₂.1 (hcov ⟨t, rfl⟩)
    refine ⟨g ⟨y, hyu⟩, Finset.mem_image_of_mem g (Finset.mem_univ _), ?_⟩
    rw [Metric.mem_ball, dist_comm] at hty
    rwa [hdist, hg ⟨y, hyu⟩]
  · refine measure_mono_null (compl_subset_compl.2 ?_) (hKcar L rfl)
    intro z hz
    rw [mem_uniformContinuousSet_iff]
    intro ε hε
    obtain ⟨n, hzn⟩ := mem_iUnion.1 hz
    refine ⟨min (2⁻¹ ^ Encodable.encode n) ε, lt_min (by positivity) hε, fun s t hst ↦ ?_⟩
    rw [hdist] at hst
    have hle := PiCountable.dist_le_dist_pi_of_dist_lt (x := φ s) (y := φ t) (i := n)
      (hst.trans_le (min_le_left _ _))
    have hcoe := ContinuousMap.dist_apply_le_dist (f := φ s n) (g := φ t n) ⟨z, hzn⟩
    rw [Real.dist_eq, hφ, hφ] at hcoe
    exact (hcoe.trans hle).trans_lt (hst.trans_le (min_le_right _ _))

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

/-- If `L` is finite and concentrated on `UC(T, dist)` and has a uniform lower tail at scale
`ρ s t` for a symmetric `ρ` satisfying the triangle inequality, then `ρ` is uniformly continuous as
a two-variable map on `T`. -/
private theorem uniformContinuous₂_of_uniformContinuousSet {L : Measure (BoundedFn T)}
    [IsFiniteMeasure L] [PseudoMetricSpace T] {ρ : T → T → ℝ}
    (hUC₀ : L (uniformContinuousSet (dist : T → T → ℝ))ᶜ = 0)
    (hρsymm : ∀ s t, ρ s t = ρ t s) (hρtri : ∀ r s t, ρ r t ≤ ρ r s + ρ s t)
    (hlow : ∃ c > 0, ∀ s t, 0 < ρ s t → c ≤ L {z | ρ s t ≤ |z s - z t|}) :
    UniformContinuous₂ ρ := by
  obtain ⟨c, hc, hle⟩ := hlow
  rw [UniformContinuous₂, Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_measure_closure_modulus_zero hUC₀
    (by positivity : 0 < ε / 4)).eventually (gt_mem_nhds hc)).exists
  have hsmall (s t : T) (hst : dist s t < ((k : ℝ) + 1)⁻¹) : ρ s t < ε / 2 := by
    by_contra! hge
    have hsub : {z : BoundedFn T | ρ s t ≤ |z s - z t|} ⊆
        closure {z : BoundedFn T | ∃ s' t', dist s' t' < ((k : ℝ) + 1)⁻¹ ∧ ε / 4 < |z s' - z t'|} :=
      fun z hz ↦ subset_closure ⟨s, t, hst, (by linarith : ε / 4 < ε / 2).trans_le (hge.trans hz)⟩
    exact ((measure_mono hsub).trans_lt hk).not_ge (hle s t ((half_pos hε).trans_le hge))
  refine ⟨((k : ℝ) + 1)⁻¹, by positivity, fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq
  have h1 : ρ p₁ q₁ < ε / 2 := hsmall _ _ hpq.1
  have h2 : ρ p₂ q₂ < ε / 2 := hsmall _ _ hpq.2
  have hdiff : |ρ p₁ p₂ - ρ q₁ q₂| ≤ ρ p₁ q₁ + ρ p₂ q₂ :=
    abs_sub_le_iff.2 ⟨by linarith [hρtri p₁ q₁ p₂, hρtri q₁ q₂ p₂, hρsymm p₂ q₂],
      by linarith [hρtri q₁ p₁ q₂, hρtri p₁ p₂ q₂, hρsymm p₁ q₁]⟩
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  linarith

/-- Given sequences `(s' n)` and `(t' n)` converging in `Completion T` to `a` and `b` with
`ρ (s' n) (t' n) → 0`, the set of `z ∈ UC(T, dist)` whose extensions differ at `a, b` by at least
`2 * η` has `L`-measure `0` under `L`-probability equicontinuity. -/
private theorem measure_ext_abs_sub_ge_eq_zero
    {L : Measure (BoundedFn T)} [PseudoMetricSpace T] {ρ : T → T → ℝ}
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η)
    {a b : Completion T} {s' t' : ℕ → T}
    (hs'_lim : Tendsto (fun n ↦ (s' n : Completion T)) atTop (𝓝 a))
    (ht'_lim : Tendsto (fun n ↦ (t' n : Completion T)) atTop (𝓝 b))
    (hρ_lim : Tendsto (fun n ↦ ρ (s' n) (t' n)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    L {z : BoundedFn T | z ∈ uniformContinuousSet (dist : T → T → ℝ) ∧
      2 * η ≤ |Completion.extension (z : T → ℝ) a - Completion.extension (z : T → ℝ) b|} = 0 := by
  let B : ℕ → Set (BoundedFn T) := fun n ↦ {z : BoundedFn T | η ≤ |z (s' n) - z (t' n)|}
  have hB_tend : Tendsto (fun n ↦ L (B n)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero.2 fun τ hτ ↦ ?_
    obtain ⟨δ, hδ, hδle⟩ := hprob η hη τ hτ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hρ_lim.eventually (gt_mem_nhds hδ))
    exact ⟨N, fun n hn ↦ hδle (s' n) (t' n) (hN n hn)⟩
  have hsub : {z : BoundedFn T | z ∈ uniformContinuousSet (dist : T → T → ℝ) ∧
      2 * η ≤ |Completion.extension (z : T → ℝ) a - Completion.extension (z : T → ℝ) b|} ⊆
      ⋃ N : ℕ, ⋂ n ≥ N, B n := by
    rintro z ⟨hzUC, hge⟩
    have hzuc : UniformContinuous (z : T → ℝ) := mem_uniformContinuousSet_dist_iff.1 hzUC
    have hlim : Tendsto (fun n ↦ |z (s' n) - z (t' n)|) atTop
        (𝓝 |Completion.extension (z : T → ℝ) a - Completion.extension (z : T → ℝ) b|) := by
      have h1 := ((Completion.continuous_extension (f := (z : T → ℝ))).tendsto a).comp hs'_lim
      have h2 := ((Completion.continuous_extension (f := (z : T → ℝ))).tendsto b).comp ht'_lim
      simpa only [Function.comp_def, Completion.extension_coe hzuc] using (h1.sub h2).abs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (show η < _ by linarith)))
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn ↦ (hN n hn).le⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N ↦ ?_)
  exact nonpos_iff_eq_zero.1 <| ge_of_tendsto hB_tend <| eventually_atTop.2
    ⟨N, fun n hn ↦ measure_mono (iInter₂_subset n hn)⟩

/-- Suppose `ρ` is uniformly continuous in two variables on a pseudometric space `T` and
`L`-probability equicontinuity holds. Then for any fixed pair `(a, b)` in `Completion T` where the
continuous extension of `ρ` vanishes, the set of `z ∈ UC(T, dist)` whose continuous extensions
differ at `a` and `b` is `L`-null. -/
private theorem measure_ext_ne_eq_zero_of_extension₂_eq_zero
    {L : Measure (BoundedFn T)} [PseudoMetricSpace T] {ρ : T → T → ℝ}
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η)
    (hρuc : UniformContinuous₂ ρ) {a b : Completion T}
    (hab : Completion.extension₂ ρ a b = 0) :
    L {z : BoundedFn T | z ∈ uniformContinuousSet (dist : T → T → ℝ) ∧
      Completion.extension (z : T → ℝ) a ≠ Completion.extension (z : T → ℝ) b} = 0 := by
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.1
    ((Completion.denseRange_coe (X := T)).closure_eq ▸ mem_univ a)
  obtain ⟨t, ht_mem, ht_lim⟩ := mem_closure_iff_seq_limit.1
    ((Completion.denseRange_coe (X := T)).closure_eq ▸ mem_univ b)
  choose s' hs' using hs_mem
  choose t' ht' using ht_mem
  have hs'_lim : Tendsto (fun n ↦ (s' n : Completion T)) atTop (𝓝 a) := by
    simpa only [hs'] using hs_lim
  have ht'_lim : Tendsto (fun n ↦ (t' n : Completion T)) atTop (𝓝 b) := by
    simpa only [ht'] using ht_lim
  have hρ_lim : Tendsto (fun n ↦ ρ (s' n) (t' n)) atTop (𝓝 0) := by
    have hcont : Continuous (Function.uncurry (Completion.extension₂ ρ)) :=
      UniformContinuous.continuous (Completion.uniformContinuous_extension₂ ρ)
    have := (hcont.tendsto (a, b)).comp (hs'_lim.prodMk_nhds ht'_lim)
    simpa only [Function.comp_def, Function.uncurry_apply_pair,
      Completion.extension₂_coe_coe hρuc, hab] using this
  refine measure_mono_null (fun z ⟨hzUC, hne⟩ ↦ ?_) (measure_iUnion_null fun m : ℕ ↦
    measure_ext_abs_sub_ge_eq_zero hprob hs'_lim ht'_lim hρ_lim
      (η := ((m : ℝ) + 1)⁻¹) (by positivity))
  have hpos : 0 < |Completion.extension (z : T → ℝ) a - Completion.extension (z : T → ℝ) b| :=
    abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hpos)
  rw [one_div] at hm
  exact mem_iUnion.2 ⟨m, hzUC, by linarith⟩

/-- For a semimetric `ρ` that is uniformly continuous in two variables on a pseudometric space `T`,
if `Completion T` is compact and a function `z ∈ UC(T, dist)` has continuous extension respecting
the zero set of the extended `ρ`, then `z ∈ UC(T, ρ)`. -/
private theorem mem_uniformContinuousSet_of_extension_eq_on_zero
    [PseudoMetricSpace T] [CompactSpace (Completion T)] {ρ : T → T → ℝ}
    (hρ0 : ∀ t, ρ t t = 0) (hρsymm : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ r s t, ρ r t ≤ ρ r s + ρ s t) (hρuc : UniformContinuous₂ ρ)
    {z : BoundedFn T} (hzUC₀ : z ∈ uniformContinuousSet (dist : T → T → ℝ))
    (hzeq : ∀ p : Completion T × Completion T, Completion.extension₂ ρ p.1 p.2 = 0 →
      Completion.extension (z : T → ℝ) p.1 = Completion.extension (z : T → ℝ) p.2) :
    z ∈ uniformContinuousSet ρ := by
  have hzuc : UniformContinuous (z : T → ℝ) := mem_uniformContinuousSet_dist_iff.1 hzUC₀
  by_contra hnot
  rw [mem_uniformContinuousSet_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose s t hρst hge using fun n : ℕ ↦ hbad ((n : ℝ) + 1)⁻¹ (by positivity)
  let seq : ℕ → Completion T × Completion T := fun n ↦ ((s n : Completion T), (t n : Completion T))
  obtain ⟨p, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ mem_univ _)
  let ρbar : Completion T × Completion T → ℝ := Function.uncurry (Completion.extension₂ ρ)
  have hρp : ρbar p = 0 := by
    have h1 := ((UniformContinuous.continuous (Completion.uniformContinuous_extension₂ ρ)).tendsto
      p).comp hlim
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
    have hcont : Continuous (fun q : Completion T × Completion T ↦
        |Completion.extension (z : T → ℝ) q.1 - Completion.extension (z : T → ℝ) q.2|) :=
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
  let : PseudoMetricSpace T :=
    { dist := ρ₀, dist_self := hρ₀0, dist_comm := hρ₀symm, dist_triangle := hρ₀tri }
  have htb_univ : TotallyBounded (univ : Set T) :=
    Metric.totallyBounded_iff.2 fun δ hδ ↦ by
      obtain ⟨S, hS⟩ := htb₀ δ hδ
      refine ⟨(S : Set T), S.finite_toSet, fun x _ ↦ ?_⟩
      obtain ⟨s, hsS, hst⟩ := hS x
      exact mem_iUnion₂.2 ⟨s, hsS, by rw [Metric.mem_ball, dist_comm]; exact hst⟩
  have : CompactSpace (Completion T) := by
    refine isCompact_univ_iff.1 (isCompact_iff_totallyBounded_isComplete.2 ⟨?_, isComplete_univ⟩)
    rw [← (Completion.denseRange_coe (X := T)).closure_eq, ← image_univ]
    exact (htb_univ.image (Completion.uniformContinuous_coe T)).closure
  have hρuc : UniformContinuous₂ ρ :=
    uniformContinuous₂_of_uniformContinuousSet hUC₀ hρsymm hρtri hlow
  let E : Set (Completion T × Completion T) := {p | Completion.extension₂ ρ p.1 p.2 = 0}
  obtain ⟨E₀, hE₀sub, hE₀c, hE₀dense⟩ :=
    (IsSeparable.of_separableSpace E).exists_countable_dense_subset
  let N : Set (BoundedFn T) := ⋃ p ∈ E₀, {z : BoundedFn T |
    z ∈ uniformContinuousSet (dist : T → T → ℝ) ∧
    Completion.extension (z : T → ℝ) p.1 ≠ Completion.extension (z : T → ℝ) p.2}
  have hNnull : L N = 0 := (measure_biUnion_null_iff hE₀c).2 fun p hp ↦
    measure_ext_ne_eq_zero_of_extension₂_eq_zero hprob hρuc (hE₀sub hp)
  refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null hUC₀ hNnull)
  by_contra hgood
  rw [mem_union, not_or, mem_compl_iff, not_not] at hgood
  obtain ⟨hzUC₀, hzN⟩ := hgood
  refine hz (mem_uniformContinuousSet_of_extension_eq_on_zero
    hρ0 hρsymm hρtri hρuc hzUC₀ fun p hp ↦ ?_)
  have hcl : IsClosed {q : Completion T × Completion T |
      Completion.extension (z : T → ℝ) q.1 = Completion.extension (z : T → ℝ) q.2} :=
    isClosed_eq (Completion.continuous_extension.comp continuous_fst)
      (Completion.continuous_extension.comp continuous_snd)
  have hE₀eq : E₀ ⊆ {q | Completion.extension (z : T → ℝ) q.1 =
      Completion.extension (z : T → ℝ) q.2} := fun q hq ↦ by
    by_contra hne
    exact hzN (mem_biUnion hq ⟨hzUC₀, hne⟩)
  exact (closure_minimal hE₀eq hcl) (hE₀dense hp)

/-! ### Intrinsic `L²` increment semimetric on `ℓ^∞(T)` -/

/-- Probability equicontinuity with respect to `canonicalDist (fun t z ↦ z t) L` for increments in
`L²(L)`, by Chebyshev's inequality. -/
private theorem measure_abs_sub_le_of_memLp {L : Measure (BoundedFn T)}
    (h2 : ∀ s t : T, MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ s t, canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t < δ →
      L {z | ε ≤ |z s - z t|} ≤ η := by
  obtain ⟨η', -, hη'pos, hη'le⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  replace hη'pos : 0 < η' := ENNReal.ofReal_pos.1 hη'pos
  refine ⟨ε * √η', by positivity, fun s t hlt ↦ ?_⟩
  have hsq_int : Integrable (fun z : BoundedFn T ↦ |z s - z t| ^ 2) L := by
    simpa only [sq_abs] using (h2 s t).integrable_sq
  have hcheb : L {z | ε ≤ |z s - z t|} ≤
      ENNReal.ofReal (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ^ 2 / ε ^ 2) := by
    rw [canonicalDist_sq]
    simpa only [sq_abs] using meas_ge_le_integral_sq_div_sq hsq_int hε
  have hsq_le : canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ^ 2 ≤ ε ^ 2 * η' := by
    calc canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ^ 2
        ≤ (ε * √η') ^ 2 :=
          pow_le_pow_left₀ (canonicalDist_nonneg ..) hlt.le 2
      _ = ε ^ 2 * η' := by rw [mul_pow, Real.sq_sqrt hη'pos.le]
  exact hcheb.trans <| (ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (sq_pos_of_pos hε)).2 (by linarith))).trans hη'le.le

/-- **Concentration on `UC(T, ρ)` for a tight finite Borel measure with `L²` increments.** If `L`
is a tight finite Borel measure on `ℓ^∞(T)` whose increments `z ↦ z s - z t` lie in `L²(L)` and
have a uniform lower tail at scale `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`, then
`L (UC(T, ρ))ᶜ = 0`. -/
theorem measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_memLp
    {L : Measure (BoundedFn T)} [IsFiniteMeasure L] (hL : IsTightMeasureSet {L})
    (h2 : ∀ s t : T, MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L)
    (hlow : ∃ c > 0, ∀ s t, 0 < canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t →
      c ≤ L {z | canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ≤ |z s - z t|}) :
    L (uniformContinuousSet (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L))ᶜ = 0 :=
  measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet hL
    (canonicalDist_self _ L)
    (canonicalDist_comm _ L)
    (fun r s t ↦ canonicalDist_triangle_of_memLp (h2 r s) (h2 s t))
    hlow
    (fun _ hε _ hη ↦ measure_abs_sub_le_of_memLp h2 hε hη)

end TauCeti.BoundedFn
