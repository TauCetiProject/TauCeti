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
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.MeasureTheory.Measure.LocallyNull
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Tight Borel measures on `ℓ^∞(T)` and intrinsic semimetrics

Every tight Borel measure `L` on `ℓ^∞(T)` is concentrated on the closed separable subspace
`TauCeti.BoundedFn.uniformContinuousSubmodule ρ` of bounded `ρ`-uniformly continuous functions for
some totally bounded semimetric `ρ` on `T`
(`TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`).
For any finite Borel measure concentrated on `UC(T, ρ)`, the closures of the modulus events
`{∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}` have measure tending to `0`
(`TauCeti.BoundedFn.tendsto_measure_closure_modulus_zero`).

When the increments `z ↦ z s - z t` of a tight Borel measure `L` have a uniform lower tail at scale
`ρ s t`, `(T, ρ)` is itself totally bounded
(`TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_le_measure`). Whenever the increments of
a tight Borel measure `L` are equicontinuous in `L`-probability with respect to `ρ : T → T → ℝ`,
`L` is concentrated on `UC(T, ρ)`
(`TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet`). In
particular, when the increments lie in `L²(L)`, the canonical distance
`ρ = TauCeti.canonicalDist (fun t z ↦ z t) L` satisfies `L`-probability equicontinuity via
Chebyshev's inequality, yielding concentration on `UC(T, ρ)` via
`TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_memLp`.

## Main results

* `TauCeti.BoundedFn.tendsto_measure_closure_modulus_zero`: for a finite Borel measure concentrated
  on `UC(T, ρ)`, the closures of the modulus events have measure tending to `0`.
* `TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`: every tight Borel measure on `ℓ^∞(T)`
  is concentrated on `UC(T, ρ)` for some totally bounded semimetric `ρ` on `T`.
* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_le_measure`: total boundedness of
  `(T, ρ)` from tightness of `L` and a uniform lower tail at scale `ρ s t`.
* `TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet`:
  concentration of a tight Borel measure `L` on `UC(T, ρ)` from equicontinuity in `L`-probability.
*
  `TauCeti.BoundedFn.measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_memLp`:
  concentration on `UC(T, ρ)` for a tight Borel measure with `L²` increments for
  `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Theorem 18.14 and Lemma 18.15, pp. 261–263.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.5, Theorem 1.5.7, p. 36.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.BoundedFn

variable {T : Type*}

/-! ### Modulus events and existence of a totally bounded semimetric -/

/-- For a finite Borel measure `L` on `ℓ^∞(T)` concentrated on `UC(T, ρ)` and any `ε > 0`, the
closures of the modulus events `{z | ∃ s t, ρ s t < (k + 1)⁻¹ ∧ ε < |z s - z t|}` have
`L`-measure tending to `0`. -/
theorem tendsto_measure_closure_modulus_zero {L : Measure (BoundedFn T)} [IsFiniteMeasure L]
    {ρ : T → T → ℝ} (hUC : L (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ L (closure
      {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|})) atTop (𝓝 0) := by
  let F : ℕ → Set (BoundedFn T) := fun k ↦
    closure {z : BoundedFn T | ∃ s t, ρ s t < ((k : ℝ) + 1)⁻¹ ∧ ε < |z s - z t|}
  have hFanti : Antitone F := fun k₁ k₂ hk ↦ closure_mono fun z ⟨s, t, hst, hgt⟩ ↦
    ⟨s, t, hst.trans_le (by simpa only [one_div] using Nat.one_div_le_one_div (α := ℝ) hk), hgt⟩
  have hFinter : (⋂ k, F k) ⊆ (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ := by
    intro z hz hUCz
    obtain ⟨δ, hδ, hst⟩ :=
      (mem_uniformContinuousSubmodule_iff.1 (SetLike.mem_coe.1 hUCz)) (ε / 2) (half_pos hε)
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
      L (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ = 0 := by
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
  · have htb_range : TotallyBounded (range φ) := by
      refine (isCompact_univ_pi fun n ↦
        ArzelaAscoli.isCompact_closure_range_of_equicontinuous (f := fun t ↦ φ t n)
          (LipschitzWith.uniformEquicontinuous (fun t (z : K n) ↦ z.val t) 1 fun t ↦ by
            simpa only [mul_one, Function.comp_def] using
              (lp.lipschitzWith_one_eval ∞ t).comp (LipschitzWith.subtypeVal (K n))).equicontinuous
          fun z ↦ ⟨Metric.closedBall 0 ‖z.val‖, isCompact_closedBall 0 ‖z.val‖, fun t ↦ by
            simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hφ] using
              lp.infty_abs_apply_le_norm z.val t⟩).totallyBounded.subset ?_
      rintro _ ⟨t, rfl⟩ n _
      exact subset_closure ⟨t, rfl⟩
    obtain ⟨u, hufin, hcov⟩ := Metric.totallyBounded_range_iff.1 htb_range δ hδ
    refine ⟨hufin.toFinset, fun t ↦ ?_⟩
    obtain ⟨s, hs, hts⟩ := hcov t
    exact ⟨s, hufin.mem_toFinset.2 hs, by rw [hdist, dist_comm]; exact hts⟩
  · refine measure_mono_null (compl_subset_compl.2 ?_) (hKcar L rfl)
    intro z hz
    rw [SetLike.mem_coe, mem_uniformContinuousSubmodule_iff]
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

/-- **Concentration on `UC(T, ρ)` for a tight Borel measure.** Let `L` be a tight Borel measure on
`ℓ^∞(T)` and `ρ : T → T → ℝ`. Suppose that for all `ε > 0` and `η > 0` there exists `δ > 0` such
that `L {z | ε ≤ |z s - z t|} ≤ η` whenever `ρ s t < δ`. Then `L (UC(T, ρ))ᶜ = 0`. -/
theorem measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet
    {L : Measure (BoundedFn T)} (hL : IsTightMeasureSet {L}) {ρ : T → T → ℝ}
    (hprob : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → L {z | ε ≤ |z s - z t|} ≤ η) :
    L (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ = 0 := by
  obtain ⟨K, hKc, -, hKcar⟩ := hL.exists_seq_isCompact_measure_compl_le
  let A : Set (BoundedFn T) := ⋃ n, K n
  let s : Set (BoundedFn T) := A ∩ (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ
  have : SeparableSpace A :=
    (isSeparable_iUnion.2 fun n ↦ (hKc n).totallyBounded.isSeparable).separableSpace
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  have hsL : IsLindelof s := by
    simpa only [s, Subtype.image_preimage_coe] using
      (HereditarilyLindelofSpace.isLindelof
        (((↑) : A → BoundedFn T) ⁻¹' (uniformContinuousSubmodule ρ : Set (BoundedFn T))ᶜ)).image
        continuous_subtypeVal
  have hs_null : L s = 0 := by
    simpa only [image_id] using
      TauCeti.measure_image_null_of_locally_null (f := id) hsL fun z₀ hz₀ ↦ by
        have hnot : ¬∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z₀ s - z₀ t| < ε :=
          fun h ↦ hz₀.2 (SetLike.mem_coe.2 (mem_uniformContinuousSubmodule_iff.2 h))
        push Not at hnot
        obtain ⟨ε, hε, hfail⟩ := hnot
        refine ⟨Metric.ball z₀ (ε / 4),
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ (by positivity)), ?_⟩
        rw [image_id]
        refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun η hη ↦ ?_)
        rw [zero_add]
        obtain ⟨δ, hδ, hδle⟩ := hprob (ε / 2) (half_pos hε) η hη
        obtain ⟨a, b, hab, hgt⟩ := hfail δ hδ
        refine (measure_mono fun z hz ↦ ?_).trans (hδle a b hab)
        rw [Metric.mem_ball, dist_eq_norm] at hz
        simp only [mem_ofPred_eq]
        linarith [lp.infty_abs_apply_sub_apply_le z₀ z a b, norm_sub_rev z z₀]
  refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null (hKcar L rfl) hs_null)
  by_cases hzA : z ∈ A
  · exact Or.inr ⟨hzA, hz⟩
  · exact Or.inl hzA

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

/-- **Concentration on `UC(T, ρ)` for a tight Borel measure with `L²` increments.** If `L` is a
tight Borel measure on `ℓ^∞(T)` whose increments `z ↦ z s - z t` lie in `L²(L)`, then
`L (UC(T, ρ))ᶜ = 0` for `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`. -/
theorem measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet_of_memLp
    {L : Measure (BoundedFn T)} (hL : IsTightMeasureSet {L})
    (h2 : ∀ s t : T, MemLp (fun z : BoundedFn T ↦ z s - z t) 2 L) :
    L (uniformContinuousSubmodule (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L) :
      Set (BoundedFn T))ᶜ = 0 :=
  measure_uniformContinuousSubmodule_compl_eq_zero_of_isTightMeasureSet hL
    fun _ hε _ hη ↦ measure_abs_sub_le_of_memLp h2 hε hη

end TauCeti.BoundedFn
