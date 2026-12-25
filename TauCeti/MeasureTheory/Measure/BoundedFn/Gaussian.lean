/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.BoundedFn.WeakConvergence

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Completion

/-!
# Intrinsic semimetrics and sample-path continuity for tight Gaussian laws on `ℓ^∞(T)`

Every tight Borel measure `L` on `ℓ^∞(T)` is concentrated on `UC(T, ρ₀)` for some totally bounded
semimetric `ρ₀` on `T` (`TauCeti.BoundedFn.exists_semimetric_of_isTightMeasureSet`). When the
increments `z ↦ z s - z t` have a uniform lower tail at scale `ρ s t` and are equicontinuous in
`L`-probability with respect to a semimetric `ρ`, the index set `T` is totally bounded for `ρ`
itself and `L` is concentrated on `UC(T, ρ)`.

In particular, for a tight Borel law `L` on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are centred
Gaussian, the intrinsic standard-deviation semimetric `ρ(s, t) = √(∫ (z s - z t)² dL)` makes `T`
totally bounded and `L` is concentrated on `UC(T, ρ)` (van der Vaart, Lemma 18.15).

## Main results

* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_le_measure`: total boundedness of
  `(T, ρ)` from tightness of `L` and a uniform lower tail at scale `ρ s t`.
* `TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet`:
  concentration of a tight finite Borel measure `L` on `UC(T, ρ)` under a uniform lower tail and
  equicontinuity in `L`-probability.
* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_gaussian` and
  `TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_gaussian`: for a tight centred
  Gaussian law `L` on `ℓ^∞(T)`, `(T, ρ)` is totally bounded and `L (UC(T, ρ))ᶜ = 0` for the
  intrinsic semimetric `ρ(s, t) = √(∫ (z s - z t)² dL)`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Lemma 18.15, pp. 262–263.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace UniformSpace
open scoped ENNReal NNReal

namespace TauCeti.BoundedFn

variable {T : Type*}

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
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt_of_isCompact hKc hδ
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

/-- If `L` is finite and concentrated on `UC(T, ρ₀)` and has a uniform lower tail at scale `ρ s t`,
then `ρ` is uniformly continuous as a two-variable map on `(WithSemimetric ρ₀)`. -/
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
    have hzuc : UniformContinuous (fun x : WithSemimetric ρ₀ ↦ z x.val) :=
      Metric.uniformContinuous_iff.2 fun ε hε ↦ by
        obtain ⟨δ, hδ, hst⟩ := (mem_uniformContinuousSet_iff.1 hzUC) ε hε
        exact ⟨δ, hδ, fun x y hxy ↦ by simpa [Real.dist_eq] using hst x.val y.val (hdist x y ▸ hxy)⟩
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

/-- If `z ∈ UC(T, ρ₀)` and `ρ₀` is totally bounded, the continuous extension of `z` to the
completion of `(T, ρ₀)` agrees at any pair `(a, b)` where the extended semimetric vanishes,
for `L`-almost every `z`, provided `L`-probability equicontinuity holds. -/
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

/-- If the completion of `(T, ρ₀)` is compact and a function `z ∈ UC(T, ρ₀)` has continuous
extension respecting the zero set of the extended semimetric, then `z ∈ UC(T, ρ)`. -/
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
  have hzuc : UniformContinuous (fun x : WithSemimetric ρ₀ ↦ z x.val) :=
    Metric.uniformContinuous_iff.2 fun ε hε ↦ by
      obtain ⟨δ, hδ, hst⟩ := (mem_uniformContinuousSet_iff.1 hzUC₀) ε hε
      exact ⟨δ, hδ, fun x y hxy ↦ by simpa [Real.dist_eq] using hst x.val y.val (hdist x y ▸ hxy)⟩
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

/-- **Concentration on `UC(T, ρ)` for a tight Borel measure under lower-tail and probability
equicontinuity bounds.** -/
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

/-! ### Centred Gaussian laws on `ℓ^∞(T)` (van der Vaart, Lemma 18.15) -/

private theorem measurable_sub_eval (s t : T) : Measurable (fun z : BoundedFn T ↦ z s - z t) :=
  (((continuous_apply s).comp lp.uniformContinuous_coe.continuous).sub
    ((continuous_apply t).comp lp.uniformContinuous_coe.continuous)).measurable

/-- If the law of `z ↦ z s - z t` under `L` is `gaussianReal 0 v`, then `∫ (z s - z t)² dL = v`. -/
private theorem integral_sq_sub_eq_of_map_gaussianReal {L : Measure (BoundedFn T)} {s t : T}
    {v : ℝ≥0} (h : L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∫ z, (z s - z t) ^ 2 ∂L = (v : ℝ) := by
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  rw [← hvar, ← h,
    integral_map (measurable_sub_eval s t).aemeasurable (continuous_pow 2).aestronglyMeasurable]

/-- For a centred Gaussian law `L` on `ℓ^∞(T)`, the intrinsic standard deviation
`ρ(s, t) = √(∫ (z s - z t)² dL)` satisfies the triangle inequality (via `L²` Minkowski). -/
private theorem sqrt_integral_sq_sub_triangle {L : Measure (BoundedFn T)}
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v)
    (r s t : T) :
    √(∫ z, (z r - z t) ^ 2 ∂L) ≤ √(∫ z, (z r - z s) ^ 2 ∂L) + √(∫ z, (z s - z t) ^ 2 ∂L) := by
  have hmem (u w : T) : MemLp (fun z : BoundedFn T ↦ z u - z w) 2 L := by
    obtain ⟨v, hv⟩ := hG u w
    have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
    rwa [← hv, memLp_map_measure_iff h2.aestronglyMeasurable
      (measurable_sub_eval u w).aemeasurable] at h2
  have hnorm (u w : T) : ‖(hmem u w).toLp _‖ = √(∫ z, (z u - z w) ^ 2 ∂L) := by
    have hsq : ‖(hmem u w).toLp _‖ ^ 2 = ∫ z, (z u - z w) ^ 2 ∂L := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem u w).coeFn_toLp] with z hz
      rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm r t, ← hnorm r s, ← hnorm s t]
  have heq : (hmem r t).toLp _ = (hmem r s).toLp _ + (hmem s t).toLp _ := by
    refine Lp.ext_iff.2 ?_
    filter_upwards [(hmem r t).coeFn_toLp, Lp.coeFn_add ((hmem r s).toLp _) ((hmem s t).toLp _),
      (hmem r s).coeFn_toLp, (hmem s t).coeFn_toLp] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    ring
  rw [heq]
  exact norm_add_le _ _

/-- Uniform lower tail at scale `√(∫ (z s - z t)² dL)` for centred Gaussian increments. -/
private theorem exists_pos_le_measure_of_gaussian {L : Measure (BoundedFn T)}
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∃ c > 0, ∀ s t, 0 < √(∫ z, (z s - z t) ^ 2 ∂L) →
      c ≤ L {z | √(∫ z, (z s - z t) ^ 2 ∂L) ≤ |z s - z t|} := by
  refine ⟨gaussianReal 0 1 {x : ℝ | 1 ≤ |x|}, ?_, fun s t hpos ↦ ?_⟩
  · have hvol : volume (Ici (1 : ℝ)) ≠ 0 := by simp
    have hne : gaussianReal 0 1 (Ici (1 : ℝ)) ≠ 0 := fun h ↦
      hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    exact (pos_of_ne_zero hne).trans_le
      (measure_mono fun x hx ↦ (mem_Ici.1 hx).trans (le_abs_self x))
  · obtain ⟨v, hv⟩ := hG s t
    have hsq : ∫ z, (z s - z t) ^ 2 ∂L = (v : ℝ) := integral_sq_sub_eq_of_map_gaussianReal hv
    rw [hsq] at hpos ⊢
    have hset : MeasurableSet {x : ℝ | √(v : ℝ) ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
      have := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
      rw [mul_zero, mul_one] at this
      rw [this]
      congr 1
      ext
      exact (Real.sq_sqrt v.coe_nonneg).symm
    have hpre : (√(v : ℝ) * ·) ⁻¹' {x : ℝ | √(v : ℝ) ≤ |x|} = {x : ℝ | 1 ≤ |x|} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hpos]
      exact ⟨fun h ↦ le_of_mul_le_mul_left (by rwa [mul_one]) hpos,
        fun h ↦ by simpa only [mul_one] using mul_le_mul_of_nonneg_left h hpos.le⟩
    have hLset : L {z | √(v : ℝ) ≤ |z s - z t|} = gaussianReal 0 v {x | √(v : ℝ) ≤ |x|} := by
      rw [← hv, Measure.map_apply (measurable_sub_eval s t) hset, preimage_ofPred_eq]
    rw [hLset, hmap, Measure.map_apply (measurable_const_mul _) hset, hpre]

/-- Probability equicontinuity with respect to `√(∫ (z s - z t)² dL)` for centred Gaussian
increments, by Chebyshev's inequality. -/
private theorem measure_abs_sub_le_of_gaussian {L : Measure (BoundedFn T)}
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ s t, √(∫ z, (z s - z t) ^ 2 ∂L) < δ → L {z | ε ≤ |z s - z t|} ≤ η := by
  obtain ⟨η', hη'pos, hη'le⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η := by
    rcases eq_or_ne η ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  refine ⟨ε * √η', by positivity, fun s t hlt ↦ ?_⟩
  obtain ⟨v, hv⟩ := hG s t
  have hsq : ∫ z, (z s - z t) ^ 2 ∂L = (v : ℝ) := integral_sq_sub_eq_of_map_gaussianReal hv
  rw [hsq] at hlt
  have hv_le : (v : ℝ) ≤ ε ^ 2 * η' := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hlt.le
    rw [Real.mul_self_sqrt v.coe_nonneg] at this
    calc (v : ℝ) ≤ (ε * √η') * (ε * √η') := this
      _ = ε ^ 2 * (√η' * √η') := by ring
      _ = ε ^ 2 * η' := by rw [Real.mul_self_sqrt hη'pos.le]
  have hset : MeasurableSet {x : ℝ | ε ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hcheb : gaussianReal 0 v {x : ℝ | ε ≤ |x|} ≤ ENNReal.ofReal ((v : ℝ) / ε ^ 2) := by
    have hsub : {x : ℝ | ε ≤ |x|} ⊆ {x : ℝ | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (x ^ 2)} :=
      fun x hx ↦ ENNReal.ofReal_le_ofReal (by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ hε.le hx 2)
    have hmarkov := meas_ge_le_lintegral_div (μ := gaussianReal 0 v)
      (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp (continuous_pow 2).measurable).aemeasurable
      (ε := ENNReal.ofReal (ε ^ 2))
      (ENNReal.ofReal_pos.2 (sq_pos_of_pos hε)).ne' ENNReal.ofReal_ne_top
    have hint : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 v) = ENNReal.ofReal (v : ℝ) := by
      have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
        simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ ↦ sq_nonneg _)]
      have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
      rw [variance_eq_integral aemeasurable_id] at hvar
      simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
      exact congrArg ENNReal.ofReal hvar
    refine (measure_mono hsub).trans (hmarkov.trans ?_)
    rw [hint, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]
  calc L {z | ε ≤ |z s - z t|} = gaussianReal 0 v {x | ε ≤ |x|} := by
        rw [← hv, Measure.map_apply (measurable_sub_eval s t) hset, preimage_ofPred_eq]
    _ ≤ ENNReal.ofReal ((v : ℝ) / ε ^ 2) := hcheb
    _ ≤ ENNReal.ofReal η' :=
        ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hε)).2 (by linarith))
    _ ≤ η := hη'le

/-- **Total boundedness of the intrinsic semimetric for a tight centred Gaussian law on `ℓ^∞(T)`**
(van der Vaart, Lemma 18.15). If `L` is a tight Borel law on `ℓ^∞(T)` whose increments
`z ↦ z s - z t` are centred Gaussian, then `T` is totally bounded for
`ρ(s, t) = √(∫ (z s - z t)² dL)`. -/
theorem totallyBounded_of_isTightMeasureSet_gaussian {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, √(∫ z, (z s - z t) ^ 2 ∂L) < δ :=
  totallyBounded_of_isTightMeasureSet_of_le_measure hL (exists_pos_le_measure_of_gaussian hG)

/-- **Sample-path continuity for a tight centred Gaussian law on `ℓ^∞(T)`** (van der Vaart,
Lemma 18.15). If `L` is a tight Borel law on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are centred
Gaussian, then `L` is concentrated on `UC(T, ρ)` for the intrinsic standard-deviation semimetric
`ρ(s, t) = √(∫ (z s - z t)² dL)`. -/
theorem measure_uniformContinuousSet_compl_eq_zero_of_gaussian {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    L (uniformContinuousSet fun s t ↦ √(∫ z, (z s - z t) ^ 2 ∂L))ᶜ = 0 := by
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    obtain ⟨v, hv⟩ := hG t₀ t₀
    have : IsProbabilityMeasure L := ⟨by
      have := congrArg (fun μ : Measure ℝ ↦ μ univ) hv
      rw [Measure.map_apply (measurable_sub_eval t₀ t₀) MeasurableSet.univ, preimage_univ,
        measure_univ (μ := gaussianReal 0 v)] at this
      exact this⟩
    exact measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet hL
      (fun t ↦ by simp)
      (fun s t ↦ by congr 1; exact integral_congr_ae (.of_forall fun z ↦ by ring))
      (sqrt_integral_sq_sub_triangle hG)
      (exists_pos_le_measure_of_gaussian hG)
      (fun _ hε _ hη ↦ measure_abs_sub_le_of_gaussian hG hε hη)
  · have hEmpty : IsEmpty T := not_nonempty_iff.1 hT
    have : (uniformContinuousSet fun s t : T ↦ √(∫ z, (z s - z t) ^ 2 ∂L)) = univ :=
      eq_univ_of_forall fun _ ↦ mem_uniformContinuousSet_iff.2 fun _ _ ↦
        ⟨1, one_pos, fun s ↦ hEmpty.elim s⟩
    simp [this]

end TauCeti.BoundedFn
