/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.Probability.Process.Kurtz
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Modulus
import TauCeti.Probability.Process.SkorokhodSpace.Tight

/-!
# Kurtz's criterion for tightness of random càdlàg paths

Let `X i` be random elements of the Skorokhod space `D([0, ∞); E)` (`TauCeti.Cadlag E`), each
adapted to a filtration `F i`, and write `q = min (dist · ·) 1`. *Kurtz's condition* asks that at
every time `t` up to a horizon the conditional expectation of the product of a forward and a
backward increment be bounded,
`E[q (X i (t + u)) (X i t) ^ β * q (X i t) (X i (t - v)) ^ β | F i t] ≤ E[γ δ i | F i t]` for
`u ≤ δ` and `v ≤ min δ t`, where the integrals of the positive parts of the `γ δ i` are small for
small `δ`. Together with the smallness of the initial increments `q (X i δ) (X i 0)` it controls the
modulus of the paths, hence, if `E` is complete and second countable and the laws of `X i t` are
tight for each `t` in a dense set of times, the laws of the `X i` are tight.

Conversely, a tight family of probability laws satisfies these conditions, with a power of the
modulus as `γ δ i`.

The family may have any index set. Smallness for small `δ` is stated with the upper limit along the
cofinite filter. For a sequence this is the limit superior, and it is at most the supremum over the
family, so a bound that is uniform in the family is a special case. The filtrations need not be
complete or right-continuous, and the state space is a second-countable pseudometric space.

## Main statements

* `TauCeti.Cadlag.isTightMeasureSet_of_kurtz`: Kurtz's criterion.
* `TauCeti.Cadlag.isTightMeasureSet_of_kurtz_forward`: the criterion with a bound for the forward
  increments alone, which contains the condition on the initial increments.
* `TauCeti.Cadlag.exists_condExp_mul_le_of_isTightMeasureSet` and
  `TauCeti.Cadlag.tendsto_iSup_lintegral_min_dist_rpow_of_isTightMeasureSet`: tight laws
  satisfy Kurtz's condition and the condition on the initial increments.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 8.6 and Remark 8.7, pp. 137–139.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoMetricSpace E] {Ω : ι → Type*}
  {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
  {F : ∀ i, Filtration ℝ≥0 (m i)} {X : ∀ i, Ω i → Cadlag E}

section Criterion

variable [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [∀ i, IsFiniteMeasure (μ i)]

/-- **Kurtz's criterion** (Ethier and Kurtz, Theorem 8.6, (b) ⇒ (a), and Remark 8.7(b)). Let `E` be
complete and second countable and let `X i` be random càdlàg paths under finite measures, adapted to
filtrations `F i`. Write `q = min (dist · ·) 1`. Suppose that

* for each `t` in a dense set `D` of times, the laws of `X i t` form a tight set;
* for every horizon `T` there are `β ≥ 0` and real functions `γ δ i` such that, for all small
  `δ > 0`, all but finitely many `i` and all `t ≤ T`, `u ≤ δ` and `v ≤ min δ t`, the bound
  `E[q (X i (t + u)) (X i t) ^ β * q (X i t) (X i (t - v)) ^ β | F i t] ≤ E[γ δ i | F i t]` holds
  almost everywhere, and such that the upper limit in `i` of the integral of the positive part of
  `γ δ i` tends to `0` as `δ → 0`; and
* for some real `β₀`, the upper limit in `i` of the integral of `q (X i δ) (X i 0) ^ β₀` tends to
  `0` as `δ → 0`.

Then the laws of the paths `X i` form a tight set for the J1 topology. The upper limits are along
the cofinite filter; they may be replaced by suprema, which are larger. -/
theorem isTightMeasureSet_of_kurtz (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t) {D : Set ℝ≥0}
    (hD : Dense D) (heval : ∀ t ∈ D, IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ X i ω t))
    (h : ∀ T : ℝ≥0, ∃ β : ℝ, 0 ≤ β ∧ ∃ γ : ℝ≥0 → ∀ i, Ω i → ℝ,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ᶠ i in cofinite, ∀ t ≤ T, ∀ u ≤ δ, ∀ v ≤ min δ t,
        (μ i)[fun ω ↦ min (dist (X i ω (t + u)) (X i ω t)) 1 ^ β *
          min (dist (X i ω t) (X i ω (t - v))) 1 ^ β | F i t] ≤ᵐ[μ i] (μ i)[γ δ i | F i t]) ∧
      Tendsto (fun δ ↦ limsup (fun i ↦ ∫⁻ ω, ENNReal.ofReal (γ δ i ω) ∂μ i) cofinite)
        (𝓝[>] 0) (𝓝 0))
    {β₀ : ℝ}
    (h₀ : Tendsto (fun δ ↦ limsup (fun i ↦
      ∫⁻ ω, ENNReal.ofReal (min (dist (X i ω δ) (X i ω 0)) 1 ^ β₀) ∂μ i) cofinite)
      (𝓝[>] 0) (𝓝 0)) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) :=
  (hD.cadlag_isTightMeasureSet_range_map_iff fun i ↦
    (measurable_iff_eval.2 fun t ↦ (hX i).measurable (i := t)).aemeasurable).2
    ⟨heval, fun _ hT _ _ hε hη ↦
      exists_eventually_measure_le_cadlagModulus_le_of_condExp_mul_le (X := fun i t ω ↦ X i ω t)
        (fun i ↦ (hX i).stronglyAdapted) (fun i ω ↦ (X i ω).isCadlag) h h₀ hT hε hη⟩

/-- **The one-sided form of Kurtz's criterion** (Ethier and Kurtz, Remark 8.7(a)). In
`TauCeti.Cadlag.isTightMeasureSet_of_kurtz` it is enough to bound the conditional expectations of
the forward increments, `E[q (X i (t + u)) (X i t) ^ β | F i t] ≤ E[γ δ i | F i t]` for `t ≤ T` and
`u ≤ δ`. The condition on the initial increments then follows, and is not assumed. -/
theorem isTightMeasureSet_of_kurtz_forward (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    {D : Set ℝ≥0} (hD : Dense D)
    (heval : ∀ t ∈ D, IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ X i ω t))
    (h : ∀ T : ℝ≥0, ∃ β : ℝ, 0 ≤ β ∧ ∃ γ : ℝ≥0 → ∀ i, Ω i → ℝ,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ᶠ i in cofinite, ∀ t ≤ T, ∀ u ≤ δ,
        (μ i)[fun ω ↦ min (dist (X i ω (t + u)) (X i ω t)) 1 ^ β | F i t] ≤ᵐ[μ i]
          (μ i)[γ δ i | F i t]) ∧
      Tendsto (fun δ ↦ limsup (fun i ↦ ∫⁻ ω, ENNReal.ofReal (γ δ i ω) ∂μ i) cofinite)
        (𝓝[>] 0) (𝓝 0)) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) :=
  (hD.cadlag_isTightMeasureSet_range_map_iff fun i ↦
    (measurable_iff_eval.2 fun t ↦ (hX i).measurable (i := t)).aemeasurable).2
    ⟨heval, fun _ hT _ _ hε hη ↦
      exists_eventually_measure_le_cadlagModulus_le_of_condExp_le (X := fun i t ω ↦ X i ω t)
        (fun i ↦ (hX i).stronglyAdapted) (fun i ω ↦ (X i ω).isCadlag) h hT hε hη⟩

end Criterion

section Converse

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- For a tight family of random paths under probability measures, `min (w'(X i, 2 δ, T)) 1 ^ β` has
small integral, uniformly in `i`, if `δ` is small. -/
private theorem tendsto_iSup_lintegral_min_cadlagModulus_rpow
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (h : IsTightMeasureSet (range fun i ↦ (μ i).map (X i)))
    {β : ℝ} (hβ : 0 < β) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun δ : ℝ≥0 ↦ ⨆ i, ∫⁻ ω, min (cadlagModulus (X i ω) (2 * δ) T) 1 ^ β ∂μ i)
      (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  -- Where `w' < ε` the integrand is at most `ε ^ β ≤ η / 2`, and elsewhere it is at most `1`.
  obtain ⟨ε, hεβ, hε⟩ : ∃ ε : ℝ≥0∞, ε ^ β < η / 2 ∧ 0 < ε := by
    have hlim : Tendsto (fun ε : ℝ≥0∞ ↦ ε ^ β) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos hβ] using
        ((ENNReal.continuous_rpow_const (y := β)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((hlim.eventually_lt_const hη2).and self_mem_nhdsWithin).exists
  obtain ⟨δ₀, hδ₀, hle⟩ := (isTightMeasureSet_iff.1 h).2 T hT ε (η / 2) hε hη2
  filter_upwards [Ioc_mem_nhdsGT (half_pos hδ₀)] with δ hδ
  have hδδ₀ : 2 * δ ≤ δ₀ := by
    calc 2 * δ ≤ 2 * (δ₀ / 2) := by gcongr; exact hδ.2
      _ = δ₀ := mul_div_cancel₀ _ two_ne_zero
  refine iSup_le fun i ↦ ?_
  let A : Set (Ω i) := X i ⁻¹' {x | ε ≤ cadlagModulus x δ₀ T}
  have hA : NullMeasurableSet A (μ i) :=
    (hX i).nullMeasurableSet_preimage (measurableSet_le measurable_const
      (measurable_cadlagModulus δ₀ T))
  calc ∫⁻ ω, min (cadlagModulus (X i ω) (2 * δ) T) 1 ^ β ∂μ i
      ≤ ∫⁻ ω, ε ^ β + A.indicator 1 ω ∂μ i := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω]
          exact (ENNReal.rpow_le_one (min_le_right _ _) hβ.le).trans le_add_self
        · rw [indicator_of_notMem hω, add_zero]
          exact ENNReal.rpow_le_rpow ((min_le_left _ _).trans <|
            (monotone_cadlagModulus (X i ω) T hδδ₀).trans (not_le.1 hω).le) hβ.le
    _ = ε ^ β + μ i A := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one₀ hA]
    _ ≤ η / 2 + η / 2 := add_le_add hεβ.le <|
        (Measure.map_apply_of_aemeasurable (hX i) (measurableSet_le measurable_const
          (measurable_cadlagModulus δ₀ T))).symm.trans_le (hle _ (mem_range_self i))
    _ = η := ENNReal.add_halves η

/-- If `a ≤ w` or `b ≤ w`, the truncated powers of `a` and `b` have a product at most that of `w`.
-/
private theorem min_ofReal_rpow_mul_le {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {w : ℝ≥0∞} (h : min (ENNReal.ofReal a) (ENNReal.ofReal b) ≤ w) :
    min a 1 ^ β * min b 1 ^ β ≤ (min w 1).toReal ^ β := by
  have key {c : ℝ} (hc : 0 ≤ c) (hcw : ENNReal.ofReal c ≤ w) :
      min c 1 ^ β ≤ (min w 1).toReal ^ β := by
    refine Real.rpow_le_rpow (by positivity) ?_ hβ
    refine (ENNReal.ofReal_le_iff_le_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne).1 ?_
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    gcongr
  have h1 {c : ℝ} (hc : 0 ≤ c) : min c 1 ^ β ≤ 1 :=
    Real.rpow_le_one (by positivity) (min_le_right _ _) hβ
  obtain h | h := min_le_iff.1 h
  · exact (mul_le_of_le_one_right (by positivity) (h1 hb)).trans (key ha h)
  · exact (mul_le_of_le_one_left (by positivity) (h1 ha)).trans (key hb h)

/-- **Tight laws satisfy Kurtz's condition** (Ethier and Kurtz, Theorem 8.6, (a) ⇒ (b)). Let `X i`
be random càdlàg paths under probability measures whose laws form a tight set, and write
`q = min (dist · ·) 1`. Then for all `β > 0` and `T`, and for arbitrary filtrations `F i`, there are
nonnegative integrable functions `γ δ i` such that, for all `i`, `δ`, `t ≤ T`, `u ≤ δ` and
`v ≤ min δ t`, the bound
`E[q (X i (t + u)) (X i t) ^ β * q (X i t) (X i (t - v)) ^ β | F i t] ≤ E[γ δ i | F i t]` holds
almost everywhere, and such that the supremum over `i` of the integral of `γ δ i` tends to `0` as
`δ → 0`. The `X i` need only be almost everywhere measurable, and the paths need not be adapted to
the filtrations. -/
theorem exists_condExp_mul_le_of_isTightMeasureSet (hX : ∀ i, AEMeasurable (X i) (μ i))
    (h : IsTightMeasureSet (range fun i ↦ (μ i).map (X i))) {β : ℝ} (hβ : 0 < β) (T : ℝ≥0) :
    ∃ γ : ℝ≥0 → ∀ i, Ω i → ℝ, (∀ δ i, 0 ≤ γ δ i ∧ Integrable (γ δ i) (μ i)) ∧
      (∀ δ i, ∀ t ≤ T, ∀ u ≤ δ, ∀ v ≤ min δ t,
        (μ i)[fun ω ↦ min (dist (X i ω (t + u)) (X i ω t)) 1 ^ β *
          min (dist (X i ω t) (X i ω (t - v))) 1 ^ β | F i t] ≤ᵐ[μ i] (μ i)[γ δ i | F i t]) ∧
      Tendsto (fun δ ↦ ⨆ i, ∫⁻ ω, ENNReal.ofReal (γ δ i ω) ∂μ i) (𝓝[>] 0) (𝓝 0) := by
  let w (δ : ℝ≥0) (i : ι) (ω : Ω i) : ℝ≥0∞ := min (cadlagModulus (X i ω) (2 * δ) (T + 1)) 1
  have hw1 (δ : ℝ≥0) (i : ι) (ω : Ω i) : (w δ i ω).toReal ^ β ≤ 1 :=
    Real.rpow_le_one ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [w])) hβ.le
  have hγint (δ : ℝ≥0) (i : ι) : Integrable (fun ω ↦ (w δ i ω).toReal ^ β) (μ i) :=
    .of_bound ((((measurable_cadlagModulus (2 * δ) (T + 1)).comp_aemeasurable (hX i)).min
      aemeasurable_const).ennreal_toReal.pow_const β).aestronglyMeasurable 1 <|
        .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hw1 δ i ω
  refine ⟨fun δ i ω ↦ (w δ i ω).toReal ^ β, fun δ i ↦ ⟨fun ω ↦ by positivity, hγint δ i⟩,
    fun δ i t ht u hu v hv ↦ ?_, ?_⟩
  · have hle (ω : Ω i) : min (dist (X i ω (t + u)) (X i ω t)) 1 ^ β *
        min (dist (X i ω t) (X i ω (t - v))) 1 ^ β ≤ (w δ i ω).toReal ^ β := by
      refine min_ofReal_rpow_mul_le dist_nonneg dist_nonneg hβ.le ?_
      simpa only [edist_dist] using min_edist_add_edist_sub_le_cadlagModulus (X i ω)
        (ht.trans_lt (lt_add_one T)) hu hv
    -- If the product is not integrable, its conditional expectation is `0` by convention.
    by_cases hf : Integrable (fun ω ↦ min (dist (X i ω (t + u)) (X i ω t)) 1 ^ β *
        min (dist (X i ω t) (X i ω (t - v))) 1 ^ β) (μ i)
    · exact condExp_mono hf (hγint δ i) (.of_forall hle)
    · rw [condExp_of_not_integrable hf]
      exact condExp_nonneg (.of_forall fun ω ↦ by positivity)
  · refine (tendsto_iSup_lintegral_min_cadlagModulus_rpow hX h hβ
      (add_pos_of_nonneg_of_pos zero_le one_pos : 0 < T + 1)).congr fun δ ↦ iSup_congr fun i ↦
        lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ.le,
      ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne]

/-- **Tight laws have small initial increments.** Let `X i` be random càdlàg paths under probability
measures whose laws form a tight set. Then for every `β > 0` the supremum over `i` of the integral
of `min (dist (X i δ) (X i 0)) 1 ^ β` tends to `0` as `δ → 0`. -/
theorem tendsto_iSup_lintegral_min_dist_rpow_of_isTightMeasureSet
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (h : IsTightMeasureSet (range fun i ↦ (μ i).map (X i)))
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun δ ↦ ⨆ i, ∫⁻ ω, ENNReal.ofReal (min (dist (X i ω δ) (X i ω 0)) 1 ^ β) ∂μ i)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iSup_lintegral_min_cadlagModulus_rpow hX h hβ one_pos) (fun _ ↦ zero_le) fun δ ↦
      iSup_mono fun i ↦ lintegral_mono fun ω ↦ ?_
  have hδ : edist (X i ω 0) (X i ω δ) ≤ cadlagModulus (X i ω) (2 * δ) 1 :=
    le_cadlagModulus_of_le_edist one_pos zero_le
      (by simpa only [zero_add] using le_mul_of_one_le_left' one_le_two)
      (fun s hs ↦ absurd hs not_lt_zero) le_rfl
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hβ.le, ENNReal.ofReal_min, ENNReal.ofReal_one,
    ← edist_dist, edist_comm]
  gcongr

end Converse

end TauCeti.Cadlag
