/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Process.Kolmogorov.Chentsov
import TauCeti.Probability.Process.Version

/-!
# Kolmogorov–Chentsov for families of continuous processes

Let `X a`, `a : ℝ`, be processes with almost surely continuous paths `t ↦ X a t ω` on `[0, ∞)`.
If on every horizon `[0, N]` and for levels `a, b` in `[-N, N]`

`E sup_{t ≤ N} d(X a t, X b t) ^ p ≤ M N * |a - b| ^ q` with `q > 1`,

then the family has a version that is almost surely jointly continuous in `(a, t)`
(`TauCeti.exists_continuous_uncurry_modification`). For each `a` the version is
indistinguishable from `X a`, so it is a version of the whole path and not only of its values at
fixed times. This is the step that turns a family of stochastic integrals depending on a real
parameter, each defined up to a null set of its own, into one random continuous function of the
parameter and the time.

The proof applies the one-dimensional theorem to the process `a ↦ X a` with values in the space of
continuous functions on `[0, N]`, and glues the horizons. The theorem is needed for a parameter
that runs over the whole line, which is
`TauCeti.exists_continuous_modification_real_of_local_isAEKolmogorovProcess`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Theorem I.2.1 and Chapter VI, §1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- The Kolmogorov condition is inherited by the reparametrization along an isometry. -/
theorem IsAEKolmogorovProcess.comp_isometry {S T Ω E : Type*} [PseudoEMetricSpace S]
    [PseudoEMetricSpace T] {_ : MeasurableSpace Ω} [PseudoEMetricSpace E] {P : Measure Ω}
    {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0} (hX : IsAEKolmogorovProcess X P p q M) {f : S → T}
    (hf : Isometry f) : IsAEKolmogorovProcess (fun s ↦ X (f s)) P p q M :=
  ⟨fun s ↦ hX.mk X (f s),
    { measurablePair := fun s t ↦ hX.IsKolmogorovProcess_mk.measurablePair (f s) (f t)
      kolmogorovCondition := fun s t ↦ by
        simpa only [hf.edist_eq] using hX.IsKolmogorovProcess_mk.kolmogorovCondition (f s) (f t)
      p_pos := hX.p_pos
      q_pos := hX.q_pos },
    fun s ↦ hX.ae_eq_mk (f s)⟩

end ProbabilityTheory

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p q : ℝ} {M : ℕ → ℝ≥0}

/-- **Local Kolmogorov–Chentsov theorem on the line.** A process indexed by `ℝ` that satisfies the
Kolmogorov condition with exponents `p > 0` and `q > 1` on every interval `[-N, N]` has a measurable
modification with almost surely continuous paths. -/
theorem exists_continuous_modification_real_of_local_isAEKolmogorovProcess
    [EMetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {X : ℝ → Ω → E}
    (hq : 1 < q)
    (hX : ∀ N : ℕ, IsAEKolmogorovProcess (fun a : Icc (-(N : ℝ)) N ↦ X a) P p q (M N)) :
    ∃ Y : ℝ → Ω → E, (∀ a, Measurable (Y a)) ∧ (∀ᵐ ω ∂P, Continuous (Y · ω)) ∧
      ∀ a, Y a =ᵐ[P] X a := by
  -- The two halves of the line, glued at the origin.
  have hpos (N : ℕ) : IsAEKolmogorovProcess (fun t : Iic (N : ℝ≥0) ↦ X (t : ℝ≥0)) P p q (M N) :=
    (hX N).comp_isometry (f := fun t : Iic (N : ℝ≥0) ↦
      ⟨((t : ℝ≥0) : ℝ), by have : (0 : ℝ) ≤ N := N.cast_nonneg
                           linarith [(t : ℝ≥0).coe_nonneg], by exact_mod_cast t.property⟩)
      fun _ _ ↦ rfl
  have hneg (N : ℕ) : IsAEKolmogorovProcess (fun t : Iic (N : ℝ≥0) ↦ X (-(t : ℝ≥0))) P p q (M N) :=
    (hX N).comp_isometry (f := fun t : Iic (N : ℝ≥0) ↦
      ⟨-((t : ℝ≥0) : ℝ), neg_le_neg (by exact_mod_cast t.property), by
        have : (0 : ℝ) ≤ N := N.cast_nonneg
        linarith [(t : ℝ≥0).coe_nonneg]⟩)
      fun s t ↦ (edist_neg_neg (s : ℝ≥0).toReal (t : ℝ≥0).toReal)
  obtain ⟨Y₁, hm₁, hc₁, hY₁, -⟩ := exists_continuous_modification_of_local_isAEKolmogorovProcess
    (X := fun t : ℝ≥0 ↦ X t) hq hpos
  obtain ⟨Y₂, hm₂, hc₂, hY₂, -⟩ := exists_continuous_modification_of_local_isAEKolmogorovProcess
    (X := fun t : ℝ≥0 ↦ X (-t)) hq hneg
  refine ⟨fun a ω ↦ if 0 ≤ a then Y₁ a.toNNReal ω else Y₂ (-a).toNNReal ω, fun a ↦ ?_, ?_,
    fun a ↦ ?_⟩
  · by_cases ha : 0 ≤ a
    · simpa only [ha, ↓reduceIte] using hm₁ _
    · simpa only [ha, ↓reduceIte] using hm₂ _
  · filter_upwards [hY₁ 0, hY₂ 0] with ω h₁ h₂
    refine Continuous.if_le ((hc₁ ω).comp continuous_real_toNNReal)
      ((hc₂ ω).comp (continuous_real_toNNReal.comp continuous_neg)) continuous_const continuous_id
      fun a ha ↦ ?_
    subst ha
    simp_all
  · by_cases ha : 0 ≤ a
    · filter_upwards [hY₁ a.toNNReal] with ω hω
      simpa only [ha, ↓reduceIte, Real.coe_toNNReal a ha] using hω
    · filter_upwards [hY₂ (-a).toNNReal] with ω hω
      simpa only [ha, ↓reduceIte, Real.coe_toNNReal (-a) (by linarith), neg_neg] using hω

private instance compactSpace_Iic_nnreal (T : ℝ≥0) : CompactSpace (Iic T) :=
  isCompact_iff_compactSpace.1 (by simpa only [← Icc_bot] using isCompact_Icc)

/-- A moment bound that vanishes on the diagonal forces the exponent of the moment to be positive,
since `0 ^ p ≥ 1` for `p ≤ 0`. -/
private theorem pos_of_lintegral_zero_rpow_le (hP : P ≠ 0)
    (h : ∫⁻ _, (0 : ℝ≥0∞) ^ p ∂P ≤ 0) : 0 < p := by
  by_contra! hp
  have h0 : (1 : ℝ≥0∞) ≤ 0 ^ p := by
    rcases hp.eq_or_lt with rfl | hp
    · simp
    · simp [ENNReal.zero_rpow_of_neg hp]
  simp only [lintegral_const, nonpos_iff_eq_zero, mul_eq_zero, Measure.measure_univ_eq_zero, hP,
    or_false] at h
  simp [h] at h0

/-- The restrictions to `[0, N]` of a family of continuous processes satisfy the Kolmogorov
condition in the space of continuous functions. -/
private theorem isAEKolmogorovProcess_continuousMap [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ℝ → ℝ≥0 → Ω → E}
    (hXm : ∀ a t, Measurable (X a t)) (hXc : ∀ a ω, Continuous (X a · ω)) (hp : 0 < p) (hq : 0 < q)
    (hX : ∀ N : ℕ, ∀ a ∈ Icc (-(N : ℝ)) N, ∀ b ∈ Icc (-(N : ℝ)) N,
      ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (X a t ω) (X b t ω)) ^ p ∂P ≤ M N * edist a b ^ q)
    (N K : ℕ) :
    IsAEKolmogorovProcess (fun (a : Icc (-(K : ℝ)) K) ω ↦
      (⟨fun t ↦ X a t ω, (hXc a ω).comp continuous_subtypeVal⟩ : C(Iic (N : ℝ≥0), E)))
      P p q (M (max N K)) := by
  refine IsKolmogorovProcess.IsAEKolmogorovProcess (.mk_of_secondCountableTopology
    (fun a ↦ ContinuousMap.measurable_iff_eval.2 fun t ↦ hXm a t) (fun a b ↦ ?_) hp hq)
  have hK : (K : ℝ) ≤ (max N K : ℕ) := by exact_mod_cast le_max_right N K
  have hmem (c : Icc (-(K : ℝ)) K) : (c : ℝ) ∈ Icc (-((max N K : ℕ) : ℝ)) (max N K : ℕ) :=
    ⟨(neg_le_neg hK).trans c.property.1, c.property.2.trans hK⟩
  refine le_trans (lintegral_mono fun ω ↦ ?_) (hX (max N K) a (hmem a) b (hmem b))
  refine ENNReal.rpow_le_rpow ?_ hp.le
  rw [ContinuousMap.edist_eq_iSup]
  exact iSup_le fun t ↦ le_iSup₂_of_le (t : ℝ≥0)
    (t.property.trans (Nat.cast_le.2 (le_max_left N K))) le_rfl

/-- Consistent continuous families of continuous functions on the intervals `[0, N]` glue to a
jointly continuous function. -/
private theorem continuous_uncurry_of_consistent [TopologicalSpace E]
    {V : ∀ N : ℕ, ℝ → C(Iic (N : ℝ≥0), E)} (hV : ∀ N, Continuous (V N))
    (hcons : ∀ (N K : ℕ) (a : ℝ) (t : ℝ≥0) (hN : t ≤ N) (hK : t ≤ K),
      V N a ⟨t, hN⟩ = V K a ⟨t, hK⟩) :
    Continuous fun x : ℝ × ℝ≥0 ↦ V ⌈x.2⌉₊ x.1 ⟨x.2, Nat.le_ceil x.2⟩ := by
  refine continuous_iff_continuousAt.2 fun ⟨a, t⟩ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hcont : Continuous fun x : ℝ × ℝ≥0 ↦ V N x.1 ⟨min x.2 N, min_le_right _ _⟩ :=
    ((hV N).comp continuous_fst).eval
      (Continuous.subtype_mk (continuous_snd.min continuous_const) _)
  refine hcont.continuousAt.congr ?_
  filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hN] with x hx
  have hx' : x.2 ≤ N := (show x.2 < N from hx).le
  rw [hcons _ N x.1 x.2 (Nat.le_ceil _) hx']
  exact congrArg _ (Subtype.ext (min_eq_left hx'))

/-- **Joint continuity of a family of continuous processes.** Let `X a` be processes on `[0, ∞)`
with almost surely continuous paths, indexed by `a : ℝ`. If for every `N` the `p`-th moment of the
uniform distance of `X a` and `X b` on `[0, N]` is at most `M N * |a - b| ^ q` for `a, b ∈ [-N, N]`,
where `q > 1`, then there are measurable `Y a t` such that almost surely `(a, t) ↦ Y a t` is
continuous, and `Y a` is indistinguishable from `X a` for every `a`. -/
theorem exists_continuous_uncurry_modification [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : ℝ → ℝ≥0 → Ω → E}
    (hXm : ∀ a t, AEMeasurable (X a t) P) (hXc : ∀ a, ∀ᵐ ω ∂P, Continuous (X a · ω))
    (hq : 1 < q)
    (hX : ∀ N : ℕ, ∀ a ∈ Icc (-(N : ℝ)) N, ∀ b ∈ Icc (-(N : ℝ)) N,
      ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (X a t ω) (X b t ω)) ^ p ∂P ≤ M N * edist a b ^ q) :
    ∃ Y : ℝ → ℝ≥0 → Ω → E, (∀ a t, Measurable (Y a t)) ∧
      (∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω) ∧ ∀ a, Y a ≡ᵐ[P] X a := by
  rcases eq_or_ne P 0 with rfl | hP
  · rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω⟩⟩
    · exact ⟨X, fun _ _ ↦ measurable_of_empty _, by simp, fun _ ↦ .rfl⟩
    · exact ⟨fun _ _ _ ↦ X 0 0 ω, fun _ _ ↦ measurable_const, by simp, fun _ ↦ by
        simp [ProbabilityTheory.Indistinguishable]⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp : 0 < p := pos_of_lintegral_zero_rpow_le hP <| by
    simpa [ENNReal.zero_rpow_of_pos hq0] using hX 0 0 (by simp) 0 (by simp)
  -- Versions with all paths continuous are random elements of `C([0, N], E)`.
  choose X' hX'm hX'c hX'X using fun a ↦
    Probability.exists_stronglyMeasurable_continuous_indist
      (fun t ↦ (hXm a t).aestronglyMeasurable) (hXc a)
  have hX' (N : ℕ) (a : ℝ) (ha : a ∈ Icc (-(N : ℝ)) N) (b : ℝ) (hb : b ∈ Icc (-(N : ℝ)) N) :
      ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (X' a t ω) (X' b t ω)) ^ p ∂P ≤ M N * edist a b ^ q := by
    refine (lintegral_congr_ae ?_).trans_le (hX N a ha b hb)
    filter_upwards [hX'X a, hX'X b] with ω h₁ h₂
    simp only [h₁, h₂]
  let Z (N : ℕ) (a : ℝ) (ω : Ω) : C(Iic (N : ℝ≥0), E) :=
    ⟨fun t ↦ X' a t ω, (hX'c a ω).comp continuous_subtypeVal⟩
  choose V hVm hVc hVZ using fun N ↦
    exists_continuous_modification_real_of_local_isAEKolmogorovProcess (X := Z N) hq
      (isAEKolmogorovProcess_continuousMap (fun a t ↦ (hX'm a t).measurable) hX'c hp hq0 hX' N)
  refine ⟨fun a t ω ↦ V ⌈t⌉₊ a ω ⟨t, Nat.le_ceil t⟩,
    fun a t ↦ ContinuousMap.measurable_iff_eval.1 (hVm _ a) _, ?_, fun a ↦ ?_⟩
  · -- Off one null set the horizons are consistent, first for rational levels and then for all.
    have hrat : ∀ᵐ ω ∂P, ∀ (N : ℕ) (r : ℚ), V N r ω = Z N r ω :=
      ae_all_iff.2 fun N ↦ ae_all_iff.2 fun r ↦ hVZ N r
    filter_upwards [hrat, ae_all_iff.2 hVc] with ω hω hc
    refine continuous_uncurry_of_consistent hc fun N K a t hN hK ↦ congr_fun
      (Continuous.ext_on Rat.denseRange_cast
        ((continuous_eval_const (⟨t, hN⟩ : Iic (N : ℝ≥0))).comp (hc N))
        ((continuous_eval_const (⟨t, hK⟩ : Iic (K : ℝ≥0))).comp (hc K)) ?_) a
    rintro _ ⟨r, rfl⟩
    simp [hω, Z]
  · filter_upwards [hX'X a, ae_all_iff.2 fun N ↦ hVZ N a] with ω h₁ h₂ t
    rw [h₂, ← h₁ t]
    rfl

end TauCeti
