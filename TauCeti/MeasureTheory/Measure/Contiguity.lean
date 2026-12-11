/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Contiguity of families of measures

For measures `P i`, `Q i` on measurable spaces `Ω i` indexed by `i : ι` and a filter `l` on
`ι`, the family `Q` is *contiguous* with respect to `P` along `l` (Le Cam's `Q ◁ P`) when every
family of measurable sets `A i` with `P i (A i) → 0` along `l` also has `Q i (A i) → 0`. The
masses are compared through `Measure.real`, so the notion is meant for finite measures; the
sample spaces may vary with `i`, as they do for the laws of samples of growing size.

Contiguity is reflexive and transitive, and it holds in both directions when the total variation
distance between `P i` and `Q i` tends to zero. Under contiguity, convergence in `P`-probability
to a constant implies convergence in `Q`-probability; no measurability of the random elements is
needed. Finally, if every `Q i` is absolutely continuous with respect to `P i` and the likelihood
ratios `dQ i / dP i` are uniformly integrable, in the sense that the mass `Q i` puts where
`dQ i / dP i > C` is small uniformly in `i` for large `C`, then `Q` is contiguous with respect to
`P` (van der Vaart, Lemma 6.4, (iii) implies (i)); the proof is the bound
`Q i (A) ≤ C · P i (A) + Q i {dQ i / dP i > C}`.

## Main definitions

* `TauCeti.IsContiguous l P Q`: `Q` is contiguous with respect to `P` along `l`.

## Main results

* `TauCeti.IsContiguous.refl`, `TauCeti.IsContiguous.trans`: contiguity is a preorder.
* `TauCeti.isContiguous_of_tendsto_tvDist`: `tvDist (P i) (Q i) → 0` gives contiguity.
* `TauCeti.IsContiguous.tendstoInProbability`: contiguity transfers convergence in probability
  to a constant from `P` to `Q`.
* `TauCeti.isContiguous_of_absolutelyContinuous_of_uniformlyIntegrable`: absolute continuity
  with uniformly integrable likelihood ratios gives contiguity.

The definition adapts the fixed-space, sequential `IsContiguous` of B. Braams, `lean-CKSD`, file
`CKSD/Asymptotics/Basic.lean`, <https://github.com/bjbraams/lean-CKSD>, to varying spaces and an
arbitrary filter.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §6.2,
  Definition 6.3 and Lemma 6.4, pp. 87–88.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- Contiguity of `Q` with respect to `P` along the filter `l`, on varying sample spaces: every
family of measurable sets `A i` with `P i (A i) → 0` along `l` has `Q i (A i) → 0`. The masses
are the real masses `Measure.real`. -/
def IsContiguous {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (l : Filter ι)
    (P Q : (i : ι) → Measure (Ω i)) : Prop :=
  ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
    Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 0) → Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0)

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {l : Filter ι}
  {P Q R : (i : ι) → Measure (Ω i)}

/-- The defining property of `IsContiguous`. -/
theorem isContiguous_iff :
    IsContiguous l P Q ↔ ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
      Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 0) →
        Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0) :=
  Iff.rfl

variable (l P) in
/-- Every family of measures is contiguous with respect to itself. -/
@[refl]
theorem IsContiguous.refl : IsContiguous l P P :=
  fun _ _ h ↦ h

/-- Contiguity is transitive: `R ◁ Q` and `Q ◁ P` give `R ◁ P`. -/
theorem IsContiguous.trans (hPQ : IsContiguous l P Q) (hQR : IsContiguous l Q R) :
    IsContiguous l P R :=
  fun A hA h ↦ hQR A hA (hPQ A hA h)

/-- If the total variation distance between finite measures `P i` and `Q i` tends to zero along
`l`, then `Q` is contiguous with respect to `P` (and, by symmetry of the hypothesis, `P` with
respect to `Q`). -/
theorem isContiguous_of_tendsto_tvDist [∀ i, IsFiniteMeasure (P i)]
    [∀ i, IsFiniteMeasure (Q i)] (h : Tendsto (fun i ↦ tvDist (P i) (Q i)) l (𝓝 0)) :
    IsContiguous l P Q := by
  intro A hA hP
  have hdiff : Tendsto (fun i ↦ (Q i).real (A i) - (P i).real (A i)) l (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_measureReal_sub_le_tvDist (hA i)) h
  simpa using hdiff.add hP

/-- **Contiguity transfers convergence in probability.** If `Q` is contiguous with respect to
`P` along `l`, the measures `Q i` are finite, and `X i` converges to `c` in `P`-probability, then
`X i` converges to `c` in `Q`-probability. The random elements need not be measurable. -/
theorem IsContiguous.tendstoInProbability [∀ i, IsFiniteMeasure (Q i)]
    (h : IsContiguous l P Q) {E : Type*} [Dist E] {X : ∀ i, Ω i → E} {c : E}
    (hX : TendstoInProbability P X l c) : TendstoInProbability Q X l c := by
  rw [tendstoInProbability_iff_dist] at hX ⊢
  intro ε hε
  -- measurable hulls of the deviation events, with the same `P`-masses
  set T : (i : ι) → Set (Ω i) := fun i ↦ toMeasurable (P i) {ω | ε ≤ dist (X i ω) c}
  have hT : Tendsto (fun i ↦ (P i).real (T i)) l (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, T, measure_toMeasurable,
      ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hX ε hε)
  have hQ : Tendsto (fun i ↦ Q i (T i)) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal (h T (fun i ↦ measurableSet_toMeasurable _ _) hT)).congr
        fun i ↦ ofReal_measureReal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQ (fun _ ↦ bot_le)
    fun i ↦ measure_mono (subset_toMeasurable _ _)

/-- **Contiguity from uniformly integrable likelihood ratios** (van der Vaart, Lemma 6.4,
(iii) implies (i)). Let `P i`, `Q i` be finite measures with `Q i ≪ P i`. If for every `ε > 0`
there is a `C` such that `Q i` puts mass at most `ε` on `{dQ i / dP i > C}` for every `i`, then
`Q` is contiguous with respect to `P` along every filter. -/
theorem isContiguous_of_absolutelyContinuous_of_uniformlyIntegrable {ι : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (l : Filter ι) (P Q : (i : ι) → Measure (Ω i))
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] (hac : ∀ i, Q i ≪ P i)
    (hui : ∀ ε > 0, ∃ C : ℝ≥0, ∀ i, (Q i).real {ω | (C : ℝ≥0∞) < (Q i).rnDeriv (P i) ω} ≤ ε) :
    IsContiguous l P Q := by
  intro A hA hP
  -- the bound `Q i (A i) ≤ C P i (A i) + Q i {dQ i / dP i > C}`
  have key (C : ℝ≥0) (i : ι) : (Q i).real (A i) ≤
      C * (P i).real (A i) + (Q i).real {ω | (C : ℝ≥0∞) < (Q i).rnDeriv (P i) ω} := by
    set B := {ω | (C : ℝ≥0∞) < (Q i).rnDeriv (P i) ω}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
    have hle : Q i (A i) ≤ C * P i (A i) + Q i B := by
      calc Q i (A i) ≤ Q i (A i \ B) + Q i B :=
            (measure_mono (subset_union_left.trans sdiff_union_self.symm.subset)).trans
              (measure_union_le _ _)
        _ = (∫⁻ ω in A i \ B, (Q i).rnDeriv (P i) ω ∂P i) + Q i B := by
            rw [Measure.setLIntegral_rnDeriv' (hac i) ((hA i).diff hB)]
        _ ≤ (∫⁻ _ in A i \ B, (C : ℝ≥0∞) ∂P i) + Q i B := by
            gcongr 1
            exact setLIntegral_mono' ((hA i).diff hB) fun ω hω ↦ not_lt.1 hω.2
        _ ≤ C * P i (A i) + Q i B := by
            rw [setLIntegral_const]
            gcongr
            exact sdiff_subset
    have h := ENNReal.toReal_mono (by finiteness) hle
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.coe_toReal] at h
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun i ↦ ha.trans_le measureReal_nonneg,
    fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hui (ε / 2) (half_pos hε)
  have hCP : Tendsto (fun i ↦ (C : ℝ) * (P i).real (A i)) l (𝓝 0) := by
    simpa using hP.const_mul (C : ℝ)
  filter_upwards [(tendsto_order.1 hCP).2 (ε / 2) (half_pos hε)] with i hi
  linarith [key C i, hC i]

end TauCeti
