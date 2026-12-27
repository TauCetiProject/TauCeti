/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Path
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.GaltonWatson.ConditionedTree
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.BrownianMotion.Bridge.Minimum
import TauCeti.Probability.GaltonWatson.LukasiewiczBridge

/-!
# Scaling limits of Łukasiewicz paths of size-conditioned trees

The depth-first word of a Bienaymé–Galton–Watson tree conditioned to have `n` vertices has the law
of the rotation, at its Vervaat index, of the word of `n` independent offspring numbers conditioned
on adding up to `n - 1` (`MeasureTheory.Measure.map_degrees_sizeConditionedLaw`). This file passes
to the limit in this identity. If the interpolated Łukasiewicz path of the conditioned offspring
numbers, divided by scales tending to infinity, converges in distribution to a random path `X`, and
if the Vervaat transform is continuous at almost every path of `X`, then the interpolated
Łukasiewicz path of the conditioned tree, divided by the same scales, converges in distribution to
the Vervaat transform of `X`.

For an offspring law of mean `1`, finite variance `σ² > 0` and span `1`, and the scales `σ √n`, the
path `X` is a Brownian bridge
(`MeasureTheory.Measure.tendsto_integral_interpolate_lukasiewiczPath_cond`), at which the Vervaat
transform is almost surely continuous (`TauCeti.IsBrownianBridge.ae_continuousAt_vervaat`). So the
interpolated Łukasiewicz path of the conditioned tree, divided by `σ √n`, converges in distribution
to the Vervaat transform of a Brownian bridge.

The proof follows Vervaat's: for a scale `c ≥ 0`, the rotated path is at uniform distance `c⁻¹` from
the continuous Vervaat transform of the path, so the continuous mapping theorem and Slutsky's
theorem apply.

## Main results

* `MeasureTheory.TendstoInDistribution.interpolate_lukasiewiczPath_rotate_vervaatIndex`: the
  passage to the limit for arbitrary random words `w` with `w.sum + 1 = w.length`.
* `MeasureTheory.Measure.tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw`: the
  passage to the limit for size-conditioned trees.
* `tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw_of_isBrownianBridge`, in
  the namespace `MeasureTheory.Measure`: the limit for an offspring law of mean `1`, finite positive
  variance and span `1`.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149, Section 2, p. 144.
* J.-F. Marckert, A. Mokkadem, *The depth first processes of Galton–Watson trees converge to the
  same Brownian excursion*, Ann. Probab. 31 (2003), 1655-1678, Proposition 1, p. 1659, for offspring
  laws with an exponential moment.
-/

public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory

/-- **Vervaat transforms of Łukasiewicz paths in the limit.** Let `w i` be random words with
`(w i).sum + 1 = (w i).length` almost surely, and let `c i` be real scales tending to infinity along
a filter. If the interpolated Łukasiewicz path of `w i` divided by `c i` converges in distribution
to `X`, and the Vervaat transform is continuous at almost every path of `X`, then the interpolated
path of the rotation of `w i` at its Vervaat index, divided by `c i`, converges in distribution to
the Vervaat transform of `X`. The words `w i` need not be measurable functions, and some of the
`c i` may be negative or zero. -/
theorem TendstoInDistribution.interpolate_lukasiewiczPath_rotate_vervaatIndex {ι Ω' : Type*}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'} {P : Measure Ω'}
    [IsProbabilityMeasure P] {l : Filter ι} {w : ∀ i, Ω i → List ℕ} {c : ι → ℝ} {X : Ω' → C(I, ℝ)}
    (h : TendstoInDistribution
      (fun i ω ↦ interpolate (w i ω).length fun k ↦ ((w i ω).lukasiewiczPath k : ℝ) / c i) l X μ P)
    (hw : ∀ i, ∀ᵐ ω ∂μ i, (w i ω).sum + 1 = (w i ω).length) (hc : Tendsto c l atTop)
    (hX : ∀ᵐ ω ∂P, ContinuousAt vervaat (X ω)) :
    TendstoInDistribution
      (fun i ω ↦ interpolate (w i ω).length fun k ↦
        (((w i ω).rotate (w i ω).vervaatIndex).lukasiewiczPath k : ℝ) / c i)
      l (vervaat ∘ X) μ P := by
  have hV := h.comp_of_ae_continuousAt (fun _ ↦ measurable_vervaat.aemeasurable)
    ((ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt _)).2 hX)
  refine .of_tendstoInProbability_dist (fun i ↦ ?_) hV ?_
  · -- For `0 ≤ c i` the rotated path is almost everywhere a measurable function of the path of
    -- `w i`; for `c i ≤ 0` the same holds for the two negated paths.
    have hmeas {a : ℝ} (ha : 0 ≤ a)
        (hm : AEMeasurable (fun ω ↦ interpolate (w i ω).length fun k ↦
          ((w i ω).lukasiewiczPath k : ℝ) / a) (μ i)) :
        AEMeasurable (fun ω ↦ interpolate (w i ω).length fun k ↦
          (((w i ω).rotate (w i ω).vervaatIndex).lukasiewiczPath k : ℝ) / a) (μ i) := by
      refine ((measurable_vervaat.comp_aemeasurable hm).sub_const
        (a⁻¹ • ContinuousMap.subtypeVal I)).congr ?_
      filter_upwards [hw i] with ω hω
      rw [Function.comp_apply, vervaat_interpolate_lukasiewiczPath hω ha, List.rotate_mod,
        add_sub_cancel_right]
    have hm := h.forall_aemeasurable i
    rcases le_total 0 (c i) with hi | hi
    · exact hmeas hi hm
    · simpa [div_neg, Pi.neg_def] using
        (hmeas (neg_nonneg.2 hi) (by simpa [div_neg, Pi.neg_def] using hm.neg)).neg
  · refine .of_tendsto_center (tendsto_inv_atTop_zero.comp hc) fun ε hε ↦
      tendsto_const_nhds.congr' ?_
    filter_upwards [hc.eventually_ge_atTop 0] with i hi
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
    filter_upwards [hw i] with ω hω
    simpa [dist_interpolate_lukasiewiczPath_rotate_vervaatIndex_vervaat hω hi] using hε

namespace Measure

/-- **The Łukasiewicz path of size-conditioned trees in the limit.** Let `ν` be a σ-finite
measure on `ℕ`, for instance an offspring law, and let `c i` be real scales tending to infinity
along a filter `l`. Suppose that the interpolated Łukasiewicz path of `n i` independent offspring
numbers of law `ν` conditioned on adding up to `n i - 1`, divided by `c i`, converges in
distribution to `X`, and that the Vervaat transform is continuous at almost every path of `X`. Then
the interpolated Łukasiewicz path of the tree conditioned to have `n i` vertices, divided by `c i`,
converges in distribution to the Vervaat transform of `X`.

Both convergences are stated for the integrals of bounded continuous functions, since the
conditioned laws may be zero, for instance if `n i = 0`. The hypothesis `h`, applied to the constant
function `1`, implies that they are probability measures eventually along `l`. -/
theorem tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι}
    {n : ι → ℕ} {c : ι → ℝ} {X : Ω → C(I, ℝ)} (ν : Measure ℕ) [SigmaFinite ν]
    (hc : Tendsto c l atTop) (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ContinuousAt vervaat (X ω))
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, F (interpolate (n i) fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / c i)
          ∂(Measure.pi fun _ : Fin (n i) ↦ ν)[|{x | ∑ j, x j + 1 = n i}]) l
      (𝓝 (∫ ω, F (X ω) ∂P)))
    (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ t, F (interpolate (n i) fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / c i) ∂ν.sizeConditionedLaw (n i)) l
      (𝓝 (∫ ω, F (vervaat (X ω)) ∂P)) := by
  set κ : ∀ i, Measure (Fin (n i) → ℕ) := fun i ↦
    (Measure.pi fun _ : Fin (n i) ↦ ν)[|{x | ∑ j, x j + 1 = n i}]
  -- The mean of a function of the depth-first word is a mean for the conditioned offspring numbers.
  have hword (i : ι) (F : C(I, ℝ) →ᵇ ℝ) :
      ∫ t, F (interpolate (n i) fun k ↦ (t.degrees.lukasiewiczPath k : ℝ) / c i)
          ∂ν.sizeConditionedLaw (n i) =
        ∫ x, F (interpolate (n i) fun k ↦
          (((List.ofFn x).rotate (List.ofFn x).vervaatIndex).lukasiewiczPath k : ℝ) / c i)
            ∂κ i := by
    have hmap := congrArg (fun ρ : Measure (List ℕ) ↦
      ∫ v, F (interpolate (n i) fun k ↦ (v.lukasiewiczPath k : ℝ) / c i) ∂ρ)
      (map_degrees_sizeConditionedLaw ν (n i))
    rwa [integral_map measurable_from_top.aemeasurable (.of_discrete),
      integral_map (Measurable.of_discrete).aemeasurable (.of_discrete)] at hmap
  simp only [hword]
  have hprob : ∀ᶠ i in l, IsProbabilityMeasure (κ i) :=
    eventually_isProbabilityMeasure_of_tendsto_measureReal_univ <| by
      simpa using h (.const _ 1)
  let S : Set ι := {i | IsProbabilityMeasure (κ i)}
  have hS : Set.range ((↑) : S → ι) ∈ l := by rwa [Subtype.range_coe]
  have (j : S) : IsProbabilityMeasure (κ j) := j.property
  have hlim : TendstoInDistribution (fun (j : S) x ↦
      interpolate (List.ofFn x).length fun k ↦ ((List.ofFn x).lukasiewiczPath k : ℝ) / c j)
      (Filter.comap (↑) l) X (fun j ↦ κ j) P := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ ↦ .of_discrete)
      hXm).2 fun G ↦ ?_
    simpa only [List.length_ofFn, Function.comp_def] using (h G).comp tendsto_comap
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ ↦ .of_discrete)
    (measurable_vervaat.comp_aemeasurable hXm)).1
      (hlim.interpolate_lukasiewiczPath_rotate_vervaatIndex (fun j ↦ ?_)
        (hc.comp tendsto_comap) hX) F
  · rw [← tendsto_comap'_iff hS]
    simpa only [List.length_ofFn, Function.comp_def] using this
  · filter_upwards [ae_cond_mem .of_discrete] with x hx
    simpa [List.sum_ofFn] using hx

/-- **The Łukasiewicz path of large critical trees converges to the Vervaat transform of the
Brownian bridge.** Let `ν` be a probability measure on `ℕ` of mean `1`, finite variance `σ² > 0` and
span `1`. Take the Łukasiewicz path of the Bienaymé–Galton–Watson tree of offspring law `ν`
conditioned to have `n` vertices, divide it by `σ √n` and interpolate it on `[0, 1]` at speed `n`.
As `n → ∞`, the mean of every bounded continuous function of this path converges to its mean for the
Vervaat transform of a Brownian bridge. A variance `Var[·; ν]` that is infinite is `0` by
convention, so `hvar` contains the finiteness. The conditioned law is the zero measure when the tree
has `n` vertices with probability `0`. By the statement for `F = 1`, this happens for finitely many
`n` only. -/
theorem tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw_of_isBrownianBridge
    {ν : Measure ℕ} [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hspan : ν.offspringSpan = 1) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → C(I, ℝ)} (hb : IsBrownianBridge b P)
    (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ)))
          ∂ν.sizeConditionedLaw n) atTop (𝓝 (∫ ω, F (vervaat (b ω)) ∂P)) :=
  have := hb.isProbabilityMeasure
  tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw ν
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (Real.sqrt_pos.2 hvar)) hb.aemeasurable hb.ae_continuousAt_vervaat
    (tendsto_integral_interpolate_lukasiewiczPath_cond hmean hvar hspan hb) F

end Measure

end MeasureTheory
