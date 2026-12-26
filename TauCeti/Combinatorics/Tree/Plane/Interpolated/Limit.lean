/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Height
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Height functions and contour functions of large random plane trees

Let `T i` be random plane trees with at least `n i` vertices, and `c i` scaling factors with
`n i * c i → ∞`, for instance `c i = 1 / √(n i)` with `n i → ∞`. If the laws of the rescaled contour
functions `c i • C` form a tight set of measures on `C([0, 1])`, the rescaled height functions
`c i • H` are uniformly close to them in probability. So when the contour functions converge in
distribution, the height functions converge jointly with them, to the same limit.

Tightness of the contour functions need only be known before a time `a ≥ 1/2` when the law of the
tree is invariant under mirror images, as is the case for simply generated trees and for
Bienaymé–Galton–Watson trees conditioned on their size: the mirror image reverses the contour
function. It does not reverse the height function, which is why the latter is compared with the
contour function rather than studied in the same way.

## Main results

* `TauCeti.PlaneTree.tendstoInProbability_dist_smul_heightFunction_smul_contourFunction`: the
  uniform distance between the rescaled functions tends to `0` in probability.
* `TauCeti.PlaneTree.tendstoInDistribution_smul_heightFunction_prodMk_smul_contourFunction`: joint
  convergence in distribution.
* `TauCeti.PlaneTree.isTightMeasureSet_range_map_smul_contourFunction_of_stopAt`: tightness of the
  contour functions from tightness before a time `a ≥ 1/2`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078 (2013),
  arXiv:1109.4138v3, proof of Theorem 3, pp. 13–14.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.StableTrees.ExactContourGlobal` (`tendsto_contourHeightError`): an earlier
  formalization of the comparison in probability, for Bienaymé–Galton–Watson trees conditioned on
  their size and offspring laws in a stable domain of attraction, along a sequence of sizes. Here
  the trees, the scaling factors and the filter are arbitrary, and tightness is an assumption.
-/

public section

open Filter MeasureTheory Set Topology unitInterval

namespace TauCeti

namespace PlaneTree

section Comparison

variable {α : Type*}

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {T : ∀ i, Ω i → PlaneTree α} {n : ι → ℕ} {c : ι → ℝ}

/-- **Height functions follow contour functions.** Let `T i` be random plane trees with at least
`n i` vertices, almost surely, and let `n i * c i → ∞`. If the laws of the contour functions
multiplied by `c i` are tight, the uniform distance between the height function and the contour
function, both multiplied by `c i`, tends to `0` in probability. -/
theorem tendstoInProbability_dist_smul_heightFunction_smul_contourFunction {l : Filter ι}
    (hC : ∀ᶠ i in l, AEMeasurable (fun ω ↦ c i • (T i ω).contourFunction) (μ i))
    (htight : IsTightMeasureSet
      (range fun i ↦ (μ i).map fun ω ↦ c i • (T i ω).contourFunction))
    (hsize : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, n i ≤ (T i ω).size)
    (hc : Tendsto (fun i ↦ n i * c i) l atTop) :
    TendstoInProbability μ
      (fun i ω ↦ dist (c i • (T i ω).heightFunction) (c i • (T i ω).contourFunction)) l 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  -- Up to probability `η`, the contour functions stay in a compact set `K`, which is bounded and
  -- equicontinuous.
  obtain ⟨K, hK, hKη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight η hη
  obtain ⟨R, -, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hKδ⟩ := Metric.uniformEquicontinuous_iff.1
    (CompactSpace.uniformEquicontinuous_of_equicontinuous hK.equicontinuous) (ε / 2) (half_pos hε)
  filter_upwards [hC, hsize, hc.eventually_gt_atTop (2 * R / δ)] with i hCi hsi hci
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply hCi Kᶜ).trans (hKη _ ⟨i, rfl⟩))
  filter_upwards [hsi] with ω hω hdist hmem
  have := (T i ω).dist_smul_heightFunction_smul_contourFunction_le hδ hω hci
    (hR _ hmem) fun u v huv ↦ hKδ u v huv ⟨_, hmem⟩
  simp only [Real.dist_eq, sub_zero, abs_dist] at hdist
  linarith

end Comparison

section Distribution

variable {α : Type*} {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {T : ∀ i, Ω i → PlaneTree α} {n : ℕ → ℕ} {c : ℕ → ℝ}
  {Z : Ω' → C(I, ℝ)}

/-- **Joint convergence of height and contour functions.** Let `T i` be a sequence of random plane
trees with at least `n i` vertices, almost surely, and let `n i * c i → ∞`. If the contour functions
multiplied by `c i` converge in distribution to `Z`, the pairs of the height function and the
contour function, both multiplied by `c i`, converge in distribution to `(Z, Z)`. -/
theorem tendstoInDistribution_smul_heightFunction_prodMk_smul_contourFunction
    (hC : TendstoInDistribution (fun i ω ↦ c i • (T i ω).contourFunction) atTop Z μ μ')
    (hH : ∀ i, AEMeasurable (fun ω ↦ c i • (T i ω).heightFunction) (μ i))
    (hsize : ∀ᶠ i in atTop, ∀ᵐ ω ∂μ i, n i ≤ (T i ω).size)
    (hc : Tendsto (fun i ↦ n i * c i) atTop atTop) :
    TendstoInDistribution
      (fun i ω ↦ (c i • (T i ω).heightFunction, c i • (T i ω).contourFunction)) atTop
      (fun ω ↦ (Z ω, Z ω)) μ μ' := by
  have htight : IsTightMeasureSet
      (range fun i ↦ (μ i).map fun ω ↦ c i • (T i ω).contourFunction) := by
    simpa only [Measure.coe_toProbabilityMeasure] using
      isTightMeasureSet_range_of_tendsto hC.tendsto
  exact hC.prodMk_of_tendstoInProbability_dist hH <|
    tendstoInProbability_dist_smul_heightFunction_smul_contourFunction
      (.of_forall hC.forall_aemeasurable) htight hsize hc

end Distribution

section Mirror

variable {ι : Type*} {P : ι → Measure (PlaneTree Unit)} {c : ι → ℝ}

/-- **Tightness of contour functions from their beginning.** If laws of plane trees are invariant
under mirror images and `a ≥ 1/2`, the laws of the rescaled contour functions are tight as soon as
the laws of the rescaled contour functions stopped at the time `a` are. -/
theorem isTightMeasureSet_range_map_smul_contourFunction_of_stopAt
    (hP : ∀ i, (P i).map mirror = P i) {a : I} (ha : (1 / 2 : ℝ) ≤ a)
    (h : IsTightMeasureSet
      (range fun i ↦ (P i).map fun t ↦ stopAt a (c i • t.contourFunction))) :
    IsTightMeasureSet (range fun i ↦ (P i).map fun t ↦ c i • t.contourFunction) := by
  have hC (i : ι) : Measurable fun t : PlaneTree Unit ↦ c i • t.contourFunction :=
    measurable_from_top
  have hS : Measurable fun f : C(I, ℝ) ↦ stopAt a (f.comp ⟨σ, continuous_symm⟩) :=
    ((continuous_stopAt a).comp (ContinuousMap.continuous_precomp _)).measurable
  -- The reversed contour function is the contour function of the mirror image.
  have hrev (i : ι) :
      (P i).map (fun t ↦ stopAt a ((c i • t.contourFunction).comp ⟨σ, continuous_symm⟩)) =
        (P i).map fun t ↦ stopAt a (c i • t.contourFunction) := by
    conv_rhs => rw [← hP i, Measure.map_map measurable_from_top measurable_from_top]
    simp only [Function.comp_def, contourFunction_mirror, ContinuousMap.smul_comp]
  refine (isTightMeasureSet_iff_map_stopAt_and_map_stopAt_comp_symm ha).2 ⟨?_, ?_⟩
  · rw [← range_comp]
    simpa only [Function.comp_def, Measure.map_map (continuous_stopAt a).measurable (hC _)] using h
  · rw [← range_comp]
    simpa only [Function.comp_def, Measure.map_map hS (hC _), hrev] using h

end Mirror

end PlaneTree

end TauCeti
