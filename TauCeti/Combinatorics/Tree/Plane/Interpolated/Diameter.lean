/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Combinatorics.Tree.Plane.Graph.Basic
public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Topology.MetricSpace.RealTree.CodedTree
import TauCeti.Topology.UnitInterval

/-!
# The height and the diameter of a plane tree, from its contour function

The height of a plane tree `t` is the largest value of its contour function `C`
(`TauCeti.PlaneTree.iSup_contourFunction`). Here the diameter of `t`, the largest number of edges
between two vertices, is read off the contour function too: it is the largest value of
`d_C(s, t) = C s + C t - 2 m_C(s, t)`, where `m_C(s, t)` is the minimum of `C` between `s` and `t`.
In other words, `t` and the real tree coded by `C` have the same diameter, although the real tree
also contains the points inside the edges.

Both are continuous functions of the contour function. So if the contour functions of random plane
trees, multiplied by constants `a i` that are eventually nonnegative, converge in distribution to a
random continuous function `Z`, then the heights and the diameters, multiplied by the same
constants, converge jointly in distribution to the largest value of `|Z|` and the largest value of
`d_Z`.

## Main results

* `TauCeti.PlaneTree.iSup_codingDist_contourFunction`: the largest value of `d_C` is the diameter of
  the tree.
* `MeasureTheory.TendstoInDistribution.planeTree_height_prodMk_diam`: the joint limit of the heights
  and the diameters, for random plane trees on arbitrary probability spaces.
* `TauCeti.PlaneTree.tendsto_integral_height_diam`: the joint limit for measures on plane trees,
  which need not be probability measures.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §2.2, p. 277, for the
  real tree coded by the contour function of a plane tree.
-/

public section

open Filter MeasureTheory Set unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti.PlaneTree

variable {α : Type*}

/-- For the pseudometric coded by the contour function, every time `s` is at most as far from a
given time `r` as the time of some step of the walk. -/
theorem exists_codingDist_contourFunction_le (t : PlaneTree α) (s r : I) :
    ∃ k, codingDist t.contourFunction s r ≤ codingDist t.contourFunction (t.contourTime k) r := by
  set N := 2 * (t.size - 1)
  have hsN : (N : ℝ) * s ≤ N := mul_le_of_le_one_right N.cast_nonneg s.property.2
  obtain ⟨hle, hlt⟩ := natCast_mul_mem_Ico_floor N s
  -- The time `s` is in the step from `k` to `j`; if `s = 1`, both are the last step.
  set k := ⌊(N : ℝ) * s⌋₊
  set j := min (k + 1) N
  have hsj : (N : ℝ) * s ≤ j := by simpa [j] using ⟨hlt.le, hsN⟩
  have hjk : (j : ℝ) ≤ k + 1 := by exact_mod_cast min_le_left (k + 1) N
  have hk : (N : ℝ) * t.contourTime k = k := mul_contourTime (Nat.floor_le_of_le hsN)
  have hj : (N : ℝ) * t.contourTime j = j := mul_contourTime (min_le_right _ _)
  have hks : (N : ℝ) * t.contourTime k ∈ Icc (k : ℝ) (k + 1) := by simp [hk]
  have hjs : (N : ℝ) * t.contourTime j ∈ Icc (k : ℝ) (k + 1) := hj ▸ ⟨hle.trans hsj, hjk⟩
  -- The point coded by `s` is on the segment between the points coded by the ends of this step.
  have hmem : CodedTree.proj t.contourFunction s ∈
      treeSegment (CodedTree.proj t.contourFunction (t.contourTime k))
        (CodedTree.proj t.contourFunction (t.contourTime j)) := by
    simp only [mem_treeSegment, CodedTree.dist_proj, contourFunction_eq_interpolate]
    rw [codingDist_interpolate_of_mem_Icc _ hks ⟨hle, hlt.le⟩,
      codingDist_interpolate_of_mem_Icc _ ⟨hle, hlt.le⟩ hjs,
      codingDist_interpolate_of_mem_Icc _ hks hjs, ← add_mul, hk, hj,
      abs_of_nonpos (sub_nonpos.2 hle), abs_of_nonpos (sub_nonpos.2 hsj),
      abs_of_nonpos (sub_nonpos.2 (hle.trans hsj))]
    ring
  have h := (CodedTree.fourPointCondition _).dist_le_max_of_mem_treeSegment hmem
    (CodedTree.proj _ r)
  simp only [CodedTree.dist_proj, le_max_iff] at h
  exact h.elim (⟨k, ·⟩) (⟨j, ·⟩)

/-- **The diameter of a plane tree, from its contour function**: the largest value of the
pseudodistance coded by the contour function is the diameter of the graph of the tree. -/
@[simp]
theorem iSup_codingDist_contourFunction (t : PlaneTree α) :
    ⨆ p : I × I, codingDist t.contourFunction p.1 p.2 = t.graph.diam := by
  apply le_antisymm
  · refine ciSup_le fun p ↦ ?_
    obtain ⟨j, hj⟩ := t.exists_codingDist_contourFunction_le p.1 p.2
    obtain ⟨k, hk⟩ := t.exists_codingDist_contourFunction_le p.2 (t.contourTime j)
    have hjk := SimpleGraph.dist_le_diam t.ediam_graph_ne_top
      (u := ⟨_, t.contourAddresses_getD_mem_vertices k⟩)
      (v := ⟨_, t.contourAddresses_getD_mem_vertices j⟩)
    rw [dist_graph] at hjk
    calc codingDist t.contourFunction p.1 p.2
        ≤ codingDist t.contourFunction p.2 (t.contourTime j) := hj.trans_eq (codingDist_comm _ _ _)
      _ ≤ codingDist t.contourFunction (t.contourTime k) (t.contourTime j) := hk
      _ ≤ t.graph.diam := by
        rw [codingDist_contourFunction]
        exact_mod_cast hjk
  · obtain ⟨u, v, h⟩ := t.graph.exists_dist_eq_diam
    have huv := CodedTree.codingDist_le_diam t.contourFunction
      (t.contourTime (t.contourAddresses.idxOf u.val))
      (t.contourTime (t.contourAddresses.idxOf v.val))
    rwa [codingDist_contourFunction, contourAddresses_getD_idxOf u.property,
      contourAddresses_getD_idxOf v.property, ← dist_graph, h, CodedTree.diam_univ] at huv

/-- For `a ≥ 0`, the largest value of the pseudodistance coded by `a` times the contour function is
`a` times the diameter of the graph of the tree. -/
theorem iSup_codingDist_smul_contourFunction (t : PlaneTree α) {a : ℝ} (ha : 0 ≤ a) :
    ⨆ p : I × I, codingDist (a • t.contourFunction) p.1 p.2 = a * t.graph.diam := by
  rw [iSup_codingDist_smul ha, iSup_codingDist_contourFunction]

/-- **Scaling limits of heights and diameters, for measures on plane trees.** Let `ρ i` be measures
on plane trees and `a i` real numbers, eventually nonnegative along a filter. If, under `ρ i`, the
contour function multiplied by `a i` converges in distribution to `Z`, then the height and the
diameter of the tree, multiplied by `a i`, converge jointly in distribution to the largest value of
`|Z|` and the largest value of `d_Z(s, t) = Z s + Z t - 2 m_Z(s, t)`, where `m_Z(s, t)` is the
minimum of `Z` between `s` and `t` (`TauCeti.codingMin`).

Both convergences are stated for the integrals of bounded continuous functions, and the `ρ i` need
not be probability measures. No measurability is assumed: the integrals describe laws only when `Z`
and the contour functions are almost everywhere measurable, since Lean gives the value `0` to the
integral of a function that is not. -/
theorem tendsto_integral_height_diam {ι Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {l : Filter ι} {_ : MeasurableSpace (PlaneTree α)} {ρ : ι → Measure (PlaneTree α)} {a : ι → ℝ}
    {Z : Ω → C(I, ℝ)}
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun i ↦ ∫ t, F (a i • t.contourFunction) ∂ρ i) l
      (𝓝 (∫ ω, F (Z ω) ∂P)))
    (ha : ∀ᶠ i in l, 0 ≤ a i) (F : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ t, F (a i * t.height, a i * t.graph.diam) ∂ρ i) l
      (𝓝 (∫ ω, F (‖Z ω‖, ⨆ p : I × I, codingDist (Z ω) p.1 p.2) ∂P)) := by
  refine (h (F.compContinuous
    ⟨_, continuous_norm.prodMk lipschitzWith_iSup_codingDist.continuous⟩)).congr' ?_
  filter_upwards [ha] with i hi
  simp [norm_smul, abs_of_nonneg hi, iSup_codingDist_smul_contourFunction _ hi]

end TauCeti.PlaneTree

open TauCeti

/-- **Scaling limits of heights and diameters of random plane trees.** Let `T i` be random plane
trees and `a i` real numbers, eventually nonnegative along a filter. If the contour functions
multiplied by `a i` converge in distribution to `Z`, then the heights and the diameters of the
trees, multiplied by `a i`, converge jointly in distribution to the largest value of `|Z|` and the
largest value of `d_Z(s, t) = Z s + Z t - 2 m_Z(s, t)`, where `m_Z(s, t)` is the minimum of `Z`
between `s` and `t` (`TauCeti.codingMin`). -/
theorem MeasureTheory.TendstoInDistribution.planeTree_height_prodMk_diam {ι α Ω' : Type*}
    {Ω : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {_ : MeasurableSpace Ω'} {P : Measure Ω'}
    [IsProbabilityMeasure P] {l : Filter ι} {T : ∀ i, Ω i → PlaneTree α} {a : ι → ℝ}
    {Z : Ω' → C(I, ℝ)}
    (h : TendstoInDistribution (fun i ω ↦ a i • (T i ω).contourFunction) l Z μ P)
    (ha : ∀ᶠ i in l, 0 ≤ a i) :
    TendstoInDistribution
      (fun i ω ↦ (a i * ((T i ω).height : ℝ), a i * ((T i ω).graph.diam : ℝ))) l
      (fun ω ↦ (‖Z ω‖, ⨆ p : I × I, codingDist (Z ω) p.1 p.2)) μ P := by
  have hG : Continuous fun g : C(I, ℝ) ↦ (‖g‖, ⨆ p : I × I, codingDist g p.1 p.2) :=
    continuous_norm.prodMk lipschitzWith_iSup_codingDist.continuous
  refine (h.continuous_comp hG).congr' (fun i ↦ ?_)
    (ha.mono fun i hi ↦ .of_forall fun ω ↦ ?_) .rfl
  · -- For `a i < 0`, use the path multiplied by `-a i`.
    have hm := h.forall_aemeasurable i
    rcases le_total 0 (a i) with hi | hi
    · simpa [Function.comp_def, norm_smul, abs_of_nonneg hi,
        PlaneTree.iSup_codingDist_smul_contourFunction _ hi] using
          hG.measurable.comp_aemeasurable hm
    · simpa [Function.comp_def, Pi.neg_def, ← neg_smul, norm_smul, abs_of_nonpos hi,
        PlaneTree.iSup_codingDist_smul_contourFunction _ (neg_nonneg.2 hi)] using
          (hG.measurable.comp_aemeasurable hm.neg).neg
  · simp [norm_smul, abs_of_nonneg hi, PlaneTree.iSup_codingDist_smul_contourFunction _ hi]
