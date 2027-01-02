/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Measures of half-spaces

## Continuity in the half-space

We give a continuity criterion for the measure of sets defined by a varying strict inequality.
For a finite measure on a real inner product space with measurable open sets, it shows that the
mass of an open half-space varies continuously with its normal and offset wherever the equality
set is null.
This lets one apply topological existence theorems to families of cuts, even when the normal
vanishes and the offset is nonzero.

## Centrally symmetric measures

Let `μ` be a measure invariant under the point reflection in `c`. The reflection exchanges the
half-spaces `{x | b < ⟪a, x⟫}` and `{x | ⟪a, x⟫ < 2 ⟪a, c⟫ - b}`, so they have equal mass
(`MeasureTheory.MeasurePreserving.measure_setOf_lt_inner_eq_of_pointReflection`). In particular
every hyperplane through `c` has equal mass on its two open sides. If `μ` is finite and `c` lies in
its support, and open sets are measurable, no other hyperplane does
(`MeasureTheory.MeasurePreserving.measure_setOf_inner_lt_eq_iff_of_pointReflection`).

A measure invariant under translations and negation, such as an additive Haar measure, is invariant
under every point reflection (`MeasureTheory.Measure.measurePreserving_pointReflection`).

Suppose that open sets are measurable and that `c` lies in the support of the invariant measure `μ`,
which may be infinite. Let `s` be a neighbourhood of `c` of finite measure which is symmetric about
`c`, such as a ball with centre `c`. Then the restriction of `μ` to `s` is bisected exactly by the
hyperplanes through `c`
(`MeasureTheory.MeasurePreserving.restrict_setOf_inner_lt_eq_iff_of_pointReflection`).

## Dimension one

On the line a half-space is a ray, and the cut with normal `a ≠ 0` and offset `b` is the cut at the
point `b / a` (`MeasureTheory.Measure.measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi`).
-/

public section

namespace MeasureTheory.Measure

open Filter Topology

/-- Let `μ` be a finite measure and `p` a parameter with a countable neighbourhood basis.
Suppose `f` and `g` take values in a linear order with closed order relation and the sets
`{x | f q x < g q x}` are measurable. Their measures vary continuously at `p` if, for almost
every `x`, both sides are continuous in `q` at `p` and unequal there. -/
theorem continuousAt_measure_setOf_lt {α β γ : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [LinearOrder γ] [TopologicalSpace γ] [OrderClosedTopology γ] (μ : Measure α) [IsFiniteMeasure μ]
    {p : β} [(𝓝 p).IsCountablyGenerated] {f g : β → α → γ}
    (hm : ∀ q, MeasurableSet {x | f q x < g q x})
    (hf : ∀ᵐ x ∂μ, ContinuousAt (fun q ↦ f q x) p)
    (hg : ∀ᵐ x ∂μ, ContinuousAt (fun q ↦ g q x) p)
    (hp : μ {x | f p x = g p x} = 0) :
    ContinuousAt (fun q ↦ μ {x | f q x < g q x}) p := by
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 p) (hm p) hm ?_
  filter_upwards [hf, hg, measure_eq_zero_iff_ae_notMem.1 hp] with x hfx hgx hx
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [hfx.eventually_lt hgx h] with q hq
    exact iff_of_true hq h
  · filter_upwards [hgx.eventually_lt hfx h] with q hq
    exact iff_of_false hq.not_gt h.not_gt

/-- For a finite measure `μ` on a real inner product space with measurable open sets, the measure
of `{x | b < ⟪a, x⟫}` is jointly continuous in `(a, b)` wherever the level set `{x | ⟪a, x⟫ = b}`
has measure zero. -/
theorem continuousAt_measure_setOf_lt_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {p : E × ℝ}
    (hp : μ {x | inner ℝ p.1 x = p.2} = 0) :
    ContinuousAt (fun q : E × ℝ ↦ μ {x | q.2 < inner ℝ q.1 x}) p := by
  refine μ.continuousAt_measure_setOf_lt (p := p) (f := fun q _ ↦ q.2)
    (g := fun q x ↦ inner ℝ q.1 x)
    (fun q ↦ ?_) (ae_of_all μ fun _ ↦ continuousAt_snd) (ae_of_all μ fun x ↦ ?_) ?_
  · exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  · fun_prop
  · simpa only [eq_comm] using hp

/-- On the line, the two open sides of the cut with normal `a ≠ 0` and offset `b` have equal measure
exactly when the two open rays from `b / a` do. -/
theorem measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    μ {x | inner ℝ a x < b} = μ {x | b < inner ℝ a x} ↔
      μ (Set.Iio (b / a)) = μ (Set.Ioi (b / a)) := by
  rcases ha.lt_or_gt with ha | ha
  · simp only [RCLike.inner_apply, conj_trivial, ← lt_div_iff_of_neg ha, ← div_lt_iff_of_neg ha,
      Set.Iio_def, Set.Ioi_def, eq_comm]
  · simp only [RCLike.inner_apply, conj_trivial, ← lt_div_iff₀ ha, ← div_lt_iff₀ ha,
      Set.Iio_def, Set.Ioi_def]

end MeasureTheory.Measure

namespace MeasureTheory.MeasurePreserving

open Measure Topology

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {c : E}

/-- For a measure invariant under the point reflection in `c`, the open half-spaces
`{x | b < ⟪a, x⟫}` and `{x | ⟪a, x⟫ < 2 ⟪a, c⟫ - b}`, mirror images of each other in `c`, have
equal measure. -/
theorem measure_setOf_lt_inner_eq_of_pointReflection
    (hμ : MeasurePreserving (Equiv.pointReflection c) μ μ) (a : E) (b : ℝ) :
    μ {x | b < inner ℝ a x} = μ {x | inner ℝ a x < 2 * inner ℝ a c - b} := by
  rw [← hμ.measure_preimage_emb (MeasurableEquiv.ofInvolutive _
    (Equiv.pointReflection_involutive c) hμ.measurable).measurableEmbedding]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.pointReflection_apply, vsub_eq_sub,
    vadd_eq_add, inner_add_right, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Let `μ` be a finite measure invariant under the point reflection in a point `c` of its
support. The two open sides of `{x | ⟪a, x⟫ = b}` have equal measure exactly when this set contains
`c`. For `‖a‖ ≠ 0` it is a hyperplane; for `‖a‖ = 0` the two sides are the empty set and the whole
space when `b ≠ 0`, and both empty when `b = 0`. -/
theorem measure_setOf_inner_lt_eq_iff_of_pointReflection [OpensMeasurableSpace E]
    [IsFiniteMeasure μ] (hμ : MeasurePreserving (Equiv.pointReflection c) μ μ)
    (hc : c ∈ μ.support) {a : E} {b : ℝ} :
    μ {x | inner ℝ a x < b} = μ {x | b < inner ℝ a x} ↔ inner ℝ a c = b := by
  -- If `c` lies strictly on the lower side, that side contains the mirror image of the upper one
  -- and, disjoint from it, an open slab around `c`.
  have key (a : E) (b : ℝ) (h : inner ℝ a c < b) :
      μ {x | b < inner ℝ a x} < μ {x | inner ℝ a x < b} := by
    have hcont : Continuous fun x : E ↦ inner ℝ a x := continuous_const.inner continuous_id
    let U : Set E := {x | 2 * inner ℝ a c - b < inner ℝ a x} ∩ {x | inner ℝ a x < b}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
    have hcU : c ∈ U := ⟨by simp only [Set.mem_ofPred_eq]; linarith, h⟩
    have hpos : 0 < μ U := (mem_support_iff_forall c).1 hc U (hU.mem_nhds hcU)
    rw [hμ.measure_setOf_lt_inner_eq_of_pointReflection]
    calc μ {x | inner ℝ a x < 2 * inner ℝ a c - b}
        < μ {x | inner ℝ a x < 2 * inner ℝ a c - b} + μ U :=
          ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
      _ = μ ({x | inner ℝ a x < 2 * inner ℝ a c - b} ∪ U) :=
          (measure_union (Set.disjoint_left.2 fun x (hx : inner ℝ a x < _)
            (hxU : x ∈ U) ↦ lt_asymm hx hxU.1) hU.measurableSet).symm
      _ ≤ μ {x | inner ℝ a x < b} := measure_mono <| Set.union_subset
          (fun x hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; linarith) Set.inter_subset_right
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy (inner ℝ a c) b with hlt | heq | hgt
    · exact absurd h (key a b hlt).ne'
    · exact heq
    · have := key (-a) (-b) (by simpa using hgt)
      simp only [inner_neg_left, neg_lt_neg_iff] at this
      exact absurd h this.ne
  · rw [hμ.measure_setOf_lt_inner_eq_of_pointReflection, h, two_mul, add_sub_cancel_right]

/-- Let `μ` be a measure invariant under the point reflection in a point `c` of its support, and let
`s` be a neighbourhood of `c` of finite measure which is its own mirror image in `c`, such as a ball
with centre `c`. The two open sides of `{x | ⟪a, x⟫ = b}` cut off equal parts of `s` exactly when
this set contains `c`. -/
theorem restrict_setOf_inner_lt_eq_iff_of_pointReflection [OpensMeasurableSpace E]
    (hμ : MeasurePreserving (Equiv.pointReflection c) μ μ) (hc : c ∈ μ.support) {s : Set E}
    (hμs : μ s ≠ ⊤) (hs : Equiv.pointReflection c ⁻¹' s = s) (hcs : s ∈ 𝓝 c) {a : E} {b : ℝ} :
    μ.restrict s {x | inner ℝ a x < b} = μ.restrict s {x | b < inner ℝ a x} ↔
      inner ℝ a c = b := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  refine measure_setOf_inner_lt_eq_iff_of_pointReflection (c := c) ?_ ?_
  · simpa only [hs] using
      hμ.restrict_preimage_emb (MeasurableEquiv.ofInvolutive _
        (Equiv.pointReflection_involutive c) hμ.measurable).measurableEmbedding s
  · exact interior_inter_support ⟨mem_interior_iff_mem_nhds.2 hcs, hc⟩

end MeasureTheory.MeasurePreserving
