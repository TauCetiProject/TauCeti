/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Diameter
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree
public import TauCeti.Probability.BrownianMotion.ContinuumRandomTree
public import TauCeti.Probability.GaltonWatson.ConditionedTree
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Examples: heights and diameters of plane trees

The cherry has height `1` and diameter `2`: the diameter is attained at its two leaves, not at the
root. A plane tree and the tree coded by its contour function have the same height and the same
diameter, for all edge lengths.

Let `b` be a Brownian bridge, `V b` its Vervaat transform and `ν` an offspring law of variance `σ²`.
Suppose that the contour function of the tree conditioned to have `n` vertices, divided by `√n`,
converges in distribution to `(2 / σ) V b`. Then the height and the diameter of this tree, divided
by `√n`, converge jointly in distribution

* to `(2 / σ) max (V b)` and `(2 / σ) max d_{V b}`;
* in other words, to the height and the diameter of the Brownian continuum random tree, divided
  by `σ`.
-/

public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti.Examples.InterpolatedDiameter

open PlaneTree

/-- The cherry, whose root has two children and no other descendants, has height `1` and
diameter `2`. -/
example : (node () [leaf (), leaf ()]).height = 1 ∧
    (node () [leaf (), leaf ()]).graph.diam = 2 := by
  set t := node () [leaf (), leaf ()] with ht
  have hv : t.vertices = [[], [1], [2]] := by simp [ht]
  refine ⟨by simp [ht], le_antisymm ?_ ?_⟩
  · obtain ⟨⟨u, hu⟩, ⟨v, hv'⟩, h⟩ := t.graph.exists_dist_eq_diam
    rw [← h, dist_graph]
    rw [hv] at hu hv'
    fin_cases hu <;> fin_cases hv' <;> simp
  · simpa [dist_graph] using SimpleGraph.dist_le_diam t.ediam_graph_ne_top
      (u := ⟨[1], by simp [hv]⟩) (v := ⟨[2], by simp [hv]⟩)

/-- In the rooted Gromov–Hausdorff–Prokhorov space, the class of a plane tree with edges of length
`a ≥ 0` has the same height and the same diameter as the class of the tree coded by `a` times the
contour function. -/
example (t : PlaneTree Unit) {a : ℝ} (ha : 0 ≤ a) :
    (scaledTreeClass t a).height = (codedTreeClass (a • t.contourFunction)).height ∧
      (scaledTreeClass t a).forgetRoot.toGHSpace.diam =
        (codedTreeClass (a • t.contourFunction)).forgetRoot.toGHSpace.diam := by
  constructor
  · rw [height_scaledTreeClass, abs_of_nonneg ha, height_codedTreeClass_smul ha,
      height_codedTreeClass fun s ↦ by simpa using t.contourFunction_nonneg s,
      contourFunction_apply_zero, sub_zero, iSup_contourFunction]
  · rw [diam_codedTreeClass, iSup_codingDist_smul ha, iSup_codingDist_contourFunction]
    simp [abs_of_nonneg ha]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → C(I, ℝ)} {ν : Measure ℕ}

/-- Suppose that the integrals of the bounded continuous functions of the contour function of the
tree conditioned to have `n` vertices, divided by `√n`, converge to those of `(2 / σ) V b`. Then the
integrals of the bounded continuous functions of the height and the diameter of this tree, divided
by `√n`, converge to those of `(2 / σ) max (V b)` and `(2 / σ) max d_{V b}`. Here `b` can be any
function with values in the paths, and `P` any measure. When `P` and the conditioned laws are
probability measures and `V b` is almost everywhere measurable, these are convergences in
distribution. (In Lean `2 / σ` is `0` when the variance is zero or infinite: the integrand in the
limit of the hypothesis is then the constant `F 0`, the value of `F` at the zero path.) -/
theorem tendsto_integral_height_diam_sizeConditionedLaw
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto
      (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ • t.contourFunction) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)) ∂P)))
    (F : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ * t.height, (√n)⁻¹ * t.graph.diam)
      ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν] * ⨆ s, vervaat (b ω) s,
        2 / √Var[fun k : ℕ ↦ (k : ℝ); ν] *
          ⨆ p : I × I, codingDist (vervaat (b ω)) p.1 p.2) ∂P)) := by
  have hc : 0 ≤ 2 / √Var[fun k : ℕ ↦ (k : ℝ); ν] := by positivity
  simpa only [norm_smul, Real.norm_of_nonneg hc, norm_eq_iSup_of_nonneg (vervaat_nonneg _),
    iSup_codingDist_smul hc]
    using tendsto_integral_height_diam h (.of_forall fun _ ↦ by positivity) F

/-- Under the same hypothesis, the height and the diameter of a large conditioned tree, divided by
`√n`, converge in distribution to those of the Brownian continuum random tree, divided by `σ`. (In
Lean `σ⁻¹` is `0` when the variance is zero or infinite.) -/
example (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto
      (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ • t.contourFunction) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)) ∂P)))
    (F : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ * t.height, (√n)⁻¹ * t.graph.diam)
      ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ p, F ((√Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ * p.height,
        (√Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ * p.forgetRoot.toGHSpace.diam) ∂crtMeasure)) := by
  convert tendsto_integral_height_diam_sizeConditionedLaw h F using 2
  have hF : Continuous fun p : RootedGHPSpace ↦ F ((√Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ * p.height,
      (√Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ * p.forgetRoot.toGHSpace.diam) := by fun_prop
  rw [← hb.hasLaw_crtClass_vervaat.integral_comp hF.aestronglyMeasurable]
  simp only [Function.comp_apply, height_crtClass_vervaat, diam_crtClass, inv_mul_eq_div,
    div_mul_eq_mul_div]

end TauCeti.Examples.InterpolatedDiameter
