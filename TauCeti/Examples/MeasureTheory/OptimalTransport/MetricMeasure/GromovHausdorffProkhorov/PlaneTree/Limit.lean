/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree.Limit
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Topology.ContinuousMap.Vervaat
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: scaling limits of size-conditioned trees

Let `b` be a Brownian bridge and `V b` its Vervaat transform, and let `ν` be an offspring law of
variance `σ²`. The first examples take as a hypothesis that the contour function of the tree
conditioned to have `n` vertices, divided by `√n`, converges in distribution to `(2 / σ) V b`, and
deduce limits of the trees in the rooted Gromov–Hausdorff–Prokhorov space.

* With edges of length `1 / √n`, the limit is the tree coded by `(2 / σ) V b`. This is the
  conclusion of Aldous's theorem.
* Without the roots and the measures, the rescaled trees converge in distribution in Mathlib's
  Gromov–Hausdorff space.
* With edges of length `σ / (2 √n)`, the limit is the tree coded by `V b`, for every offspring law
  of finite positive variance. For geometric offspring of parameter `½`, for which the conditioned
  tree is uniform, `σ² = 2` and this length is `1 / √(2 n)`.

The last example shows that the edge lengths have to tend to `0`: a plane tree with at least two
vertices and edges of nonzero length never has the class of a coded tree.
-/

public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti.Examples.PlaneTreeLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → C(I, ℝ)} {ν : Measure ℕ}

/-- **The conclusion of Aldous's theorem, from the convergence of the contour functions.** Let `σ²`
be the variance of the offspring law `ν`. If the contour function of the tree conditioned to have
`n` vertices, divided by `√n`, converges in distribution to `(2 / σ) V b`, then the tree with edges
of length `1 / √n`, its root and the uniform measure on its vertices converges in distribution to
the tree coded by `(2 / σ) V b`. (In Lean `2 / σ` is `0` when the variance is zero or infinite: the
hypothesis then says that the limit is `0`, and the limit tree is a point.) -/
theorem tendsto_integral_scaledTreeClass_sizeConditionedLaw (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto
      (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ • t.contourFunction) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)) ∂P)))
    (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√n)⁻¹) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (codedTreeClass ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω))) ∂P)) :=
  have := hb.isProbabilityMeasure
  tendsto_integral_scaledTreeClass h
    ((measurable_vervaat.comp_aemeasurable hb.aemeasurable).fun_const_smul _)
    (.of_forall fun _ ↦ by positivity)
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) F

/-- Without the roots and the measures, the rescaled trees converge in distribution in the
Gromov–Hausdorff space. -/
example (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto
      (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ • t.contourFunction) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)) ∂P)))
    (F : GromovHausdorff.GHSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (GromovHausdorff.toGHSpace (ScaledTree t (√n)⁻¹))
        ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (GromovHausdorff.toGHSpace
        (CodedTree ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)))) ∂P)) := by
  simpa using tendsto_integral_scaledTreeClass_sizeConditionedLaw hb h (F.compContinuous
    ⟨fun p ↦ p.forgetRoot.toGHSpace,
      GHPSpace.continuous_toGHSpace.comp RootedGHPSpace.continuous_forgetRoot⟩)

/-- With edges of length `σ / (2 √n)` the limit is the tree coded by `V b`, for every offspring law
of finite positive variance `σ²`. (The variance is `0` in Lean when it is infinite, so `hσ` implies
that it is finite.) -/
theorem tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat
    (hσ : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto
      (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ • t.contourFunction) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)) ∂P)))
    (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√Var[fun k : ℕ ↦ (k : ℝ); ν] / 2 * (√n)⁻¹))
      ∂ν.sizeConditionedLaw n) atTop (𝓝 (∫ ω, F (codedTreeClass (vervaat (b ω))) ∂P)) := by
  have := hb.isProbabilityMeasure
  set c := √Var[fun k : ℕ ↦ (k : ℝ); ν]
  have hc0 : c ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  refine tendsto_integral_scaledTreeClass (fun G ↦ ?_)
    (measurable_vervaat.comp_aemeasurable hb.aemeasurable) (.of_forall fun _ ↦ by positivity)
    (by simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (c / 2)) F
  -- Multiply the coding functions by `σ / 2`.
  have := h (G.compContinuous ⟨fun g ↦ (c / 2) • g, continuous_const_smul _⟩)
  simpa [smul_smul, div_mul_div_cancel₀, hc0] using this

/-- For geometric offspring of parameter `½` the conditioned tree is uniform, and with edges of
length `1 / √(2 n)` the limit is the tree coded by `V b`. -/
example (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ t, F ((√n)⁻¹ • t.contourFunction)
        ∂(geometricMeasure half).sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (√2 • vervaat (b ω)) ∂P)))
    (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√(2 * n))⁻¹)
        ∂(geometricMeasure half).sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (codedTreeClass (vervaat (b ω))) ∂P)) := by
  have hvar := GaltonWatsonLocalLimit.variance_geometricMeasure_half
  have hscale (n : ℕ) : √2 / 2 * (√n)⁻¹ = (√(2 * n))⁻¹ := by
    rw [Real.sqrt_mul zero_le_two, mul_inv, Real.sqrt_div_self]
  have := tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat (ν := geometricMeasure half)
    (by simp [hvar]) hb
    (by simpa only [hvar, Real.div_sqrt] using h) F
  simpa only [hvar, hscale] using this

/-- The edge lengths have to tend to `0`: a plane tree with at least two vertices and edges of
nonzero length has finitely many points, while a coded tree is connected, so no continuous function
codes a tree with the same class. -/
example (t : PlaneTree Unit) (ht : 1 < t.size) {a : ℝ} (ha : a ≠ 0) (g : C(I, ℝ)) :
    scaledTreeClass t a ≠ codedTreeClass g := by
  intro h
  rw [scaledTreeClass_def, codedTreeClass_def] at h
  obtain ⟨e, -, -⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 h
  have := (isRealTree_codedTree g).pathConnectedSpace
  have : Finite (CodedTree g) := .of_equiv _ e.toEquiv
  have : Subsingleton (CodedTree g) := subsingleton_of_preconnected_totallyDisconnected
  have := (e.injective.comp (ScaledTree.injective_vertex t ha)).subsingleton
  have := Fintype.card_le_one_iff_subsingleton.2 this
  rw [card_treeVertex] at this
  omega

end TauCeti.Examples.PlaneTreeLimit
