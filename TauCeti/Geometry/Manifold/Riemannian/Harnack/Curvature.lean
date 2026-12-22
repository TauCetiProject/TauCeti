/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Bounds
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Pointwise curvature bounds from Harnack comparison

The intrinsic Harnack comparison controls the full curvature norm at an earlier point
under curvature-operator nonnegativity and scalar monotonicity at that point. For metric
families, this bound gives uniform decay on the queried earlier balls and time sets when
the later center scalar values tend to zero and the local hypotheses hold eventually.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Section 41 and Appendix F.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- At a point of the earlier metric ball, curvature-operator nonnegativity, scalar
monotonicity, and the intrinsic Harnack comparison bound the full curvature norm
in terms of a later scalar cap at the center. -/
theorem riemannCurvatureNorm_le_of_later_scalarCurvature_le
    {a b r C : ℝ} (hab : a < b) (x : M) (s : ℝ) (y : M)
    (hy : riemannianEDist I (toWithMetric (g a) y) (toWithMetric (g a) x) < ENNReal.ofReal r)
    (hscalar : (g b).scalarCurvature x ≤ C)
    (hpos : (g s).HasNonnegativeCurvatureOperatorAt y)
    (hmono : (g s).scalarCurvature y ≤ (g a).scalarCurvature y)
    (hcompare :
      let d := riemannianEDist I (toWithMetric (g a) y) (toWithMetric (g a) x)
      (g a).scalarCurvature y ≤ (g b).scalarCurvature x *
        Real.exp (d.toReal ^ 2 / (2 * (b - a)))) :
    (g s).riemannCurvatureNorm y ≤ max C 0 * Real.exp (r ^ 2 / (2 * (b - a))) := by
  have hd := (ENNReal.toReal_lt_of_lt_ofReal hy).le
  have hcap := hscalar.trans (le_max_left C 0)
  calc
    (g s).riemannCurvatureNorm y ≤ (g s).scalarCurvature y :=
      (g s).riemannCurvatureNorm_le_scalarCurvature y hpos
    _ ≤ (g a).scalarCurvature y := hmono
    _ ≤ _ := hcompare.trans (by gcongr)

end Pointwise

variable {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, T2Space (M i)] [∀ i, IsManifold I ∞ (M i)]
  {g : ∀ i, ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M i → Type _)}
  {L : Filter ι} {a b r : ℝ}

/-- Vanishing later scalar curvature and eventual local curvature-operator nonnegativity,
scalar monotonicity, and Harnack comparison give uniform curvature decay on the earlier
balls at the indicated times. The underlying manifolds may vary. -/
theorem eventually_riemannCurvatureNorm_lt_of_scalarCurvature_tendsto_zero
    (hab : a < b) (x : ∀ i, M i) (U : ι → Set ℝ)
    (hscalar : Tendsto (fun i ↦ (g i b).scalarCurvature (x i)) L (𝓝 0))
    (hpos : ∀ᶠ i in L, ∀ s ∈ U i, ∀ y : M i,
      riemannianEDist I (toWithMetric (g i a) y) (toWithMetric (g i a) (x i)) < ENNReal.ofReal r →
      (g i s).HasNonnegativeCurvatureOperatorAt y)
    (hmono : ∀ᶠ i in L, ∀ s ∈ U i, ∀ y : M i,
      riemannianEDist I (toWithMetric (g i a) y) (toWithMetric (g i a) (x i)) < ENNReal.ofReal r →
      (g i s).scalarCurvature y ≤ (g i a).scalarCurvature y)
    (hcompare : ∀ᶠ i in L, ∀ y : M i,
      let d := riemannianEDist I (toWithMetric (g i a) y) (toWithMetric (g i a) (x i))
      d < ENNReal.ofReal r →
        (g i a).scalarCurvature y ≤ (g i b).scalarCurvature (x i) *
          Real.exp (d.toReal ^ 2 / (2 * (b - a))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ s ∈ U i, ∀ y : M i,
      riemannianEDist I (toWithMetric (g i a) y) (toWithMetric (g i a) (x i)) < ENNReal.ofReal r →
      (g i s).riemannCurvatureNorm y < ε := by
  have hlimit : Tendsto (fun i ↦
      max ((g i b).scalarCurvature (x i)) 0 * Real.exp (r ^ 2 / (2 * (b - a)))) L (𝓝 0) := by
    simpa only [max_self, zero_mul] using
      (hscalar.max (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ)) L (𝓝 0))).mul_const
        (Real.exp (r ^ 2 / (2 * (b - a))))
  filter_upwards [hpos, hmono, hcompare, hlimit.eventually_lt_const hε] with i hi hmi hci hsmall
  intro s hs y hy
  exact (riemannCurvatureNorm_le_of_later_scalarCurvature_le hab (x i) s y hy
    le_rfl (hi s hs y hy) (hmi s hs y hy) (hci y hy)).trans_lt hsmall

end TauCeti.Manifold
