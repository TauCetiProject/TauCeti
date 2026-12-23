/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Least sphere area

The least sphere area of a Riemannian metric is the infimum of parametric areas
of `C¹` non-nullhomotopic maps from the unit two-sphere.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Metric Module TauCeti
open scoped ContDiff ENNReal EuclideanSpace Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 1 N] {m : ℕ∞ω}
  (g : ContMDiffRiemannianMetric J m F (TangentSpace J : N → Type _))

/-- The infimum of the areas of all `C¹` non-nullhomotopic maps from the unit two-sphere.
The value is `⊤` when there are no such maps. -/
def leastSphereArea : ℝ≥0∞ :=
  ⨅ f : {f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N) //
    ContMDiff (𝓡 2) J 1 f ∧ ¬f.Nullhomotopic},
      (sphereRoundMetric (n := 2)).parametricArea g f.val

/-- The least sphere area is the infimum over all smoothness and homotopy admissible maps. -/
theorem leastSphereArea_def :
    g.leastSphereArea = ⨅ f : {f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N) //
      ContMDiff (𝓡 2) J 1 f ∧ ¬f.Nullhomotopic},
        (sphereRoundMetric (n := 2)).parametricArea g f.val := (rfl)

/-- A single `C¹` non-nullhomotopic sphere bounds the least sphere area from above. -/
theorem leastSphereArea_le {f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N)}
    (hf : ContMDiff (𝓡 2) J 1 f) (hn : ¬f.Nullhomotopic) :
    g.leastSphereArea ≤ (sphereRoundMetric (n := 2)).parametricArea g f := by
  rw [g.leastSphereArea_def]
  let p : {f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N) //
      ContMDiff (𝓡 2) J 1 f ∧ ¬f.Nullhomotopic} := ⟨f, hf, hn⟩
  exact iInf_le _ p

/-- A number bounds the least sphere area below exactly when it bounds every admissible area. -/
theorem le_leastSphereArea_iff {a : ℝ≥0∞} :
    a ≤ g.leastSphereArea ↔
      ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N),
        ContMDiff (𝓡 2) J 1 f → ¬f.Nullhomotopic →
          a ≤ (sphereRoundMetric (n := 2)).parametricArea g f := by
  rw [g.leastSphereArea_def, le_iInf_iff]
  exact ⟨fun h f hf hn ↦ h ⟨f, hf, hn⟩, fun h f ↦ h f.val f.prop.1 f.prop.2⟩

/-- A strict upper bound on the least sphere area admits a competitor below that bound. -/
theorem leastSphereArea_lt_iff {a : ℝ≥0∞} :
    g.leastSphereArea < a ↔
      ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N),
        ContMDiff (𝓡 2) J 1 f ∧ ¬f.Nullhomotopic ∧
          (sphereRoundMetric (n := 2)).parametricArea g f < a := by
  rw [g.leastSphereArea_def, iInf_lt_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.val, f.prop.1, f.prop.2, hf⟩,
    fun ⟨f, hf, hn, harea⟩ ↦ ⟨⟨f, hf, hn⟩, harea⟩⟩

/-- In the presence of an admissible sphere, the least sphere area is finite. -/
theorem leastSphereArea_lt_top {f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, N)}
    (hf : ContMDiff (𝓡 2) J 1 f) (hn : ¬f.Nullhomotopic) : g.leastSphereArea < ⊤ :=
  (g.leastSphereArea_le hf hn).trans_lt ((sphereRoundMetric (n := 2)).parametricArea_lt_top g f hf)

end Bundle.ContMDiffRiemannianMetric
