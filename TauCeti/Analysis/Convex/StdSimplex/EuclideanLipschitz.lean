/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Lipschitz bounds in Euclidean barycentric coordinates

A finite standard simplex has Euclidean distances between its weight vectors.
A map of vertex sets induces a Lipschitz map between the simplices, by linear
pushforward of these weight vectors.
-/

public section

open WithLp
open scoped NNReal ENNReal

namespace Convexity.StdSimplex

/-- A map on a finite standard simplex satisfies a Lipschitz bound in Euclidean
barycentric coordinates. -/
@[expose]
def LipschitzWithWeights {ι Y : Type*} [Fintype ι] [PseudoEMetricSpace Y]
    (K : ℝ≥0) (f : StdSimplex ℝ ι → Y) : Prop :=
  ∀ x y, edist (f x) (f y) ≤ K * edist (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights))

/-- A map is Lipschitz for the simplex's Euclidean barycentric coordinates. -/
@[expose]
def LipschitzWeights {ι Y : Type*} [Fintype ι] [PseudoEMetricSpace Y]
    (f : StdSimplex ℝ ι → Y) : Prop :=
  ∃ K, LipschitzWithWeights K f

/-- Relabelling vertices is Lipschitz in Euclidean barycentric coordinates. -/
theorem lipschitzWeights_map {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ) :
    ∃ K : ℝ≥0, ∀ x y : StdSimplex ℝ ι,
      edist (toLp 2 (⇑(x.map f).weights)) (toLp 2 (⇑(y.map f).weights)) ≤
        K * edist (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights)) := by
  let eι := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let eκ := WithLp.linearEquiv 2 ℝ (κ → ℝ)
  let A := eκ.symm.toLinearMap ∘ₗ FunOnFinite.linearMap ℝ ℝ f ∘ₗ eι.toLinearMap
  let L := A.toContinuousLinearMap
  have h (x : StdSimplex ℝ ι) : L (toLp 2 (⇑x.weights)) = toLp 2 (⇑(x.map f).weights) := by
    change toLp 2 (FunOnFinite.linearMap ℝ ℝ f (⇑x.weights)) =
      toLp 2 (⇑(x.map f).weights)
    congr 1
    simp only [StdSimplex.weights_map, FunOnFinite.linearMap, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Finsupp.linearEquivFunOnFinite_symm_coe,
      Finsupp.lmapDomain_apply]
    rfl
  refine ⟨‖L‖₊, fun x y ↦ ?_⟩
  simpa only [h] using
    (L.lipschitzWith (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights)))

/-- Precomposition with a vertex map preserves the Lipschitz condition. -/
theorem LipschitzWeights.comp_map {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [PseudoEMetricSpace Y] {g : StdSimplex ℝ κ → Y} (hg : LipschitzWeights g) (f : ι → κ) :
    LipschitzWeights (fun x : StdSimplex ℝ ι ↦ g (x.map f)) := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨K, hK⟩ := lipschitzWeights_map f
  refine ⟨C * K, fun x y ↦ (hC _ _).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hK x y

end Convexity.StdSimplex
