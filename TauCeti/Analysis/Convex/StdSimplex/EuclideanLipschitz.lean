/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Finsupp.Pi
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# Lipschitz bounds in Euclidean barycentric coordinates

A finite standard simplex has Euclidean distances between its weight vectors.
A map of vertex sets induces a Lipschitz map between the simplices, by linear
pushforward of these weight vectors.
-/

public section

open WithLp
open scoped NNReal ENNReal

namespace TauCeti.Convexity.StdSimplex

open _root_.Convexity
open _root_.Convexity.StdSimplex (affineMapMk weights_affineMapMk_apply)

/-- A map on a finite standard simplex satisfies a Lipschitz bound in Euclidean
barycentric coordinates. -/
def LipschitzWithWeights {ι Y : Type*} [Fintype ι] [PseudoEMetricSpace Y]
    (K : ℝ≥0) (f : StdSimplex ℝ ι → Y) : Prop :=
  ∀ x y, edist (f x) (f y) ≤ K * edist (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights))

/-- A map is Lipschitz for the simplex's Euclidean barycentric coordinates. -/
def LipschitzWeights {ι Y : Type*} [Fintype ι] [PseudoEMetricSpace Y]
    (f : StdSimplex ℝ ι → Y) : Prop :=
  ∃ K, LipschitzWithWeights K f

/-- The coordinate Lipschitz condition is equivalent to the pointwise distance bound. -/
theorem lipschitzWithWeights_iff {ι Y : Type*} [Fintype ι] [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : StdSimplex ℝ ι → Y} :
    LipschitzWithWeights K f ↔
      ∀ x y, edist (f x) (f y) ≤ K * edist (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights)) := by
  rw [LipschitzWithWeights]

/-- Evaluate the Lipschitz bound at two simplex points. -/
theorem _root_.TauCeti.edist_le_mul_of_lipschitzWithWeights {ι Y : Type*}
    [Fintype ι] [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : StdSimplex ℝ ι → Y} (hf : LipschitzWithWeights K f)
    (x y : StdSimplex ℝ ι) :
    edist (f x) (f y) ≤ K * edist (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights)) :=
  lipschitzWithWeights_iff.1 hf x y

/-- A simplex is Lipschitz exactly when it has a coordinate Lipschitz constant. -/
theorem lipschitzWeights_iff {ι Y : Type*} [Fintype ι] [PseudoEMetricSpace Y]
    {f : StdSimplex ℝ ι → Y} : LipschitzWeights f ↔ ∃ K, LipschitzWithWeights K f := by
  rw [LipschitzWeights]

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
    -- The Euclidean linear equivalences cancel the weight-coordinate tags when the
    -- continuous linear extension is applied to a weight vector.
    change toLp 2 (FunOnFinite.linearMap ℝ ℝ f (⇑x.weights)) =
      toLp 2 (⇑(x.map f).weights)
    congr 1
    simp only [StdSimplex.weights_map, FunOnFinite.linearMap, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Finsupp.linearEquivFunOnFinite_symm_coe,
      Finsupp.lmapDomain_apply]
    rfl
  refine ⟨‖L‖₊, fun x y ↦ ?_⟩
  simpa only [h] using
    (L.lipschitzWith (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights)))

/-- Precomposition with a vertex map preserves the Lipschitz condition. -/
theorem LipschitzWeights.comp_map {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [PseudoEMetricSpace Y] {g : StdSimplex ℝ κ → Y} (hg : LipschitzWeights g) (f : ι → κ) :
    LipschitzWeights (fun x : StdSimplex ℝ ι ↦ g (x.map f)) := by
  obtain ⟨C, hC⟩ := lipschitzWeights_iff.1 hg
  obtain ⟨K, hK⟩ := lipschitzWeights_map f
  refine lipschitzWeights_iff.2 ⟨C * K, lipschitzWithWeights_iff.2 fun x y ↦
    (TauCeti.edist_le_mul_of_lipschitzWithWeights hC _ _).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hK x y

/-- An affine map between finite standard simplices is Lipschitz in barycentric coordinates. -/
theorem lipschitzWeights_affineMapMk {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → StdSimplex ℝ κ) : ∃ K : ℝ≥0, ∀ x y : StdSimplex ℝ ι,
      edist (toLp 2 (⇑(affineMapMk v x).weights)) (toLp 2 (⇑(affineMapMk v y).weights)) ≤
        K * edist (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights)) := by
  let A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ∑ i, (v i).weights j • EuclideanSpace.proj i
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.toContinuousLinearMap ∘L A
  have h (x : StdSimplex ℝ ι) : L (toLp 2 (⇑x.weights)) =
      toLp 2 (⇑(affineMapMk v x).weights) := by
    ext j
    simp [L, A, weights_affineMapMk_apply, EuclideanSpace.proj, mul_comm]
  refine ⟨‖L‖₊, fun x y ↦ ?_⟩
  simpa only [h] using (L.lipschitzWith (toLp 2 (⇑x.weights)) (toLp 2 (⇑y.weights)))

/-- Precomposition with the affine map determined by simplex points preserves Lipschitz
regularity in barycentric coordinates. -/
theorem LipschitzWeights.comp_affineMapMk {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [PseudoEMetricSpace Y] {g : StdSimplex ℝ κ → Y} (hg : LipschitzWeights g)
    (v : ι → StdSimplex ℝ κ) : LipschitzWeights (fun x ↦ g (affineMapMk v x)) := by
  obtain ⟨C, hC⟩ := lipschitzWeights_iff.1 hg
  obtain ⟨K, hK⟩ := lipschitzWeights_affineMapMk v
  refine lipschitzWeights_iff.2 ⟨C * K, lipschitzWithWeights_iff.2 fun x y ↦
    (TauCeti.edist_le_mul_of_lipschitzWithWeights hC _ _).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hK x y

end TauCeti.Convexity.StdSimplex
