/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Basic
public import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.Analysis.Convex.StdSimplex.EuclideanLipschitz

/-!
# Lipschitz simplices in full simplex coordinates

The model simplex in oriented Euclidean coordinates differs from the barycentric simplex by
insertion of one affine coordinate. Reading a native Lipschitz simplex in those coordinates
preserves Lipschitz regularity, for any pseudo-emetric target.
-/

public section

noncomputable section

open CategoryTheory Convexity WithLp
open scoped ENNReal NNReal Simplicial

namespace TauCeti.TopCat

variable {M : Type*} [PseudoEMetricSpace M] {n : ℕ}

/-- Read a native simplex on the full coordinate simplex. -/
def simplexOnFull (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) : C(fullSimplex n, M) :=
  ((TopCat.of M).toSSetObjEquiv (.op ⦋n⦌) σ.val).comp
    ⟨fullSimplexEquivStdSimplex n, (fullSimplexEquivStdSimplex n).continuous⟩

/-- The value of a native simplex in full simplex coordinates is its value at the associated
barycentric point. -/
theorem simplexOnFull_apply
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (t : fullSimplex n) :
    simplexOnFull σ t =
      (TopCat.of M).toSSetObjEquiv (.op ⦋n⦌) σ.val (fullSimplexEquivStdSimplex n t) := by
  unfold simplexOnFull
  rfl

private theorem exists_lipschitzWith_coordinateWeights (p : ℕ) :
    ∃ K, LipschitzWith K (fun t : EuclideanSpace ℝ (Fin p) ↦
      toLp 2 (Fin.cases (motive := fun _ : Fin (p + 1) ↦ ℝ) (1 - ∑ i, t i) (fun i ↦ t i))) := by
  let l : EuclideanSpace ℝ (Fin p) →L[ℝ] (Fin (p + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cases (motive := fun _ : Fin (p + 1) ↦ _)
      (-∑ i, EuclideanSpace.proj i) (fun i ↦ EuclideanSpace.proj i))
  let L :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (p + 1) ↦ ℝ)).symm.toContinuousLinearMap ∘L l
  refine ⟨‖L‖₊, ?_⟩
  have heq (t : EuclideanSpace ℝ (Fin p)) :
      toLp 2 (Fin.cases (motive := fun _ : Fin (p + 1) ↦ ℝ) (1 - ∑ i, t i) (fun i ↦ t i)) =
        EuclideanSpace.single 0 1 + L t := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [L, l, EuclideanSpace.single, sub_eq_add_neg]
    · simp [L, l, EuclideanSpace.single]
  simp_rw [heq]
  simpa only [zero_add] using (LipschitzWith.const (EuclideanSpace.single 0 1)).add L.lipschitzWith

/-- Every native Lipschitz simplex is Lipschitz on the full coordinate simplex. -/
theorem exists_lipschitzWith_simplexOnFull
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    ∃ K, LipschitzWith K (simplexOnFull σ) := by
  obtain ⟨K, hK⟩ := TauCeti.Convexity.StdSimplex.lipschitzWeights_iff.1
    ((mem_lipschitzSingularSubcomplex_iff M _).1 σ.property)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coordinateWeights n
  have hweights (t : fullSimplex n) :
      toLp 2 (⇑(fullSimplexEquivStdSimplex n t).weights) =
        toLp 2 (Fin.cases (motive := fun _ : Fin (n + 1) ↦ ℝ)
          (1 - ∑ i, t.val i) (fun i ↦ t.val i)) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.cases_zero] using fullSimplexEquivStdSimplex_weights_zero t
    · simpa only [Fin.cases_succ] using fullSimplexEquivStdSimplex_weights_succ t j
  refine ⟨K * L, fun x y ↦ ?_⟩
  have h := edist_le_mul_of_lipschitzWithWeights hK
    (fullSimplexEquivStdSimplex n x) (fullSimplexEquivStdSimplex n y)
  rw [hweights, hweights] at h
  rw [simplexOnFull_apply, simplexOnFull_apply, ENNReal.coe_mul, mul_assoc]
  exact h.trans (mul_le_mul' le_rfl (hL x.val y.val))

end TauCeti.TopCat
