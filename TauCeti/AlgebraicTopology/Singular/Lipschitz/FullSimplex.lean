/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Basic
public import TauCeti.Geometry.Convex.FullSimplex

/-!
# Lipschitz simplices in full simplex coordinates

The model simplex in oriented Euclidean coordinates differs from the barycentric simplex by
insertion of one affine coordinate. Reading a native Lipschitz simplex in those coordinates
preserves Lipschitz regularity, for any pseudo-emetric target, and its faces are read on the face
inclusions `TauCeti.Convexity.simplexFace` of the coordinate simplex.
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
@[simp]
theorem simplexOnFull_apply
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (t : fullSimplex n) :
    simplexOnFull σ t =
      (TopCat.of M).toSSetObjEquiv (.op ⦋n⦌) σ.val (fullSimplexEquivStdSimplex n t) := by
  unfold simplexOnFull
  rfl

/-- The image of a native simplex is compact. -/
theorem isCompact_range_simplexOnFull (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    IsCompact (Set.range (simplexOnFull σ)) := by
  have : CompactSpace (fullSimplex n) := isCompact_iff_compactSpace.1 (isCompact_fullSimplex n)
  exact isCompact_range (simplexOnFull σ).continuous

/-- The image of a native simplex is preconnected. -/
theorem isPreconnected_range_simplexOnFull (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) :
    IsPreconnected (Set.range (simplexOnFull σ)) := by
  have : PreconnectedSpace (fullSimplex n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_fullSimplex n).isPreconnected
  exact isPreconnected_range (simplexOnFull σ).continuous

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

/-- The `i`-th face of a native simplex, read in full simplex coordinates, is the simplex read on
the `i`-th face inclusion. -/
theorem simplexOnFull_δ (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)) (i : Fin (n + 2))
    (t : fullSimplex n) :
    simplexOnFull ((lipschitzSingularSubcomplex M).toSSet.δ i σ) t =
      simplexOnFull σ (simplexFace n i t) := by
  rw [simplexOnFull_apply, simplexOnFull_apply, fullSimplexEquivStdSimplex_simplexFace]
  exact _root_.TopCat.toSSetObjEquiv_δ_apply σ.val i _

/-- A face of a native simplex has image contained in the image of the simplex. -/
theorem range_simplexOnFull_δ_subset (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌))
    (i : Fin (n + 2)) :
    Set.range (simplexOnFull ((lipschitzSingularSubcomplex M).toSSet.δ i σ)) ⊆
      Set.range (simplexOnFull σ) :=
  Set.range_subset_range_iff_exists_comp.2 ⟨simplexFace n i, funext (simplexOnFull_δ σ i)⟩

end TauCeti.TopCat
