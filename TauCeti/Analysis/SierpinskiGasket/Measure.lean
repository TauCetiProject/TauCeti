/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.SierpinskiGasket.CellSeparation
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.WordMass

/-!
# The self-similar measure of the Sierpiński gasket

Let `K` be an attractor of the Sierpiński system and `μ` a self-similar probability measure on
the plane with positive weights `p`, that is `μ = ∑ᵢ pᵢ (Fᵢ)_* μ`. For the weights `1/3` this is
the measure `μ` of Kigami's analysis on the gasket, whose Laplacian divides by the integrals
`∫ ψ dμ` of the piecewise harmonic tent functions; these are computed from the cell masses and the
splitting of integrals proved here.

The coding map of the gasket is not injective, since a junction point has two addresses, so the
first-level cells are not disjoint and the general results for disjoint images do not apply.
Instead, no point lies in all three first-level cells
(`exists_notMem_cellMap_image_convexHull`), which forces `μ` to give every point mass zero
(`nullSingletonClass_of_isSelfSimilarMeasure`). Two cells of the same level meet in at most one
point, so they overlap in a null set, and every cell `F_w(K)` has mass exactly the product of
the weights of the letters of `w` (`measure_wordMap_image`). For the weights `1/3` a cell of
level `m` has mass `3^(-m)` (`measure_wordMap_image_eq_inv_three_pow`), and integrals against
`μ` split over the cells of level `m` (`integral_eq_inv_three_pow_smul_sum`), in particular over
the three cells of level `1` (`integral_eq_inv_three_smul_sum_cellMap`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Lemma 1.13 and Example 8.2.
* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  §4.4.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {p : Fin 3 → ℝ≥0∞} {μ : Measure Plane}

/-- Two different cells of the same level of an attractor overlap in a null set of a measure
that gives every point mass zero. -/
theorem aedisjoint_wordMap_image [NullSingletonClass μ] (hK : sierpinskiIFS.IsAttractor K)
    {v w : List (Fin 3)} (hlen : v.length = w.length) (hne : v ≠ w) :
    AEDisjoint μ (sierpinskiIFS.wordMap v '' K) (sierpinskiIFS.wordMap w '' K) :=
  ((subsingleton_inter_wordMap_image_convexHull hlen hne).anti
    (inter_subset_inter (image_mono (subset_convexHull_of_isAttractor hK))
      (image_mono (subset_convexHull_of_isAttractor hK)))).measure_zero μ

variable [IsProbabilityMeasure μ]

/-- A self-similar probability measure of the Sierpiński system with positive weights gives
every point mass zero. -/
theorem nullSingletonClass_of_isSelfSimilarMeasure (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure p μ) (hp : ∀ i, 0 < p i) : NullSingletonClass μ :=
  hK.nullSingletonClass hμ hp (fun i ↦ by simpa using (cellMap_injective i).injOn) fun x ↦
    (exists_notMem_cellMap_image_convexHull x).imp fun _ hi hx ↦
      hi (image_mono (subset_convexHull_of_isAttractor hK) (by simpa using hx))

/-- **Mass of a cell.** For a self-similar probability measure of the Sierpiński system with
positive weights `p`, the cell `F_w(K)` has mass `p (w 0) * ⋯ * p (w (m - 1))`, although
neighbouring cells share a junction point (Kigami, Lemma 1.13). -/
theorem measure_wordMap_image (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure p μ) (hp : ∀ i, 0 < p i) (w : List (Fin 3)) :
    μ (sierpinskiIFS.wordMap w '' K) = (w.map p).prod :=
  have := nullSingletonClass_of_isSelfSimilarMeasure hK hμ hp
  hK.measure_wordMap_image_of_aedisjoint hμ fun _ ↦ aedisjoint_wordMap_image hK

/-- For the self-similar measure with weights `1/3`, each cell of level `m` has mass `3^(-m)`. -/
theorem measure_wordMap_image_eq_inv_three_pow (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (w : List (Fin 3)) :
    μ (sierpinskiIFS.wordMap w '' K) = 3⁻¹ ^ w.length := by
  rw [measure_wordMap_image hK hμ (fun _ ↦ by simp), List.map_const', List.prod_replicate]

omit [IsProbabilityMeasure μ] in
/-- For the self-similar measure with weights `1/3`, the integral of an integrable function is
`3^(-m)` times the sum of the integrals of its compositions with the maps `F_w` of the words of
length `m`. -/
theorem integral_eq_inv_three_pow_smul_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (m : ℕ) {g : Plane → E}
    (hg : Integrable g μ) :
    ∫ x, g x ∂μ = (3 ^ m : ℝ)⁻¹ •
      ∑ w : Fin m → Fin 3, ∫ x, g (sierpinskiIFS.wordMap (List.ofFn w) x) ∂μ := by
  rw [hμ.integral_eq_sum m hg, Finset.smul_sum]
  simp [ENNReal.toReal_inv]

omit [IsProbabilityMeasure μ] in
/-- For the self-similar measure with weights `1/3`, the integral of an integrable function is the
average of the integrals of its compositions with the three cell maps. -/
theorem integral_eq_inv_three_smul_sum_cellMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) {g : Plane → E}
    (hg : Integrable g μ) :
    ∫ x, g x ∂μ = (3 : ℝ)⁻¹ • ∑ i, ∫ x, g (cellMap i x) ∂μ := by
  rw [hμ.integral_eq hg, Finset.smul_sum]
  simp [ENNReal.toReal_inv]

end TauCeti.SierpinskiGasket
