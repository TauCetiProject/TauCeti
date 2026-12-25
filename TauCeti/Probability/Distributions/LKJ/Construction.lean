/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.LKJ.Cholesky.Basic
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.HasLaw

/-!
# Constructing LKJ matrices from independent Beta variables

For each strictly lower index in zero-based column `j`, take an independent symmetric Beta
variable of shape `η + (p - j - 2) / 2`. Centering these variables by `y ↦ -1 + 2 * y` gives the
inputs of `TauCeti.partialCorrelationCholesky`. The resulting triangular matrix has the law of
the Cholesky factor of an LKJ matrix, and its Gram matrix has law `TauCeti.Probability.lkjMeasure`.

Conversely, `TauCeti.Probability.hasLaw_lkjMeasure_iff_exists_iIndepFun` realizes this construction
on the original sample space of any LKJ matrix. The inputs are recovered by rescaling its partial
correlations, and the Gram matrix agrees almost surely with the original matrix. The empty input
family covers dimensions zero and one.

## References

* D. Lewandowski, D. Kurowicka and H. Joe, *Generating random correlation matrices based on
  vines and extended onion method*, J. Multivariate Anal. 100 (2009), 1989–2001.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} {η : ℝ}
  {Y : strictLowerTriangle p → Ω → ℝ}
  {R : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}

namespace ProbabilityTheory

private theorem iIndepFun.hasLaw_centered_lkjPartialCorrelation
    (h : iIndepFun Y P)
    (hY : ∀ ij, HasLaw (Y ij) (betaMeasure (lkjPartialCorrelationShape p η ij)
      (lkjPartialCorrelationShape p η ij)) P) :
    HasLaw (fun ω ij ↦ -1 + 2 * Y ij ω)
      (Measure.pi fun ij ↦ (betaMeasure (lkjPartialCorrelationShape p η ij)
        (lkjPartialCorrelationShape p η ij)).map (fun y ↦ -1 + 2 * y)) P := by
  have hind := h.comp (fun _ y ↦ -1 + 2 * y) (by fun_prop)
  exact hind.hasLaw_pi fun ij ↦
    (hasLaw_map (X := fun y : ℝ ↦ -1 + 2 * y) (by fun_prop)).comp (hY ij)

/-- The factor built from independent symmetric Beta variables has the Cholesky-factor
law of the LKJ distribution lifted to the positive-definite cone. -/
theorem iIndepFun.hasLaw_partialCorrelationCholesky (h : iIndepFun Y P) (hη : 0 < η)
    (hY : ∀ ij, HasLaw (Y ij) (betaMeasure (lkjPartialCorrelationShape p η ij)
      (lkjPartialCorrelationShape p η ij)) P) :
    HasLaw (fun ω ↦ partialCorrelationCholesky (fun ij ↦ -1 + 2 * Y ij ω))
      (((lkjMeasure p η).comap
        (Subtype.val : PosDefMatrix p → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))).map
          (fun A ↦ (cholesky A).val)) P := by
  rw [map_cholesky_comap_lkjMeasure hη]
  exact (hasLaw_map continuous_partialCorrelationCholesky.measurable.aemeasurable).fun_comp
    (h.hasLaw_centered_lkjPartialCorrelation hY)

/-- **Independent Beta construction of the LKJ law.** Center each Beta input to obtain a
partial correlation. The Gram matrix of the resulting triangular factor has the LKJ law
on symmetric matrices. -/
theorem iIndepFun.hasLaw_lkjMeasure (h : iIndepFun Y P) (hη : 0 < η)
    (hY : ∀ ij, HasLaw (Y ij) (betaMeasure (lkjPartialCorrelationShape p η ij)
      (lkjPartialCorrelationShape p η ij)) P) :
    HasLaw (fun ω ↦
      ⟨partialCorrelationGram (fun ij ↦ -1 + 2 * Y ij ω),
        Matrix.isHermitian_iff_isSelfAdjoint.mp (posSemidef_partialCorrelationGram _).isHermitian⟩)
      (lkjMeasure p η) P := by
  have hz := h.hasLaw_centered_lkjPartialCorrelation hY
  have hc := (hasLaw_map
    continuous_correlationCoordinatesOfPartialCorrelation.measurable.aemeasurable).fun_comp hz
  have hR := (hasLaw_map (measurableEmbedding_correlationMatrix p).measurable.aemeasurable).fun_comp
    hc
  rw [map_correlationMatrix_map_correlationCoordinatesOfPartialCorrelation_pi_betaMeasure hη] at hR
  apply hR.congr
  filter_upwards [hz.ae (ae_abs_lt_one_pi_centered_betaMeasure
    (lkjPartialCorrelationShape_pos hη))] with ω hω
  exact Subtype.ext (coe_correlationMatrix_correlationCoordinatesOfPartialCorrelation
    (fun ij ↦ (hω ij).le)).symm

/-- Rescaling a partial correlation of an LKJ matrix from `(-1,1)` to `(0,1)` gives a
symmetric Beta variable with the shape determined by its column. -/
theorem HasLaw.add_one_div_two_eval_partialCorrelation_lkjMeasure
    (hR : HasLaw R (lkjMeasure p η) P) (hη : 0 < η) (ij : strictLowerTriangle p) :
    HasLaw (fun ω ↦
      (partialCorrelationOfCorrelationCoordinates (correlationCoordinates p (R ω)) ij + 1) / 2)
      (betaMeasure (lkjPartialCorrelationShape p η ij) (lkjPartialCorrelationShape p η ij)) P := by
  have h := (hasLaw_map (X := fun z : ℝ ↦ (z + 1) / 2) (by fun_prop)).fun_comp
    (hR.eval_partialCorrelation_lkjMeasure hη ij)
  have hinv : (fun z : ℝ ↦ (z + 1) / 2) ∘ (fun y ↦ -1 + 2 * y) = id := by
    funext y
    simp only [Function.comp_apply, id_eq]
    ring
  rwa [Measure.map_map (by fun_prop) (by fun_prop), hinv, Measure.map_id] at h

end ProbabilityTheory

namespace TauCeti.Probability

/-- Almost surely, an LKJ matrix is the Gram matrix of the triangular factor built from
its own partial correlations. This reconstruction holds jointly for all entries. -/
theorem ae_eq_partialCorrelationGram_lkjMeasure (p : ℕ) (η : ℝ) :
    ∀ᵐ R : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ∂lkjMeasure p η,
      (R : Matrix (Fin p) (Fin p) ℝ) =
        partialCorrelationGram (partialCorrelationOfCorrelationCoordinates
          (correlationCoordinates p R)) := by
  filter_upwards [ae_posDef_lkjMeasure p η, ae_diag_eq_one_lkjMeasure p η] with R hpos hdiag
  have hx : correlationCoordinates p R ∈ posDefCorrelationRegion p := by
    rw [mem_posDefCorrelationRegion, correlationMatrix_correlationCoordinates hdiag]
    exact hpos
  rw [← coe_correlationMatrix_correlationCoordinatesOfPartialCorrelation
    (fun ij ↦ (mapsTo_partialCorrelationOfCorrelationCoordinates hx ij).le),
    correlationCoordinatesOfPartialCorrelation_partialCorrelationOfCorrelationCoordinates hx,
    correlationMatrix_correlationCoordinates hdiag]

/-- A random symmetric matrix has the LKJ law exactly when it is almost surely the Gram
matrix constructed from independent symmetric Beta variables on the same space. -/
theorem hasLaw_lkjMeasure_iff_exists_iIndepFun (hη : 0 < η) :
    HasLaw R (lkjMeasure p η) P ↔
      ∃ Y : strictLowerTriangle p → Ω → ℝ, iIndepFun Y P ∧
        (∀ ij, HasLaw (Y ij) (betaMeasure (lkjPartialCorrelationShape p η ij)
          (lkjPartialCorrelationShape p η ij)) P) ∧
        ∀ᵐ ω ∂P, (R ω : Matrix (Fin p) (Fin p) ℝ) =
          partialCorrelationGram (fun ij ↦ -1 + 2 * Y ij ω) := by
  constructor
  · intro hR
    let z := fun ω ↦ partialCorrelationOfCorrelationCoordinates (correlationCoordinates p (R ω))
    refine ⟨fun ij ω ↦ (z ω ij + 1) / 2,
      (hR.iIndepFun_partialCorrelation_lkjMeasure hη).comp (fun _ x ↦ (x + 1) / 2) (by fun_prop),
      hR.add_one_div_two_eval_partialCorrelation_lkjMeasure hη, ?_⟩
    filter_upwards [hR.ae (ae_eq_partialCorrelationGram_lkjMeasure p η)] with ω hω
    have hz : (fun ij ↦ -1 + 2 * ((z ω ij + 1) / 2)) = z ω := by
      funext ij
      ring
    rw [hz]
    exact hω
  · rintro ⟨Y, hind, hY, heq⟩
    exact (hind.hasLaw_lkjMeasure hη hY).congr (heq.mono fun _ hω ↦ Subtype.ext hω)

end TauCeti.Probability
