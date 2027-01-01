/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Matrix
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.TracePairing
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Holder

/-!
# Hölder's inequality and trace duality for matrices with the Schatten norms

For the `n × n` matrices over `𝕜 = ℝ` or `ℂ` with the Schatten `p`-norm
(`TauCeti.SchattenMatrix`), this file states the inequalities for products and traces of matrices.
They are the corresponding results for operators on `EuclideanSpace 𝕜 n`, read on matrices.

## Main results

* `TauCeti.SchattenMatrix.norm_ofMatrix_mul_le`: Hölder's inequality `‖x y‖_r ≤ ‖x‖_p ‖y‖_q` for
  `1 / r = 1 / p + 1 / q`.
* `TauCeti.SchattenMatrix.sq_norm_ofMatrix_le_norm_ofMatrix_mul_conjTranspose`:
  `‖x‖_q² ≤ ‖x xᴴ‖_p` for `q ≥ 2 p`.
* `TauCeti.SchattenMatrix.norm_trace_mul_le`,
  `TauCeti.SchattenMatrix.norm_ofMatrix_le_of_forall_norm_trace_mul_le`: for conjugate exponents,
  `‖x‖_p` is the smallest `C ≥ 0` with `|tr (x y)| ≤ C ‖y‖_q` for all `y`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
-/

public section

open Matrix
open scoped ENNReal

namespace TauCeti.SchattenMatrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]

/-- The composition of the operators of two matrices is the operator of the product matrix. -/
private theorem toEuclideanCLM_comp_toEuclideanCLM (x y : Matrix n n 𝕜) :
    toEuclideanCLM (𝕜 := 𝕜) x ∘L toEuclideanCLM (𝕜 := 𝕜) y = toEuclideanCLM (𝕜 := 𝕜) (x * y) := by
  rw [map_mul, ContinuousLinearMap.mul_def]

/-- **Hölder's inequality for the Schatten norms of matrices**: `‖x y‖_r ≤ ‖x‖_p ‖y‖_q` for
`1 / r = 1 / p + 1 / q`. -/
theorem norm_ofMatrix_mul_le (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [p.HolderTriple q r] (x y : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n r (x * y)‖ ≤ ‖ofMatrix 𝕜 n p x‖ * ‖ofMatrix 𝕜 n q y‖ := by
  have h := schattenGauge_comp_le_schattenGauge_mul_schattenGauge p q r
    (toEuclideanCLM (𝕜 := 𝕜) x) (toEuclideanCLM (𝕜 := 𝕜) y)
  simp only [toEuclideanCLM_comp_toEuclideanCLM, schattenGauge_toEuclideanCLM,
    ← ENNReal.ofReal_mul (norm_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The Schatten norms of `x` and of its Gram matrix `x xᴴ`: `‖x‖_q² ≤ ‖x xᴴ‖_p` for `q ≥ 2 p`. -/
theorem sq_norm_ofMatrix_le_norm_ofMatrix_mul_conjTranspose (hpq : 2 * p ≤ q) (x : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n q x‖ ^ 2 ≤ ‖ofMatrix 𝕜 n p (x * xᴴ)‖ := by
  have h := (toEuclideanCLM (𝕜 := 𝕜) xᴴ).sq_schattenGauge_le_schattenGauge_adjoint_comp_self p hpq
  have hadj : ContinuousLinearMap.adjoint (toEuclideanCLM (𝕜 := 𝕜) xᴴ) ∘L
      toEuclideanCLM (𝕜 := 𝕜) xᴴ = toEuclideanCLM (𝕜 := 𝕜) (x * xᴴ) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_conjTranspose, toEuclideanCLM_comp_toEuclideanCLM]
  simp only [hadj, schattenGauge_toEuclideanCLM, norm_schattenMatrixOfMatrix_conjTranspose,
    ← ENNReal.ofReal_pow (norm_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h

/-- The norm of the operator of a matrix in the Schatten class `S_p` is the Schatten norm of the
matrix. -/
theorem _root_.Matrix.norm_toSchattenClass (x : Matrix n n 𝕜) :
    ‖x.toSchattenClass p‖ = ‖ofMatrix 𝕜 n p x‖ := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _), ofReal_norm,
    Matrix.enorm_toSchattenClass, schattenGauge_toEuclideanCLM]

/-- The trace pairing of the operators of two matrices is the trace of the product matrix. -/
theorem _root_.Matrix.tracePairing_toSchattenClass [p.HolderConjugate q] (x y : Matrix n n 𝕜) :
    SchattenClass.tracePairing p q (x.toSchattenClass p) (y.toSchattenClass q) =
      (x * y).trace := by
  simp only [SchattenClass.tracePairing_apply, toContinuousLinearMap_toSchattenClass,
    toEuclideanCLM_comp_toEuclideanCLM, ContinuousLinearMap.trace_eq_linearMap_trace,
    Matrix.trace_toEuclideanCLM]

/-- **Hölder's inequality for the trace**: `|tr (x y)| ≤ ‖x‖_p ‖y‖_q` for conjugate exponents. -/
theorem norm_trace_mul_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (x y : Matrix n n 𝕜) :
    ‖(x * y).trace‖ ≤ ‖ofMatrix 𝕜 n p x‖ * ‖ofMatrix 𝕜 n q y‖ := by
  simp only [← tracePairing_toSchattenClass (p := p) (q := q), ← norm_toSchattenClass,
    ← (SchattenClass.tracePairing p q).norm_map]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **Trace duality for the Schatten norms of matrices.** For conjugate exponents, a bound
`|tr (x y)| ≤ C ‖y‖_q` for all matrices `y` gives `‖x‖_p ≤ C`. -/
theorem norm_ofMatrix_le_of_forall_norm_trace_mul_le [p.HolderConjugate q] {x : Matrix n n 𝕜}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, ‖(x * y).trace‖ ≤ C * ‖ofMatrix 𝕜 n q y‖) :
    ‖ofMatrix 𝕜 n p x‖ ≤ C := by
  rw [← norm_toSchattenClass, ← (SchattenClass.tracePairing p q).norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun Y ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y : Matrix n n 𝕜, y.toSchattenClass q = Y :=
    ⟨(toEuclideanCLM (𝕜 := 𝕜)).symm Y.toContinuousLinearMap,
      OperatorGauge.Carrier.toContinuousLinearMap_injective (by simp)⟩
  rw [tracePairing_toSchattenClass, norm_toSchattenClass]
  exact h y

end TauCeti.SchattenMatrix
