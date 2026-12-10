/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import TauCeti.MeasureTheory.Function.Lp.Operator.Transpose.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

/-!
# Schatten gauges of the transpose

The transpose `Aᵀ = J A† J` of a bounded operator `A : L²(ν) → L²(μ)`
(`ContinuousLinearMap.l2Transpose`) is the adjoint `A†` sandwiched between two copies of the
conjugate-linear isometric involution `J = starₗᵢ`. Conjugate-linear isometric changes of
coordinates preserve approximation numbers
(`ContinuousLinearMap.singularValue_comp_linearIsometryEquiv`), and so does the adjoint, so

`aₙ(Aᵀ) = aₙ(A)` for every `n`

(`ContinuousLinearMap.singularValue_l2Transpose`). Consequently `‖Aᵀ‖_p = ‖A‖_p` for every
extended Schatten gauge, `1 ≤ p ≤ ∞` (`TauCeti.schattenGauge_l2Transpose`), and `Aᵀ` is compact
exactly when `A` is (`ContinuousLinearMap.isCompactOperator_l2Transpose_iff`). The transpose
restricts to a linear isometric equivalence of Schatten classes
`S_p(L²(ν), L²(μ)) ≃ S_p(L²(μ), L²(ν))` (`TauCeti.SchattenClass.l2Transposeₗᵢ`). On the
Hilbert–Schmidt class, for σ-finite `μ` and `ν`, it flips kernels:
`k_{Aᵀ} (y, x) = k_A (x, y)` (`TauCeti.SchattenClass.kernel_l2Transposeₗᵢ`).

The transpose is not a complete isometry: on `2 × 2` matrices it is isometric for the operator
norm, while its second amplification is not.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for the transpose on Schatten
  classes (§1, Remark 1.3).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}

namespace ContinuousLinearMap

/-- The transpose is the adjoint sandwiched between the conjugate-linear isometries
`J = starₗᵢ`. -/
private theorem l2Transpose_eq_comp_starₗᵢ (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose A =
      (starₗᵢ 𝕜 : Lp 𝕜 2 ν ≃ₗᵢ⋆[𝕜] Lp 𝕜 2 ν).toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.adjoint A).comp
          (starₗᵢ 𝕜 : Lp 𝕜 2 μ ≃ₗᵢ⋆[𝕜] Lp 𝕜 2 μ).toLinearIsometry.toContinuousLinearMap) :=
  ContinuousLinearMap.ext fun f ↦ by simp [l2Transpose_apply]

/-- **The transpose preserves approximation numbers**: `aₙ(Aᵀ) = aₙ(A)`. -/
@[simp]
theorem singularValue_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (n : ℕ) :
    (l2Transpose A).singularValue n = A.singularValue n := by
  rw [l2Transpose_eq_comp_starₗᵢ, singularValue_comp_linearIsometryEquiv, singularValue_adjoint]

/-- An operator and its transpose have the same approximation-number sequence. -/
theorem sameSingularValues_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    SameSingularValues (l2Transpose A) A :=
  (sameSingularValues_iff _ _).2 (singularValue_l2Transpose A)

/-- **The transpose of a compact operator is compact**, and conversely. -/
@[simp]
theorem isCompactOperator_l2Transpose_iff {A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} :
    IsCompactOperator (l2Transpose A) ↔ IsCompactOperator A := by
  rw [← TauCeti.schattenGauge_top_lt_top_iff, ← TauCeti.schattenGauge_top_lt_top_iff,
    TauCeti.schattenGauge_eq_of_sameSingularValues ∞ (sameSingularValues_l2Transpose A)]

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

/-- **The transpose preserves Schatten gauges**: `‖Aᵀ‖_p = ‖A‖_p` for `1 ≤ p ≤ ∞`. -/
@[simp]
theorem schattenGauge_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    schattenGauge p (l2Transpose A) = schattenGauge p A :=
  schattenGauge_eq_of_sameSingularValues p (sameSingularValues_l2Transpose A)

/-- The transpose of an operator lies in `S_p` exactly when the operator does. -/
theorem l2Transpose_mem_finiteSubmodule_schattenOperatorGauge_iff
    (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose A ∈ (schattenOperatorGauge p (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)).finiteSubmodule ↔
      A ∈ (schattenOperatorGauge p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)).finiteSubmodule := by
  simp only [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
    schattenGauge_l2Transpose]

namespace SchattenClass

variable {p}

variable (p μ ν) in
/-- **The transpose on a Schatten class**, `A ↦ Aᵀ : S_p(L²(ν), L²(μ)) → S_p(L²(μ), L²(ν))`, as a
linear isometric equivalence. Its inverse is the transpose in the other direction
(`TauCeti.SchattenClass.l2Transposeₗᵢ_symm_apply`). -/
def l2Transposeₗᵢ :
    SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) ≃ₗᵢ[𝕜] SchattenClass 𝕜 p (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) where
  toFun A := ⟨l2Transpose A.toContinuousLinearMap,
    (l2Transpose_mem_finiteSubmodule_schattenOperatorGauge_iff p _).2 A.mem_finiteSubmodule⟩
  invFun B := ⟨l2Transpose B.toContinuousLinearMap,
    (l2Transpose_mem_finiteSubmodule_schattenOperatorGauge_iff p _).2 B.mem_finiteSubmodule⟩
  map_add' A B := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_add]
  map_smul' c A := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_smul]
  left_inv A := OperatorGauge.Carrier.ext <| by simp
  right_inv B := OperatorGauge.Carrier.ext <| by simp
  norm_map' A := by
    simp [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply]

@[simp]
theorem toContinuousLinearMap_l2Transposeₗᵢ (A : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (l2Transposeₗᵢ p μ ν A).toContinuousLinearMap = l2Transpose A.toContinuousLinearMap :=
  (rfl)

/-- The transpose on Schatten classes is an involution: `(Aᵀ)ᵀ = A`. -/
@[simp]
theorem l2Transposeₗᵢ_l2Transposeₗᵢ (A : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    l2Transposeₗᵢ p ν μ (l2Transposeₗᵢ p μ ν A) = A :=
  (l2Transposeₗᵢ p μ ν).symm_apply_apply A

/-- The inverse of the transpose on a Schatten class is the transpose in the other direction. -/
@[simp]
theorem l2Transposeₗᵢ_symm_apply (B : SchattenClass 𝕜 p (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)) :
    (l2Transposeₗᵢ p μ ν).symm B = l2Transposeₗᵢ p ν μ B :=
  (rfl)

/-- **The kernel of the transpose**: `k_{Aᵀ} (y, x) = k_A (x, y)` for a Hilbert–Schmidt
operator `A`. -/
@[simp]
theorem kernel_l2Transposeₗᵢ [SigmaFinite μ] [SigmaFinite ν]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (l2Transposeₗᵢ 2 μ ν A) = swapKernel (kernel A) := by
  rw [kernel_eq_iff, ← l2Transpose_integralOperatorL2, integralOperatorL2_kernel,
    toContinuousLinearMap_l2Transposeₗᵢ]

end SchattenClass

end TauCeti
