/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale

/-!
# The extended Schatten gauge at `p = 2`

The extended Schatten gauge `TauCeti.schattenGauge 2` is the Hilbert–Schmidt gauge
(`TauCeti.schattenGauge_two`), by `TauCeti.OperatorIdealFamily.schatten_two`. Its real value is
the Hilbert–Schmidt norm (`TauCeti.toReal_schattenGauge_two`).

Consequently the squared norm of an operator of the Schatten class `S₂(E, F)` is the sum of the
squared norms of its columns in any Hilbert basis of `E`
(`TauCeti.SchattenClass.hasSum_sq_norm_apply`). The norm of `S₂(E, F)` therefore satisfies the
parallelogram identity, recorded as an instance of Mathlib's `InnerProductSpaceable`: the class is
an inner product space in its own norm.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The Hilbert–Schmidt endpoint of the extended scale.** The extended Schatten gauge at
`p = 2` is the Hilbert–Schmidt gauge. -/
theorem schattenGauge_two (X : E →L[𝕜] F) :
    schattenGauge 2 X = (OperatorIdealFamily.hilbertSchmidt 𝕜).gauge X := by
  -- `schattenGauge 2` unfolds to `schatten 𝕜 (2 : ℝ≥0∞).toReal h`, where the proof `h` of
  -- `1 ≤ (2 : ℝ≥0∞).toReal` depends on the exponent, so `ENNReal.toReal_ofNat` cannot rewrite
  -- the exponent in place. Generalise the exponent with its proof and substitute `r = 2`.
  have key : ∀ (r : ℝ) (hr : 1 ≤ r), r = 2 →
      (OperatorIdealFamily.schatten 𝕜 r hr).gauge X =
        (OperatorIdealFamily.hilbertSchmidt 𝕜).gauge X := by
    rintro r hr rfl
    rw [OperatorIdealFamily.schatten_two]
  rw [schattenGauge_of_ne_top 2 ENNReal.ofNat_ne_top]
  exact key _ _ (ENNReal.toReal_ofNat 2)

/-- The real value of the extended Schatten gauge at `p = 2` is the Hilbert–Schmidt norm. -/
theorem toReal_schattenGauge_two (X : E →L[𝕜] F) :
    (schattenGauge 2 X).toReal = X.hilbertSchmidtNorm := by
  rw [schattenGauge_two, OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

namespace SchattenClass

/-- The squared norm of an operator of the Schatten class `S₂(E, F)` is the sum of the squared
norms `‖A bᵢ‖²` of its columns in any Hilbert basis `b` of the source. -/
theorem hasSum_sq_norm_apply {ι : Type*} (A : SchattenClass 𝕜 2 E F) (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i ↦ ‖A.toContinuousLinearMap (b i)‖ ^ 2) (‖A‖ ^ 2) := by
  have hA := A.gauge_lt_top
  rw [schattenOperatorGauge_apply, schattenGauge_two,
    OperatorIdealFamily.gauge_hilbertSchmidt _ b,
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hA
  rw [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply, toReal_schattenGauge_two]
  exact A.toContinuousLinearMap.hasSum_sq_norm_apply b hA.ne

/-- The norm of the Schatten class `S₂(E, F)` satisfies the parallelogram identity, since its
square is the sum of the squared norms of the columns. -/
instance : InnerProductSpaceable (SchattenClass 𝕜 2 E F) where
  parallelogram_identity A B := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    simp only [← sq]
    refine (((A + B).hasSum_sq_norm_apply b).add ((A - B).hasSum_sq_norm_apply b)).unique ?_
    convert ((A.hasSum_sq_norm_apply b).add (B.hasSum_sq_norm_apply b)).mul_left 2 using 2 with i
    simpa [sq] using parallelogram_law_with_norm 𝕜 (A.toContinuousLinearMap (b i))
      (B.toContinuousLinearMap (b i))

end SchattenClass

end TauCeti
