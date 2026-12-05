/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale

/-!
# The extended Schatten gauge at `p = 2`

The extended Schatten gauge `TauCeti.schattenGauge 2` is the Hilbert–Schmidt gauge
(`TauCeti.schattenGauge_two`), by `TauCeti.OperatorIdealFamily.schatten_two`. Its real value is
the Hilbert–Schmidt norm (`TauCeti.toReal_schattenGauge_two`).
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

end TauCeti
