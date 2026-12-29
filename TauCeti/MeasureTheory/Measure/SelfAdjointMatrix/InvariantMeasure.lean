/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Inversion
import TauCeti.Analysis.Matrix.PosDef.Measurable

/-!
# Invariance of the cone measure under inversion

On the positive definite cone, the inversion Jacobian cancels the change in the density of
`invMeasure`. Together with `map_selfAdjointConjugate_invMeasure` from the coordinate volume
module, this gives invariance under both inversion and invertible congruences.

## References

* J. Faraut, A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994.
* C. S. Herz, *Bessel functions of matrix argument*, Annals of Mathematics 61 (1955), §1, p. 478.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Section 2.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- **Invariance under inversion**: `d_*X` is invariant under `X ↦ X⁻¹`. -/
theorem measurePreserving_hermInv_invMeasure :
    MeasurePreserving hermInv (invMeasure 𝕜 m) (invMeasure 𝕜 m) := by
  refine ⟨measurable_hermInv, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf measurable_hermInv, lintegral_invMeasure, lintegral_invMeasure]
  have key := lintegral_posCone_comp_hermInv (coordVolume 𝕜 m)
    fun X ↦ ENNReal.ofReal (hdet X ^ dimDivRank 𝕜 m) * f X
  refine (setLIntegral_congr_fun Matrix.measurableSet_setOf_posDef_selfAdjoint
    fun X hX ↦ ?_).trans
    (key.trans (setLIntegral_congr_fun Matrix.measurableSet_setOf_posDef_selfAdjoint
      fun X hX ↦ ?_))
  · simp only [hdet_hermInv, Real.inv_rpow (hdet_pos hX).le, Real.rpow_neg (hdet_pos hX).le]
  · have h := hdet_pos hX
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h,
      show -(2 * dimDivRank 𝕜 m) + dimDivRank 𝕜 m = -dimDivRank 𝕜 m by ring]

end TauCeti.SelfAdjointMatrix
