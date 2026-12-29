/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import TauCeti.Analysis.Matrix.PosDef.Measurable

/-!
# Matrix Gamma measures on the positive definite cone

This file defines the measures `(det A) ^ a * exp (-θ tr A) d_* A` on the cone of positive definite
matrices over `ℝ` or `ℂ`, where `d_* A` is `TauCeti.SelfAdjointMatrix.invMeasure`, and computes
their density with respect to the coordinate measure. They are not normalized.

## Main definition

* `TauCeti.SelfAdjointMatrix.detExpMeasure`: the measure `(det A) ^ a * exp (-θ tr A) d_* A`. It is
  carried by the positive definite matrices (`TauCeti.SelfAdjointMatrix.ae_posDef_detExpMeasure`).

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 2.1.
-/

public section

noncomputable section

open MeasureTheory Module
open _root_.Matrix (measurableSet_setOf_posDef_selfAdjoint)
open scoped ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m : ℕ}

variable (𝕜 m) in
/-- The measure `(det A) ^ a * exp (-θ tr A) d_* A` on the cone of positive definite matrices, where
`d_* A` is the invariant measure `invMeasure 𝕜 m`. For `θ > 0` and `a` large enough it is an
unnormalized matrix Gamma law. For `θ > 0` and `m ≤ n` the law of the Gram matrix `X * Xᴴ` of a
random `m × n` matrix `X` with density proportional to `exp (-θ tr (X * Xᴴ))` is a multiple of this
measure, with `a = d n / 2` and `d = finrank ℝ 𝕜`. -/
def detExpMeasure (a θ : ℝ) : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  (invMeasure 𝕜 m).withDensity fun A ↦
    ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ a *
      Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)))

/-- The defining formula of `detExpMeasure`. -/
theorem detExpMeasure_def (a θ : ℝ) : detExpMeasure 𝕜 m a θ = (invMeasure 𝕜 m).withDensity fun A ↦
      ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ a *
        Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace))) :=
  (rfl)

/-- The measure `detExpMeasure 𝕜 m a θ` is σ-finite. -/
instance sigmaFinite_detExpMeasure (a θ : ℝ) : SigmaFinite (detExpMeasure 𝕜 m a θ) := by
  rw [detExpMeasure_def]
  infer_instance

/-- The measure `detExpMeasure 𝕜 m a θ` is carried by the cone of positive definite matrices. -/
theorem ae_posDef_detExpMeasure (a θ : ℝ) :
    ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ∂detExpMeasure 𝕜 m a θ,
      (A : Matrix (Fin m) (Fin m) 𝕜).PosDef := by
  rw [detExpMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le ae_posDef_invMeasure

/-- The measure `detExpMeasure 𝕜 m a θ` has the density `(det A) ^ (a - h) * exp (-θ tr A)` with
respect to the coordinate measure on the cone, where `h = dimDivRank 𝕜 m`. -/
theorem detExpMeasure_eq_withDensity_coordVolume (a θ : ℝ) : detExpMeasure 𝕜 m a θ =
      ((coordVolume 𝕜 m).restrict {A | (A : Matrix (Fin m) (Fin m) 𝕜).PosDef}).withDensity
        fun A ↦ ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^
          (a - dimDivRank 𝕜 m) *
            Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace))) := by
  rw [detExpMeasure_def, invMeasure_def, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_setOf_posDef_selfAdjoint] with A hA
  have hA0 : 0 < RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det :=
    (RCLike.pos_iff.1 (Matrix.PosDef.det_pos hA)).1
  rw [Pi.mul_apply, hdet_def, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA0.le _), ← mul_assoc,
    ← Real.rpow_add hA0, neg_add_eq_sub]

end TauCeti.SelfAdjointMatrix
