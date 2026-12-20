/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift

/-!
# Right-factor gauge shifts of matrix difference systems

The normalized right-factor gauge produces the shifted matrix polynomial after rescaling.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q) and Remark 4.14.
-/

public noncomputable section

open Polynomial TauCeti

open Matrix

namespace TauCeti.MatrixDifferenceSystem

variable {K : Type*} [Field K]

/-- Effect of `rightFactorGaugeGL B` on a `MatrixDifferenceSystem` whose matrix is
`M(X) (X I - B)`. -/
theorem matrix_gauge_rightFactorGaugeGL {m : ℕ} (q : Kˣ) (M : Matrix (Fin m) (Fin m) K[X])
    (B : Matrix (Fin m) (Fin m) K) (A : GL (Fin m) (RatFunc K))
    (hA : (A : Matrix (Fin m) (Fin m) (RatFunc K)) =
      (M * charmatrix B).map (algebraMap K[X] (RatFunc K))) :
    (((TauCeti.MatrixDifferenceSystem.mk (σ := (TauCeti.RatFunc.rescale q).toRingHom) m A).gauge
      (rightFactorGaugeGL B)).matrix.val : Matrix (Fin m) (Fin m) (RatFunc K)) =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) := by
  have hinv : (((rightFactorGaugeGL B)⁻¹ : GL (Fin m) (RatFunc K)) :
      Matrix (Fin m) (Fin m) (RatFunc K)) = (rightFactorGaugeRat B)⁻¹ :=
    (coe_inv_rightFactorGaugeGL B).trans (inv_rightFactorGaugeRat B).symm
  -- The twisted map uses Units.map on mapMatrix and the matrix size projects from mk.
  -- Matching Units.val_mul and val_map_apply needs both definitional reductions.
  erw [MatrixDifferenceSystem.gauge_matrix, Units.val_mul, Units.val_mul,
    Matrix.GeneralLinearGroup.val_map_apply, coe_rightFactorGaugeGL, hinv, hA]
  exact map_rescale_rightFactorGaugeRat_mul_mul_inv q M B

end TauCeti.MatrixDifferenceSystem
