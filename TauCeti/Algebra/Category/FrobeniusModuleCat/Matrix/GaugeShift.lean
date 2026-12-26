/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic

/-!
# Right-factor gauge shifts of matrix difference systems

For `q ∈ Kˣ`, the difference operator acts by `σ(f)(X) = f(qX)`.
Gauging the system with matrix `M(X) (X I - B)` by `I - X⁻¹ B` gives `(X I - q⁻¹ B) M(X)`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q) and Remark 4.14.
-/

public noncomputable section

open Polynomial TauCeti

open Matrix

namespace TauCeti.MatrixDifferenceSystem

variable {K : Type*} [Field K]

/-- For `q ∈ Kˣ` and `σ(f)(X) = f(qX)`, gauging the system with matrix `M(X) (X I - B)`
by `I - X⁻¹ B` gives `(X I - q⁻¹ B) M(X)`. -/
theorem gauge_rightFactorGaugeGL_matrix_val {m : ℕ} (q : Kˣ) (M : Matrix (Fin m) (Fin m) K[X])
    (B : Matrix (Fin m) (Fin m) K) (A : GL (Fin m) (RatFunc K))
    (hA : (A : Matrix (Fin m) (Fin m) (RatFunc K)) =
      (M * charmatrix B).map (algebraMap K[X] (RatFunc K))) :
    (((TauCeti.MatrixDifferenceSystem.mk (σ := (TauCeti.RatFunc.rescale q).toRingHom) m A).gauge
      (rightFactorGaugeGL B)).matrix.val : Matrix (Fin m) (Fin m) (RatFunc K)) =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) := by
  have hinv : (((rightFactorGaugeGL B)⁻¹ : GL (Fin m) (RatFunc K)) :
      Matrix (Fin m) (Fin m) (RatFunc K)) = (rightFactorGaugeRatFunc B)⁻¹ :=
    by rw [Matrix.coe_units_inv, coe_rightFactorGaugeGL]
  rw [gauge_matrix]
  -- The system size is definitionally `m`, including after the gauge transformation.
  change (Units.map (RingHom.mapMatrix (m := Fin m) (TauCeti.RatFunc.rescale q).toRingHom)
    (rightFactorGaugeGL B) * A * (rightFactorGaugeGL B)⁻¹).val = _
  simp only [Units.val_mul, Units.coe_map]
  rw [coe_rightFactorGaugeGL, hinv, hA]
  exact map_rescale_rightFactorGaugeRatFunc_mul_mul_inv q M B

end TauCeti.MatrixDifferenceSystem
