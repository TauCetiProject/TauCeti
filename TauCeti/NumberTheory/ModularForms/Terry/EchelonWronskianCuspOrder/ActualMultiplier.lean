/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.SerreJet

/-!
# The actual determinant multiplier

This file transports row covariance and the independent automorphy factor of every Serre-jet
column to the determinant of the actual functions.
-/

public noncomputable section

open Finset Matrix
open UpperHalfPlane

namespace TauCeti.EchelonWronskian

/-- Pointwise row covariance and independent column factors give the corresponding multiplier
of the actual function determinant. -/
theorem functionMatrixDet_row_column_covariance {n : ℕ}
    (rho : Matrix (Fin n) (Fin n) ℂ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ)) (columnFactor : Fin n → ℍ → ℂ) :
    functionMatrixDet
        ((Matrix.of fun i r => fun _ : ℍ => rho i r) * F * Matrix.diagonal columnFactor) =
      fun τ => rho.det * functionMatrixDet F τ * ∏ j, columnFactor j τ := by
  classical
  ext τ
  let ev : (ℍ → ℂ) →+* ℂ := Pi.evalRingHom (fun _ : ℍ => ℂ) τ
  change (ev.mapMatrix ((Matrix.of fun i r => fun _ : ℍ => rho i r) * F *
    Matrix.diagonal columnFactor)).det =
      rho.det * (ev.mapMatrix F).det * ∏ j, columnFactor j τ
  rw [(ev.mapMatrix).map_mul, (ev.mapMatrix).map_mul]
  have hrho : ev.mapMatrix (Matrix.of fun i r => fun _ : ℍ => rho i r) = rho := by
    ext i j
    rfl
  have hF : ev.mapMatrix F = Matrix.of (fun i j => F i j τ) := by
    ext i j
    rfl
  have hdiag : ev.mapMatrix (Matrix.diagonal columnFactor) =
      Matrix.diagonal (fun j => columnFactor j τ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [ev, Matrix.diagonal]
    · simp [ev, Matrix.diagonal, hij]
  rw [hrho, hF, hdiag]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]

/-- Any established row/column covariance of the actual Serre-jet matrix yields the exact
Wronskian multiplier.  In particular, no multiplier is postulated for the determinant itself. -/
theorem serreWronskian_multiplier_of_jet_covariance {n : ℕ} (weight : ℂ)
    (rho : Matrix (Fin n) (Fin n) ℂ) (F G : Fin n → ℍ → ℂ)
    (columnFactor : Fin n → ℍ → ℂ)
    (hcov : serreJetMatrix weight G =
      (Matrix.of fun i r => fun _ : ℍ => rho i r) * serreJetMatrix weight F *
        Matrix.diagonal columnFactor) :
    serreWronskian weight G =
      fun τ => rho.det * serreWronskian weight F τ * ∏ j, columnFactor j τ := by
  rw [serreWronskian, serreWronskian, hcov,
    functionMatrixDet_row_column_covariance]

end TauCeti.EchelonWronskian

end
