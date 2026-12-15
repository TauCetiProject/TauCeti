/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Scaling Fourier coefficients

At level `Γ₁(N)`, one is a strict period for every `N`, including zero.
The width-one Fourier coefficients of cusp forms therefore commute with scalar multiplication.
-/

public section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

/-- At level `Γ₁(N)`, scaling a cusp form scales its width-one coefficients. -/
@[simp]
theorem CuspForm.qExpansion_one_coeff_smul_Gamma1_map {N : ℕ} {k : ℤ}
    (c : ℂ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (c • ⇑f)).coeff n = c * (qExpansion 1 f).coeff n := by
  rw [ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) c f,
    PowerSeries.coeff_smul, smul_eq_mul]
