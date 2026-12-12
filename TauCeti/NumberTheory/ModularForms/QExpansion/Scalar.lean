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

Away from zero the cusp function commutes with scaling pointwise. Its chosen value
at zero is the constant coefficient, so it controls the scaling of the whole series.
At level `Γ₁(N)`, width one works for every `N`, including zero.
-/

public section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

/-- All coefficients scale precisely when the cusp function scales. This applies to
arbitrary functions on the upper half-plane and arbitrary real widths. -/
theorem UpperHalfPlane.qExpansion_coeff_smul_iff_cuspFunction_smul
    {h : ℝ} {c : ℂ} {f : ℍ → ℂ} :
    (∀ n, (qExpansion h (c • f)).coeff n = c * (qExpansion h f).coeff n) ↔
      cuspFunction h (c • f) = c • cuspFunction h f := by
  constructor
  · intro heq
    funext q
    obtain rfl | hq := eq_or_ne q 0
    · simpa [qExpansion_coeff] using heq 0
    · simp [UpperHalfPlane.cuspFunction_of_ne_zero hq]
  · intro heq n
    have hexp : qExpansion h (c • f) = c • qExpansion h f := by
      ext m
      simp [qExpansion_coeff, heq, mul_left_comm]
    rw [hexp, map_smul, smul_eq_mul]

end TauCeti

/-- At level `Γ₁(N)`, scaling a cusp form scales its width-one coefficients. -/
@[simp]
theorem CuspForm.qExpansion_one_coeff_smul_Gamma1_map {N : ℕ} {k : ℤ}
    (c : ℂ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (c • ⇑f)).coeff n = c * (qExpansion 1 f).coeff n :=
  TauCeti.UpperHalfPlane.qExpansion_coeff_smul_iff_cuspFunction_smul.mpr
    (ModularForm.cuspFunction_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) c f) n
