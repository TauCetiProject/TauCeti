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

Scaling a modular form scales each Fourier coefficient at any positive strict period.
At level `Γ₁(N)`, one is a strict period for every `N`, including zero.
The width-one Fourier coefficients of cusp forms therefore commute with scalar multiplication,
by complex numbers or by elements of a subring of `ℂ`.
-/

public section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

/-- Scalar multiplication scales each Fourier coefficient at a positive strict period. -/
theorem ModularForm.qExpansion_coeff_smul {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (c : ℂ) (f : F) (n : ℕ) :
    (qExpansion h (c • ⇑f)).coeff n = c * (qExpansion h f).coeff n := by
  rw [ModularForm.qExpansion_smul hh hΓ, PowerSeries.coeff_smul, smul_eq_mul]

/-- At level `Γ₁(N)`, scaling a cusp form scales its width-one coefficients. -/
@[simp]
theorem CuspForm.qExpansion_one_coeff_smul_Gamma1_map {N : ℕ} {k : ℤ}
    (c : ℂ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (c • ⇑f)).coeff n = c * (qExpansion 1 f).coeff n :=
  ModularForm.qExpansion_coeff_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) c f n

/-- At level `Γ₁(N)`, scaling a cusp form by an element of a subring `O` of `ℂ` scales its
width-one coefficients. -/
theorem CuspForm.qExpansion_one_coeff_subring_smul_Gamma1_map {N : ℕ} {k : ℤ} {O : Subring ℂ}
    (c : O) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(c • f)).coeff n = c * (qExpansion 1 f).coeff n := by
  rw [Subring.smul_def, FunLike.coe_smul, qExpansion_one_coeff_smul_Gamma1_map]
