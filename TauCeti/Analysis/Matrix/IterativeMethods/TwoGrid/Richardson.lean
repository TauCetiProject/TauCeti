/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
import TauCeti.Algebra.Ring.Commute
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Two-grid convergence in the energy norm with Richardson smoothing

In the Galerkin setting of a multigrid hierarchy, with Richardson's smoother `N = Λ⁻¹ I` for a
bound `Λ ≥ ‖A‖` and `Λ ‖A⁻¹ − p A_c⁻¹ r‖ ≤ C_A`, the two-grid matrix satisfies (Hackbusch,
Theorem 11.47, for `Λ = ‖A‖`)

`‖M^TG(ν₁, ν₂)‖_A ≤ C_A √(η₀(2ν₁) η₀(2ν₂))` and `‖M^TG(ν₁, 0)‖_A ≤ √(C_A η₀(2ν₁))`

(`TauCeti.LevelHierarchy.energyOpNorm_twoGridMatrix_le_richardson`). As `η₀(ν) ≤ 1 / (ν + 1)`, the
two norms are at most `C_A / √((2ν₁ + 1)(2ν₂ + 1))` and `√C_A / √(2ν₁ + 1)`
(`TauCeti.LevelHierarchy.energyOpNorm_twoGridMatrix_le_div_sqrt_richardson`). For the proof, let
`Q = A⁻¹ − p A_c⁻¹ r`, which is positive semidefinite and at most `A⁻¹`. The conjugate
`L M^TG L⁻¹` is `S^ν₂ L Q L S^ν₁ = X₂ᴴ X₁` with `X = Q^{1/2} L S^ν`, and
`‖X‖² ≤ ‖Q‖ ‖A S^{2ν}‖ ≤ C_A η₀(2ν)` by `Matrix.l2_opNorm_sqrt_mul_sqrt_mul_sq_le` and Richardson's
smoothing bound; without post-smoothing the factor `L Q^{1/2}` has norm at most `1`, as
`0 ≤ L Q L ≤ I`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Theorem 11.47 and the estimate before it, p. 306,
  with (11.78a,b) for Richardson's iteration.
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace TauCeti.LevelHierarchy

open Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

variable (H : LevelHierarchy 𝕜)

/-- In the Galerkin setting, with `Q = A⁻¹ − p A_c⁻¹ r` at the fine level, `‖Q^{1/2} A^{1/2}‖ ≤ 1`,
as `A^{1/2} Q A^{1/2} = I − A^{1/2} p A_c⁻¹ pᴴ A^{1/2} ≤ I`. -/
private theorem norm_sqrt_inv_sub_coarse_mul_sqrt_le_one {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ) :
    ‖CFC.sqrt ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * CFC.sqrt (H.A (ℓ + 1))‖ ≤
      1 := by
  have hpd := hG.posDef_fine
  have hQ := posSemidef_inv_sub_coarse hG
  set A := H.A (ℓ + 1)
  set Q := A⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ with hQdef
  have hRR : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hdet := hpd.isUnit_det_sqrt
  have hLAL : CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
    rw [← hpd.posSemidef.inv_sqrt_mul_inv_sqrt, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]
  have hP : (CFC.sqrt A * (H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * CFC.sqrt A).PosSemidef := by
    rw [hG.restr_eq]
    exact PosSemidef.sqrt_mul_mul_sqrt A
      (hG.posDef_coarse.inv.posSemidef.mul_mul_conjTranspose_same (H.prol ℓ))
  -- The complement of the Gram matrix is the coarse-space positive semidefinite sandwich.
  have hid : (1 : ℝ) • 1 - (CFC.sqrt Q * CFC.sqrt A)ᴴ * (CFC.sqrt Q * CFC.sqrt A) =
      CFC.sqrt A * (H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * CFC.sqrt A := by
    simp only [one_smul, ← star_eq_conjTranspose, star_mul,
      (CFC.sqrt_nonneg Q).star_eq, (CFC.sqrt_nonneg A).star_eq]
    rw [Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt Q), hRR, ← Matrix.mul_assoc, hQdef, Matrix.mul_sub,
      Matrix.sub_mul, hLAL, sub_sub_cancel]
  have := (l2_opNorm_sq_le_iff_posSemidef zero_le_one).2 (hid ▸ hP)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- **Two-grid convergence in the energy norm with Richardson smoothing** (Hackbusch, Theorem
11.47, where `Λ = ‖A‖`). In the Galerkin setting, if the smoother at the fine level `ℓ + 1` is
Richardson's iteration `N = Λ⁻¹ I` with `‖A‖ ≤ Λ`, and `Λ ‖A⁻¹ − p A_c⁻¹ r‖ ≤ C_A`, then the
two-grid matrix with `ν₁` pre- and `ν₂` post-smoothing steps has energy norm at most
`C_A √(η₀(2ν₁) η₀(2ν₂))`, and without post-smoothing at most `√(C_A η₀(2ν₁))`, where `η₀` is
`richardsonEta`. -/
theorem energyOpNorm_twoGridMatrix_le_richardson {ℓ : ℕ} {C_A Λ : ℝ} (hG : H.IsGalerkinLevel ℓ)
    (hΛ : ‖H.A (ℓ + 1)‖ ≤ Λ) (hN : H.N (ℓ + 1) = (Λ⁻¹ : ℝ) • 1)
    (hA : Λ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A)
    (ν₁ ν₂ : ℕ) :
    energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
        C_A * √(richardsonEta (2 * ν₁) * richardsonEta (2 * ν₂)) ∧
      energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ 0 ℓ) ≤
        √(C_A * richardsonEta (2 * ν₁)) := by
  have hpd := hG.posDef_fine
  have hQ := posSemidef_inv_sub_coarse hG
  set A := H.A (ℓ + 1)
  set Q := A⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ
  have hS : H.smoother (ℓ + 1) = 1 - (Λ⁻¹ : ℝ) • A := by
    rw [smoother_def, hN, Matrix.smul_mul, Matrix.one_mul]
  have hLL : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hpd.posSemidef.nonneg
  have hRR : (CFC.sqrt Q)ᴴ * CFC.sqrt Q = Q := by
    rw [← star_eq_conjTranspose, (CFC.sqrt_nonneg Q).star_eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  -- Richardson's iteration matrix `S = I − Λ⁻¹ A` is Hermitian and commutes with `A^{1/2}`.
  have hLS : Commute (CFC.sqrt A) (1 - (Λ⁻¹ : ℝ) • A) :=
    ((Commute.refl A).one_sub_smul_right _).cfcSqrt
  have hSh : (1 - (Λ⁻¹ : ℝ) • A).IsHermitian :=
    isHermitian_one.sub (hpd.isHermitian.smul (IsSelfAdjoint.all _))
  have hM (ν₁ ν₂ : ℕ) : energyOpNorm A (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
      ‖(CFC.sqrt Q * CFC.sqrt A * (1 - (Λ⁻¹ : ℝ) • A) ^ ν₂)ᴴ *
        (CFC.sqrt Q * CFC.sqrt A * (1 - (Λ⁻¹ : ℝ) • A) ^ ν₁)‖ := by
    have hconj := conjugate_mul_mul_eq_conjTranspose_mul hLL hpd.isUnit_det_sqrt hRR
      (by simpa only [← star_eq_conjTranspose] using (CFC.sqrt_nonneg A).star_eq)
      (hSh.pow ν₂).eq (hLS.pow_right ν₁) (hLS.pow_right ν₂)
    rw [← hconj, ← hS, ← H.twoGridMatrix_eq ν₁ ν₂ ℓ hpd.isUnit]
    exact (hpd.energyOpNorm_eq_l2_opNorm _).le
  have hX' (ν : ℕ) : ‖CFC.sqrt Q * CFC.sqrt A * (1 - (Λ⁻¹ : ℝ) • A) ^ ν‖ ≤
      √(C_A * richardsonEta (2 * ν)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine (l2_opNorm_sqrt_mul_sqrt_mul_sq_le Q A _).trans ?_
    rw [(hSh.pow ν).eq, ← pow_add, ← two_mul]
    have := (richardsonEta_pos (2 * ν)).le
    have hS := mul_le_mul_of_nonneg_left
      (hpd.posSemidef.norm_mul_one_sub_inv_smul_pow_le hΛ (2 * ν)) (norm_nonneg Q)
    nlinarith
  have hC : 0 ≤ C_A := (mul_nonneg ((norm_nonneg _).trans hΛ) (norm_nonneg _)).trans hA
  refine ⟨(hM ν₁ ν₂).trans ((norm_mul_le _ _).trans ?_),
    (hM ν₁ 0).trans ((norm_mul_le _ _).trans ?_)⟩
  · rw [l2_opNorm_conjTranspose]
    refine (mul_le_mul (hX' ν₂) (hX' ν₁) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hC, Real.sqrt_mul hC, Real.sqrt_mul (richardsonEta_pos _).le,
      mul_mul_mul_comm, Real.mul_self_sqrt hC, mul_comm (√(richardsonEta (2 * ν₂)))]
  · rw [l2_opNorm_conjTranspose, pow_zero, Matrix.mul_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hX' ν₁)
    exact norm_sqrt_inv_sub_coarse_mul_sqrt_le_one H hG

/-- **Explicit two-grid rates with Richardson smoothing.** In the setting of
`TauCeti.LevelHierarchy.energyOpNorm_twoGridMatrix_le_richardson`, the two-grid matrix with `ν₁`
pre- and `ν₂` post-smoothing steps has energy norm at most `C_A / √((2ν₁ + 1)(2ν₂ + 1))`, and
without post-smoothing at most `√C_A / √(2ν₁ + 1)`. -/
theorem energyOpNorm_twoGridMatrix_le_div_sqrt_richardson {ℓ : ℕ} {C_A Λ : ℝ}
    (hG : H.IsGalerkinLevel ℓ) (hΛ : ‖H.A (ℓ + 1)‖ ≤ Λ) (hN : H.N (ℓ + 1) = (Λ⁻¹ : ℝ) • 1)
    (hA : Λ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A) (ν₁ ν₂ : ℕ) :
    energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
        C_A / √((2 * ν₁ + 1) * (2 * ν₂ + 1)) ∧
      energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ 0 ℓ) ≤ √C_A / √(2 * ν₁ + 1) := by
  have hC : 0 ≤ C_A := (mul_nonneg ((norm_nonneg _).trans hΛ) (norm_nonneg _)).trans hA
  have hη (ν : ℕ) : richardsonEta (2 * ν) ≤ (2 * (ν : ℝ) + 1)⁻¹ := by
    simpa using richardsonEta_le_inv (2 * ν)
  have h := H.energyOpNorm_twoGridMatrix_le_richardson hG hΛ hN hA ν₁ ν₂
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · rw [div_eq_mul_inv, ← Real.sqrt_inv, mul_inv]
    gcongr
    · exact (richardsonEta_pos _).le
    · exact hη ν₁
    · exact hη ν₂
  · rw [Real.sqrt_mul hC, div_eq_mul_inv, ← Real.sqrt_inv]
    gcongr
    exact hη ν₁

end TauCeti.LevelHierarchy
