/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Algebra.Star.Projection.Unitary
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Exponential unitaries of self-adjoint elements and projections

For a complete normed complex algebra `A` with continuous `[StarModule ℂ A]`
(`star (z • a) = conj z • star a`):
* `selfAdjoint.star_expUnitary`: `star (expUnitary b) = expUnitary (-b)`.
* `selfAdjoint.expUnitaryPath`, `expUnitaryPath_apply`: continuous path from `1` to `expUnitary x`.
* `IsStarProjection.coe_expUnitary_smul`, `IsStarProjection.coe_expUnitary_pi_smul`: formulas for
  `expUnitary (t • p)` and `expUnitary (π • p)`.
* `Unitary.expUnitary_pi_smul_half_one_sub`, `Unitary.joined_one_of_isSelfAdjoint`: using
  `Unitary.isStarProjection_half_one_sub` (`TauCeti.Algebra.Star.Projection.Unitary`), a
  self-adjoint unitary `u` has `r = 2⁻¹ • (1 - u)` with `expUnitary (π • r) = u`, joining `u` to
  `1`.

Ref: Bratteli & Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, §2.5.3;
Blackadar, *K-Theory for Operator Algebras*, §4.6.
-/

public section

noncomputable section

section Star
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A]
  [CompleteSpace A] [StarModule ℂ A]

namespace selfAdjoint
/-- The adjoint of `expUnitary` is `expUnitary` of the negative. -/
@[simp] theorem star_expUnitary (b : selfAdjoint A) : star (expUnitary b) = expUnitary (-b) := by
  rw [Unitary.star_eq_inv, inv_eq_of_mul_eq_one_right]
  rw [← Commute.expUnitary_add (Commute.refl (b : A)).neg_right, add_neg_cancel, expUnitary_zero]
/-- For a self-adjoint element `x` in a complete normed complex algebra with continuous
conjugate-linear involution, the continuous path `t ↦ selfAdjoint.expUnitary ((t : ℝ) • x)` from
`1` to `selfAdjoint.expUnitary x`. -/
def expUnitaryPath (x : selfAdjoint A) : Path 1 (expUnitary x) where
  toFun t := expUnitary ((t : ℝ) • x)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp
/-- Pointwise evaluation of `selfAdjoint.expUnitaryPath`. -/
@[simp] theorem expUnitaryPath_apply (x : selfAdjoint A) (t : unitInterval) :
    expUnitaryPath x t = expUnitary ((t : ℝ) • x) := (rfl)
end selfAdjoint

/-- For a star projection `p`, `expUnitary (t • p)` equals `1 + (exp (t * I) - 1) • p`. -/
theorem IsStarProjection.coe_expUnitary_smul {p : A} (hp : IsStarProjection p) (t : ℝ) :
    ((selfAdjoint.expUnitary (t • ⟨p, hp.isSelfAdjoint⟩) : unitary A) : A) =
      1 + (Complex.exp (t * Complex.I) - 1) • p := by
  simp only [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
  rw [← Complex.coe_smul t p, smul_smul, mul_comm Complex.I, hp.isIdempotentElem.exp_smul,
    ← Complex.exp_eq_exp_ℂ]
/-- At `t = π`, `expUnitary (π • p)` equals the reflection `1 - 2 • p`. -/
theorem IsStarProjection.coe_expUnitary_pi_smul {p : A} (hp : IsStarProjection p) :
    ((selfAdjoint.expUnitary (Real.pi • ⟨p, hp.isSelfAdjoint⟩) : unitary A) : A) =
      1 - (2 : ℝ) • p := by
  rw [hp.coe_expUnitary_smul Real.pi, Complex.exp_pi_mul_I, ← Complex.coe_smul (2 : ℝ) p,
    sub_eq_add_neg (1 : A), ← neg_smul]
  congr 2; norm_num
/-- Every self-adjoint unitary `u` is `expUnitary (π • r)` for `r = 2⁻¹ • (1 - u)`. -/
theorem Unitary.expUnitary_pi_smul_half_one_sub (u : unitary A) (hu : IsSelfAdjoint (u : A)) :
    selfAdjoint.expUnitary (Real.pi • ⟨(2⁻¹ : ℝ) • (1 - (u : A)),
      (Unitary.isStarProjection_half_one_sub u hu).isSelfAdjoint⟩) = u := by
  ext; rw [(Unitary.isStarProjection_half_one_sub u hu).coe_expUnitary_pi_smul, smul_smul]; norm_num
/-- A self-adjoint unitary in a complete normed complex algebra with continuous conjugate-linear
involution lies in the path component of the identity. -/
theorem Unitary.joined_one_of_isSelfAdjoint (u : unitary A) (hu : IsSelfAdjoint (u : A)) :
    Joined (1 : unitary A) u :=
  -- Mathlib's `selfAdjoint.expUnitaryPathToOne` requires `[CStarAlgebra A]`.
  ⟨(selfAdjoint.expUnitaryPath (Real.pi • ⟨(2⁻¹ : ℝ) • (1 - (u : A)),
    (Unitary.isStarProjection_half_one_sub u hu).isSelfAdjoint⟩)).cast rfl
    (Unitary.expUnitary_pi_smul_half_one_sub u hu).symm⟩
end Star
