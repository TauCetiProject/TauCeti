/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Automorphy.Basic

/-!
# Multiplication in cusp frames

The square of the half-parameter is the coarse coordinate. Reducing the sum of the
frame exponents modulo two therefore transfers its quotient by two to the coefficient.
In particular, multiplying two sections in odd frames introduces a simple zero even
when both coefficients are units.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.Subgroup.CuspDatum

variable {Γ : Subgroup PSL(2, ℝ)} (D : Γ.CuspDatum)

/-- Multiplication in the reduced frame extracts one coarse parameter per pair of
half-parameters. The exponents need not already be reduced. -/
theorem automorphyFrame_mul_automorphyFrame (s : SL(2, ℝ)) (k l : ℤ) (r t : ℕ) (τ : ℍ) :
    automorphyFrame D s k r τ * automorphyFrame D s l t τ =
      automorphyFrame D s (k + l) ((r + t) % 2) τ * coordinate D τ ^ ((r + t) / 2) := by
  rw [automorphyFrame_def, automorphyFrame_def, automorphyFrame_def, neg_add,
    zpow_add₀ (denom_ne_zero _ _), ← sqrtCoordinate_sq D, ← pow_mul,
    mul_mul_mul_comm, ← pow_add, mul_assoc (_ * _) (sqrtCoordinate D τ ^ _),
    ← pow_add, Nat.mod_add_div]

/-- Two sections expressed in cusp frames admit a product coefficient in the reduced
frame. Its order includes the carry from the half-parameters, even for zero germs. -/
theorem exists_analyticAt_mul_automorphyFrame (s : SL(2, ℝ)) (k l : ℤ) (r t : ℕ)
    {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      analyticOrderAt (𝕜 := ℂ) H 0 = ↑((r + t) / 2) +
        (analyticOrderAt (𝕜 := ℂ) F 0 + analyticOrderAt (𝕜 := ℂ) G 0) ∧
      ∀ τ : ℍ, (automorphyFrame D s k r τ * F (coordinate D τ)) *
          (automorphyFrame D s l t τ * G (coordinate D τ)) =
        automorphyFrame D s (k + l) ((r + t) % 2) τ * H (coordinate D τ) := by
  refine ⟨id ^ ((r + t) / 2) * (F * G), (analyticAt_id.pow _).mul (hF.mul hG), ?_, ?_⟩
  · rw [analyticOrderAt_mul (analyticAt_id.pow _) (hF.mul hG),
      analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, analyticOrderAt_mul hF hG,
      nsmul_eq_mul, mul_one]
  · intro τ
    rw [mul_mul_mul_comm, automorphyFrame_mul_automorphyFrame, mul_assoc]
    rfl

end TauCeti.Subgroup.CuspDatum
