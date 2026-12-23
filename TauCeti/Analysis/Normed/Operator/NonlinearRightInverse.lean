/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bounded nonlinear right inverses

A surjective continuous linear map which is antilipschitz with constant `K` has a right inverse with
norm-bound constant `K` (`ContinuousLinearMap.NonlinearRightInverse.ofAntilipschitzWith`).

Right inverses of two continuous linear maps compose in the reverse order of the original
maps. Their norm-bound constants multiply. No linearity, continuity, or completeness assumption
on the right inverses is needed beyond the native `NonlinearRightInverse` data.
-/

public section

open Function
open scoped NNReal

namespace ContinuousLinearMap.NonlinearRightInverse

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {T : E →L[𝕜] F} {S : F →L[𝕜] G}

/-- The right inverse of a surjective continuous linear map which is antilipschitz with constant
`K`. Its norm-bound constant is `K`. -/
noncomputable def ofAntilipschitzWith {K : ℝ≥0} (hK : AntilipschitzWith K T) (hT : Surjective T) :
    T.NonlinearRightInverse where
  toFun := surjInv hT
  nnNorm := K
  bound' y := by simpa only [surjInv_eq hT] using T.bound_of_antilipschitz hK (surjInv hT y)
  right_inv' := surjInv_eq hT

/-- The norm-bound constant of `ofAntilipschitzWith` is the antilipschitz constant. -/
@[simp]
theorem ofAntilipschitzWith_nnNorm {K : ℝ≥0} (hK : AntilipschitzWith K T) (hT : Surjective T) :
    (ofAntilipschitzWith hK hT).nnNorm = K := by
  simp only [ofAntilipschitzWith]

/-- `ofAntilipschitzWith` is also a left inverse of `T`, which is injective. -/
@[simp]
theorem ofAntilipschitzWith_apply_apply {K : ℝ≥0} (hK : AntilipschitzWith K T) (hT : Surjective T)
    (x : E) : ofAntilipschitzWith hK hT (T x) = x :=
  hK.injective ((ofAntilipschitzWith hK hT).right_inv (T x))

/-- Compose bounded nonlinear right inverses. The inverse functions compose in the reverse
order of the original continuous linear maps. -/
def comp (R : T.NonlinearRightInverse) (Q : S.NonlinearRightInverse) :
    (S.comp T).NonlinearRightInverse where
  toFun z := R (Q z)
  nnNorm := R.nnNorm * Q.nnNorm
  bound' z := by
    calc
      ‖R (Q z)‖ ≤ R.nnNorm * ‖Q z‖ := R.bound _
      _ ≤ R.nnNorm * (Q.nnNorm * ‖z‖) :=
        mul_le_mul_of_nonneg_left (Q.bound z) R.nnNorm.coe_nonneg
      _ = (R.nnNorm * Q.nnNorm : ℝ≥0) * ‖z‖ := by
        rw [NNReal.coe_mul, mul_assoc]
  right_inv' z := by
    rw [ContinuousLinearMap.comp_apply, R.right_inv, Q.right_inv]

/-- The actual composed inverse is composition of the two inverse functions. -/
@[simp]
theorem comp_apply (R : T.NonlinearRightInverse) (Q : S.NonlinearRightInverse) (z : G) :
    R.comp Q z = R (Q z) := by
  simp only [comp]

/-- The public norm-bound constant of the composition is the product of the constants. -/
@[simp]
theorem comp_nnnorm (R : T.NonlinearRightInverse) (Q : S.NonlinearRightInverse) :
    (R.comp Q).nnNorm = R.nnNorm * Q.nnNorm := by
  simp only [comp]

end ContinuousLinearMap.NonlinearRightInverse
