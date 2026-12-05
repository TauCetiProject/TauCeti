/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm
public import TauCeti.MeasureTheory.Function.Lp.CountBasis
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Analysis.RCLike.Basic

/-!
# Examples: the `S_p` norms of constant Schur multipliers

**One point.** On a one-point space of mass `w > 0`, the Schur multiplier with the constant
symbol `c` has `‖S_c‖_p = |c|` for every `p`, whatever `w`
(`TauCeti.Examples.SchurMultiplierNorm.schurMultiplierNorm_smul_one_unit`).

**The supremum is over `‖A‖_p ≤ 1`.** On `{1, 2}` with counting measure, the identity
multiplier `S_1 = id` has `‖S_1‖₁ = 1`
(`TauCeti.Examples.SchurMultiplierNorm.schurMultiplierNorm_one_count`), while the operator
`A = I/√2` has `‖A‖₂ = 1` and `‖A‖₁ = √2`
(`TauCeti.Examples.SchurMultiplierNorm.schattenGauge_two_invSqrtTwoIdentity`,
`TauCeti.Examples.SchurMultiplierNorm.schattenGauge_one_invSqrtTwoIdentity`): a supremum of
`‖S_1 A‖₁` over `‖A‖₂ ≤ 1` would be at least `√2`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples.SchurMultiplierNorm

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **Check: the constant symbol on a one-point space.** For the point mass of weight `w > 0`,
`‖S_c‖_p = |c|` for every `p`, whatever `w`. -/
theorem schurMultiplierNorm_smul_one_unit {w : ℝ≥0} (hw : w ≠ 0) (c : 𝕜) :
    schurMultiplierNorm p
      (c • (1 : Lp 𝕜 ∞ ((w • Measure.dirac ()).prod (w • Measure.dirac ())))) = ‖c‖ₑ := by
  have : Nontrivial (Lp 𝕜 2 (w • Measure.dirac ())) :=
    (nontrivial_Lp_iff two_ne_zero ENNReal.ofNat_ne_top).2
      ⟨inferInstance, Set.univ, .univ, by simp [hw], by simp⟩
  exact schurMultiplierNorm_smul_one c

/-- **Check: the identity multiplier on `{1, 2}`** has `‖S_1‖₁ = 1`. -/
theorem schurMultiplierNorm_one_count :
    schurMultiplierNorm 1
      (1 : Lp 𝕜 ∞ ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2)))) =
        1 :=
  schurMultiplierNorm_one

/-- The operator `I/√2` on `L²` of counting measure on `{1, 2}`. -/
def invSqrtTwoIdentity : Lp 𝕜 2 (Measure.count : Measure (Fin 2)) →L[𝕜]
    Lp 𝕜 2 (Measure.count : Measure (Fin 2)) :=
  ((Real.sqrt 2)⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 _

/-- The extended Schatten gauge of `I/√2` at a finite exponent `q` is `2^(1/q) / √2`. -/
theorem schattenGauge_invSqrtTwoIdentity {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    schattenGauge q (invSqrtTwoIdentity (𝕜 := 𝕜)) =
      ENNReal.ofReal (Real.sqrt 2)⁻¹ * (2 : ℝ≥0∞) ^ (1 / q.toReal) := by
  rw [invSqrtTwoIdentity, schattenGauge_smul, schattenGauge_id_of_finiteDimensional]
  simp only [hq, ↓reduceIte]
  rw [L2.finrank_Lp_count, Fintype.card_fin, ← RCLike.ofReal_inv, RCLike.eNorm_ofReal,
    Real.eNorm_of_nonneg (by positivity), Nat.cast_ofNat]

/-- **Check: `‖I/√2‖₂ = 1`.** -/
theorem schattenGauge_two_invSqrtTwoIdentity :
    schattenGauge 2 (invSqrtTwoIdentity (𝕜 := 𝕜)) = 1 := by
  rw [schattenGauge_invSqrtTwoIdentity (q := 2) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  rw [← Real.sqrt_eq_rpow]
  field_simp

/-- **Check: `‖I/√2‖₁ = √2`.** -/
theorem schattenGauge_one_invSqrtTwoIdentity :
    schattenGauge 1 (invSqrtTwoIdentity (𝕜 := 𝕜)) = ENNReal.ofReal (Real.sqrt 2) := by
  rw [schattenGauge_invSqrtTwoIdentity (q := 1) ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
    ENNReal.rpow_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  field_simp
  linarith

end TauCeti.Examples.SchurMultiplierNorm
