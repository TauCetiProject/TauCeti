/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearDistortion.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Composition
import TauCeti.Analysis.Real.Sqrt

/-!
# The Hilbert–Schmidt distortion of a composition

Let `V`, `W`, `X` be oriented real inner product spaces of the same dimension `n ≥ 1`, and let
`A : V → W` and `B : W → X` be linear. The Hilbert–Schmidt distortion `q_S` of the composition is
bounded by the Hilbert–Schmidt distortion of one factor and the outer distortion `q_O` of the
other:

    q_S(B ∘ A) ≤ q_O(B) q_S(A),   q_S(B ∘ A) ≤ q_S(B) q_O(A),

with `0 · ∞ = 0`. These follow from `‖B ∘ A‖_HS ≤ ‖B‖ ‖A‖_HS` and `‖B ∘ A‖_HS ≤ ‖B‖_HS ‖A‖`.

As `q_S ≤ q_O`, both bounds are at least as good as `q_O(B) q_O(A)`. In dimension `0` they fail for
two orientation-reversing maps, which have distortion `0` while their composition has distortion
`1`.
-/

public section

open Module TauCeti.UnitarilyInvariantSeminorm
open scoped ENNReal

namespace Orientation

variable {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {n : ℕ} [Fact (finrank ℝ V = n)] [Fact (finrank ℝ W = n)] [Fact (finrank ℝ X = n)]
  (oV : Orientation ℝ V (Fin n)) (oW : Orientation ℝ W (Fin n)) (oX : Orientation ℝ X (Fin n))

omit [FiniteDimensional ℝ X] in
/-- `q_S(B ∘ A) ≤ q_O(B) q_S(A)` in positive dimension. -/
theorem hilbertSchmidtDistortion_comp_le_outerDistortion_mul (hn : 0 < n) (A : V →ₗ[ℝ] W)
    (B : W →ₗ[ℝ] X) :
    oV.hilbertSchmidtDistortion oX (B ∘ₗ A) ≤
      oW.outerDistortion oX B * oV.hilbertSchmidtDistortion oW A := by
  by_cases hBA : B ∘ₗ A = 0
  · simp [hBA, oV.hilbertSchmidtDistortion_zero oX hn]
  have hA : A ≠ 0 := by rintro rfl; simp at hBA
  have hB : B ≠ 0 := by rintro rfl; simp at hBA
  have hqA := (oV.hilbertSchmidtDistortion_eq_zero_iff oW hn).not.mpr hA
  have hqB := oW.outerDistortion_ne_zero oX hB
  rcases lt_or_ge 0 (oV.orientedJacobian oW A) with hJA | hJA
  swap
  · rw [oV.hilbertSchmidtDistortion_of_nonpos oW hJA hA, ENNReal.mul_top hqB]
    exact le_top
  rcases lt_or_ge 0 (oW.orientedJacobian oX B) with hJB | hJB
  swap
  · rw [oW.outerDistortion_of_nonpos oX hJB hB, ENNReal.top_mul hqA]
    exact le_top
  have hJ := oV.orientedJacobian_comp oW oX A B
  rw [oV.hilbertSchmidtDistortion_of_pos oX (hJ ▸ mul_pos hJB hJA),
    oW.outerDistortion_of_pos oX hJB, oV.hilbertSchmidtDistortion_of_pos oW hJA,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (norm_nonneg _) n) hJB.le), div_mul_div_comm,
    ← mul_pow, hJ, mul_left_comm]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (apply_nonneg _ _) ?_ n) (by positivity))
  exact B.frobenius_comp_le_left A (LinearMap.toContinuousLinearMap B).le_opNorm

/-- `q_S(B ∘ A) ≤ q_S(B) q_O(A)` in positive dimension. -/
theorem hilbertSchmidtDistortion_comp_le_mul_outerDistortion (hn : 0 < n) (A : V →ₗ[ℝ] W)
    (B : W →ₗ[ℝ] X) :
    oV.hilbertSchmidtDistortion oX (B ∘ₗ A) ≤
      oW.hilbertSchmidtDistortion oX B * oV.outerDistortion oW A := by
  by_cases hBA : B ∘ₗ A = 0
  · simp [hBA, oV.hilbertSchmidtDistortion_zero oX hn]
  have hA : A ≠ 0 := by rintro rfl; simp at hBA
  have hB : B ≠ 0 := by rintro rfl; simp at hBA
  have hqA := oV.outerDistortion_ne_zero oW hA
  have hqB := (oW.hilbertSchmidtDistortion_eq_zero_iff oX hn).not.mpr hB
  rcases lt_or_ge 0 (oV.orientedJacobian oW A) with hJA | hJA
  swap
  · rw [oV.outerDistortion_of_nonpos oW hJA hA, ENNReal.mul_top hqB]
    exact le_top
  rcases lt_or_ge 0 (oW.orientedJacobian oX B) with hJB | hJB
  swap
  · rw [oW.hilbertSchmidtDistortion_of_nonpos oX hJB hB, ENNReal.top_mul hqA]
    exact le_top
  have hJ := oV.orientedJacobian_comp oW oX A B
  have hs := Real.sqrt_natCast_pow_self_pos n
  rw [oV.hilbertSchmidtDistortion_of_pos oX (hJ ▸ mul_pos hJB hJA),
    oW.hilbertSchmidtDistortion_of_pos oX hJB, oV.outerDistortion_of_pos oW hJA,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (apply_nonneg _ _) n) (mul_pos hs hJB).le),
    div_mul_div_comm, ← mul_pow, hJ, mul_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (apply_nonneg _ _) ?_ n) (mul_pos hs (mul_pos hJB hJA)).le)
  rw [mul_comm]
  exact B.frobenius_comp_le_right A (norm_nonneg _) (LinearMap.toContinuousLinearMap A).le_opNorm

end Orientation
