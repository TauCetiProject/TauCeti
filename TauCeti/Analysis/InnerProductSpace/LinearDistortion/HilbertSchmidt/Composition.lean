/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearDistortion.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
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

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ X] in
/-- A bound `qBA ≤ qB * qA` for distortions of `B ∘ A`, `B` and `A` need only be proved when `J(A)`
and `J(B)` are positive, if `qBA` vanishes for `B ∘ A = 0` and each of `qA` and `qB` is nonzero for
a nonzero map and infinite for a nonzero map with nonpositive Jacobian. -/
private theorem le_mul_of_forall_orientedJacobian_pos {A : V →ₗ[ℝ] W} {B : W →ₗ[ℝ] X}
    {qBA qB qA : ℝ≥0∞} (hBA : B ∘ₗ A = 0 → qBA = 0) (hA : A ≠ 0 → qA ≠ 0) (hB : B ≠ 0 → qB ≠ 0)
    (hA' : oV.orientedJacobian oW A ≤ 0 → A ≠ 0 → qA = ⊤)
    (hB' : oW.orientedJacobian oX B ≤ 0 → B ≠ 0 → qB = ⊤)
    (h : 0 < oV.orientedJacobian oW A → 0 < oW.orientedJacobian oX B → qBA ≤ qB * qA) :
    qBA ≤ qB * qA := by
  by_cases h₀ : B ∘ₗ A = 0
  · simp [hBA h₀]
  have hA₀ : A ≠ 0 := by rintro rfl; simp at h₀
  have hB₀ : B ≠ 0 := by rintro rfl; simp at h₀
  rcases le_or_gt (oV.orientedJacobian oW A) 0 with hJA | hJA
  · simp [hA' hJA hA₀, ENNReal.mul_top (hB hB₀)]
  rcases le_or_gt (oW.orientedJacobian oX B) 0 with hJB | hJB
  · simp [hB' hJB hB₀, ENNReal.top_mul (hA hA₀)]
  exact h hJA hJB

/-- `q_S(B ∘ A) ≤ q_O(B) q_S(A)` in positive dimension. -/
theorem hilbertSchmidtDistortion_comp_le_outerDistortion_mul (hn : 0 < n) (A : V →ₗ[ℝ] W)
    (B : W →ₗ[ℝ] X) :
    oV.hilbertSchmidtDistortion oX (B ∘ₗ A) ≤
      oW.outerDistortion oX B * oV.hilbertSchmidtDistortion oW A := by
  refine oV.le_mul_of_forall_orientedJacobian_pos oW oX
    (fun h ↦ h ▸ oV.hilbertSchmidtDistortion_zero oX hn)
    (oV.hilbertSchmidtDistortion_eq_zero_iff oW hn).not.mpr (oW.outerDistortion_ne_zero oX)
    (oV.hilbertSchmidtDistortion_of_nonpos oW) (oW.outerDistortion_of_nonpos oX) fun hJA hJB ↦ ?_
  have hJ := oV.orientedJacobian_comp oW oX A B
  rw [oV.hilbertSchmidtDistortion_of_pos oX (hJ ▸ mul_pos hJB hJA),
    oW.outerDistortion_of_pos oX hJB, oV.hilbertSchmidtDistortion_of_pos oW hJA,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (norm_nonneg _) n) hJB.le), div_mul_div_comm,
    ← mul_pow, hJ, mul_left_comm]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (apply_nonneg _ _) ?_ n) (by positivity))
  simpa using schatten_comp_le_left 2 B A (LinearMap.toContinuousLinearMap B).le_opNorm

/-- `q_S(B ∘ A) ≤ q_S(B) q_O(A)` in positive dimension. -/
theorem hilbertSchmidtDistortion_comp_le_mul_outerDistortion (hn : 0 < n) (A : V →ₗ[ℝ] W)
    (B : W →ₗ[ℝ] X) :
    oV.hilbertSchmidtDistortion oX (B ∘ₗ A) ≤
      oW.hilbertSchmidtDistortion oX B * oV.outerDistortion oW A := by
  refine oV.le_mul_of_forall_orientedJacobian_pos oW oX
    (fun h ↦ h ▸ oV.hilbertSchmidtDistortion_zero oX hn) (oV.outerDistortion_ne_zero oW)
    (oW.hilbertSchmidtDistortion_eq_zero_iff oX hn).not.mpr (oV.outerDistortion_of_nonpos oW)
    (oW.hilbertSchmidtDistortion_of_nonpos oX) fun hJA hJB ↦ ?_
  have hJ := oV.orientedJacobian_comp oW oX A B
  have hs := Real.sqrt_natCast_pow_self_pos n
  rw [oV.hilbertSchmidtDistortion_of_pos oX (hJ ▸ mul_pos hJB hJA),
    oW.hilbertSchmidtDistortion_of_pos oX hJB, oV.outerDistortion_of_pos oW hJA,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (apply_nonneg _ _) n) (mul_pos hs hJB).le),
    div_mul_div_comm, ← mul_pow, hJ, mul_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (apply_nonneg _ _) ?_ n) (mul_pos hs (mul_pos hJB hJA)).le)
  rw [mul_comm]
  simpa using schatten_comp_le_right 2 B A (norm_nonneg _)
    (LinearMap.toContinuousLinearMap A).le_opNorm

end Orientation
