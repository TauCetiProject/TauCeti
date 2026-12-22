/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.Orbits
import Mathlib.Algebra.Order.Round

/-!
# Small representatives modulo translations

For coefficient estimates on vector-valued modular forms, a bound on the representation
in terms of the sum of squares of the matrix entries must be converted into a bound in
terms of the automorphy factor. Left translation preserves the bottom row and can be
absorbed when the translation acts isometrically on the value space.

We choose the representative by centering the image of i. The resulting bound is uniform
over the whole standard fundamental domain, including the vertical edges and the unit arc.

See M. Knopp and G. Mason, *On vector-valued modular forms and their Fourier coefficients*,
Acta Arith. 110 (2003), 117–124, pp. 121–123, for the coefficient growth argument.
-/

public section

open UpperHalfPlane ModularGroup
open scoped MatrixGroups Modular

namespace UpperHalfPlane

/-- On the standard domain the squared length of any real row is bounded by twice
the squared modulus of its linear polynomial. -/
theorem sq_add_sq_le_two_mul_normSq_of_mem_fd {z : ℍ} (hz : z ∈ 𝒟) (c d : ℝ) :
    c ^ 2 + d ^ 2 ≤ 2 * Complex.normSq ((c : ℂ) * z + d) := by
  have hnorm : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using hz.1
  have hre : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg z.re) hz.2 2
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, coe_re, coe_im, zero_mul,
    sub_zero, add_zero]
  linarith only [mul_le_mul_of_nonneg_left hnorm (sq_nonneg c),
    mul_le_mul_of_nonneg_left hre (sq_nonneg c), sq_nonneg (d + 2 * c * z.re)]

end UpperHalfPlane

namespace Matrix.SpecialLinearGroup

/-- The squared modulus of the image of i is the ratio of the squared row lengths. -/
theorem normSq_smul_I (g : SL(2, ℤ)) :
    Complex.normSq ↑(g • UpperHalfPlane.I) =
      ((g 0 0 : ℝ) ^ 2 + (g 0 1 : ℝ) ^ 2) / ((g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2) := by
  rw [coe_specialLinearGroup_apply, coe_I, Complex.normSq_div]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]
  simp only [add_comm (_ * Complex.I) _, Complex.normSq_add_mul_I]
  rw [add_comm, add_comm ((g 1 1 : ℝ) ^ 2)]

/-- Every translation coset has a representative whose sum of entry squares is at most
nine quarters of the squared bottom row length. The translating power is explicit so
that the factorization can be used under a representation. -/
theorem exists_T_zpow_mul_sum_sq_le (g : SL(2, ℤ)) :
    ∃ (n : ℤ) (M : SL(2, ℤ)), g = T ^ n * M ∧ M 1 = g 1 ∧
      (M 0 0 : ℝ) ^ 2 + (M 0 1 : ℝ) ^ 2 + ((M 1 0 : ℝ) ^ 2 + (M 1 1 : ℝ) ^ 2) ≤
        9 / 4 * ((M 1 0 : ℝ) ^ 2 + (M 1 1 : ℝ) ^ 2) := by
  let n := round (g • UpperHalfPlane.I).re
  let M := T ^ (-n) * g
  refine ⟨n, M, by simp [M], ?_, ?_⟩
  · funext j
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, coe_T_zpow, -map_zpow]
  have hre : |(M • UpperHalfPlane.I).re| ≤ 1 / 2 := by
    unfold M
    rw [mul_smul, re_T_zpow_smul, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  have him : (M • UpperHalfPlane.I).im ≤ 1 := by
    rcases im_smul_eq_or_le_inv M UpperHalfPlane.I with h | h
    · simpa using h.le
    · simpa using h
  have hnorm : Complex.normSq ↑(M • UpperHalfPlane.I) ≤ 5 / 4 := by
    rw [Complex.normSq_apply, coe_re, coe_im]
    nlinarith [abs_le.mp hre, (M • UpperHalfPlane.I).im_pos]
  have hpos := normSq_denom_pos M UpperHalfPlane.I.im_ne_zero
  rw [normSq_denom_I] at hpos
  push_cast at hpos
  rw [normSq_smul_I, div_le_iff₀ hpos] at hnorm
  linarith

end Matrix.SpecialLinearGroup

namespace UpperHalfPlane

/-- Write any point as a translate of a modular image of a point in the standard domain.
The middle matrix has squared entry sum at most `9 / 2` times the height ratio, and the
domain height is controlled even when the lower-left entry vanishes. -/
theorem exists_mem_fd_T_zpow_smul_eq_and_sum_sq_le (τ : ℍ) :
    ∃ (z : ℍ) (n : ℤ) (M : SL(2, ℤ)), z ∈ 𝒟 ∧ T ^ n • (M • z) = τ ∧
      Complex.normSq (denom M z) = z.im / τ.im ∧
      (M 0 0 : ℝ) ^ 2 + (M 0 1 : ℝ) ^ 2 + ((M 1 0 : ℝ) ^ 2 + (M 1 1 : ℝ) ^ 2) ≤
        9 / 2 * (z.im / τ.im) ∧ z.im ≤ max τ.im τ.im⁻¹ := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
  let z := g • τ
  obtain ⟨n, M, hM, -, hsize⟩ := g⁻¹.exists_T_zpow_mul_sum_sq_le
  have heq : T ^ n • (M • z) = τ := by rw [← mul_smul, ← hM, inv_smul_smul]
  have him : τ.im = z.im / Complex.normSq (denom M z) :=
    (congrArg im heq).symm.trans
      ((im_T_zpow_smul (M • z) n).trans (ModularGroup.im_smul_eq_div_normSq M z))
  have hratio : z.im / τ.im = Complex.normSq (denom M z) := by
    rw [him, div_div_cancel₀ z.im_ne_zero]
  refine ⟨z, n, M, hg, heq, hratio.symm, hsize.trans ?_, ?_⟩
  · have hrow := sq_add_sq_le_two_mul_normSq_of_mem_fd hg (M 1 0) (M 1 1)
    rw [hratio, denom_apply]
    push_cast at hrow
    linarith only [hrow]
  · rcases im_smul_eq_or_le_inv g τ with h | h
    · exact h.le.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)

end UpperHalfPlane
