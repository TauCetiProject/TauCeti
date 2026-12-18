/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Round
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Norming by a finite phase grid

Among the `J`-th roots of unity there is a rotation of any complex number whose real
part is at least `cos (π / J)` times its norm. This discretization of phase alignment
gives quantitative embeddings of finite complex ℓ¹ spaces into supremum spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §7.1, pp. 60–61.
-/

public section

open scoped Real

namespace Complex

/-- A `J`-th root of unity rotates `z` to within angle `π / J` of the nonnegative
real axis, so its real part recovers at least `cos (π / J)` of the norm. -/
theorem exists_cos_mul_norm_le_re_mul_exp (z : ℂ) {J : ℕ} (hJ : 0 < J) :
    ∃ k : Fin J, Real.cos (π / J) * ‖z‖ ≤
      ((Circle.exp (2 * π * k / J) : ℂ) * z).re := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJi : (0 : ℤ) < J := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  let a : ℝ := -z.arg * J / (2 * π)
  let m : ℤ := round a
  let k : Fin J := ⟨(m % J).toNat, by
    exact_mod_cast Int.toNat_lt (Int.emod_nonneg _ hJi.ne') |>.2
      (Int.emod_lt_of_pos _ hJi)⟩
  have hk : (k : ℝ) = (m % J : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg m hJi.ne')
  have hmod : Circle.exp (2 * π * k / J) = Circle.exp (2 * π * m / J) := by
    apply Circle.exp_eq_exp.mpr
    refine ⟨-(m / J), ?_⟩
    have hm : (m : ℝ) = (m % J : ℤ) + (J : ℝ) * (m / J : ℤ) := by
      exact_mod_cast (Int.emod_add_ediv_mul m J).symm.trans
        (by ring : m % J + m / J * J = m % J + J * (m / J))
    rw [hk, Int.cast_neg]
    field_simp
    nlinarith [hm]
  have hdist : |2 * π * m / J + z.arg| ≤ π / J := by
    have h := mul_le_mul_of_nonneg_left (abs_sub_round a)
      (by positivity : 0 ≤ 2 * π / J)
    have he : 2 * π * m / J + z.arg = -(2 * π / J * (a - m)) := by
      dsimp [a]
      field_simp
      ring
    rw [he, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π / J)]
    convert h using 1
    ring
  have hcos : Real.cos (π / J) ≤ Real.cos (2 * π * m / J + z.arg) := by
    rw [← Real.cos_abs (2 * π * m / J + z.arg)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by rw [div_le_iff₀ hJr]; nlinarith [Real.pi_pos, hJ1]) hdist
  refine ⟨k, ?_⟩
  rw [hmod]
  rw [Circle.coe_exp, mul_comm (Complex.exp _) z,
    re_mul_exp_ofReal_mul_I_eq_norm_mul_cos]
  simpa only [add_comm, mul_comm] using
    mul_le_mul_of_nonneg_right hcos (norm_nonneg z)

end Complex
