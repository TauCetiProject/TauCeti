/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Analysis.Normed.Module.Dual.SumNorm

/-!
# The sum norm of a Hahn–Banach splitting need not be submultiplicative

In a unital normed algebra `B` with `‖1‖ = 1`, a functional `φ` with `φ 1 = 1` and `‖φ‖ = 1`
(which Hahn–Banach provides) splits `B` as the scalars plus `ker φ`, and the resulting sum norm
`‖φ a‖ + ‖a - φ a • 1‖` is equivalent to the original norm
(`ContinuousLinearMap.sumNormEquiv`). This vector-space renorming need not be an algebra norm.

On `Fin 3 → ℂ` with pointwise multiplication and the sup norm, the coordinate average `average`
has `average 1 = 1` and `‖average‖ = 1`, so it is such a Hahn–Banach functional. For
`a = (1, -1, 0)` the sum norm of `a` is `1` while that of `a * a = (1, 1, 0)` is `4 / 3`
(`norm_averageSplitting_a`, `norm_averageSplitting_a_mul_a`), so the sum norm is not
submultiplicative (`exists_norm_averageSplitting_mul_lt`).

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §§1.3–1.5.
-/

public section

namespace TauCeti.SumNormExample

open ContinuousLinearMap

/-- The coordinate average on `Fin 3 → ℂ`. -/
noncomputable def average : StrongDual ℂ (Fin 3 → ℂ) :=
  (3 : ℂ)⁻¹ • ∑ i, ContinuousLinearMap.proj i

/-- The coordinate average is one third of the sum of the coordinates. -/
@[simp]
theorem average_apply (x : Fin 3 → ℂ) : average x = (x 0 + x 1 + x 2) / 3 := by
  simp [average, Fin.sum_univ_three, div_eq_inv_mul, mul_add]

/-- The coordinate average sends the identity to `1`. -/
theorem average_one : average 1 = 1 := by
  norm_num [average_apply]

/-- The coordinate average has norm one for the sup norm. -/
@[simp]
theorem norm_average : ‖average‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [average_apply, norm_div, RCLike.norm_ofNat, one_mul, div_le_iff₀ three_pos,
      ← Fin.sum_univ_three x]
    simpa [mul_comm] using
      norm_sum_le_of_le (n := fun _ ↦ ‖x‖) Finset.univ fun i _ ↦ norm_le_pi_norm x i
  · simpa only [average_one, norm_one, mul_one] using average.le_opNorm 1

/-- The splitting of `Fin 3 → ℂ` along the identity and the coordinate average, whose norm is
the sum norm `‖average x‖ + ‖x - average x • 1‖`. -/
noncomputable abbrev averageSplitting : (Fin 3 → ℂ) ≃L[ℂ] WithLp 1 (ℂ × average.ker) :=
  average.sumNormEquiv 1 average_one

/-- The triple `(1, -1, 0)`. -/
def a : Fin 3 → ℂ := ![1, -1, 0]

/-- The coordinates of `a` are those of the triple `(1, -1, 0)`. -/
@[simp]
theorem a_apply (i : Fin 3) : a i = ![1, -1, 0] i := (rfl)

/-- The sum norm of `a` is `1`. -/
theorem norm_averageSplitting_a : ‖averageSplitting a‖ = 1 := by
  have hφ : average a = 0 := by simp [a]
  rw [norm_sumNormEquiv, hφ, zero_smul, sub_zero, norm_zero, zero_add]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) ?_
  · fin_cases j <;> simp [a]
  · simpa [a] using norm_le_pi_norm a 0

/-- The sum norm of `a * a = (1, 1, 0)` is `4 / 3`. -/
theorem norm_averageSplitting_a_mul_a : ‖averageSplitting (a * a)‖ = 4 / 3 := by
  have hφ : average (a * a) = 2 / 3 := by
    simp only [average_apply, Pi.mul_apply, a]
    norm_num
  -- The coordinates of `a * a - (2 / 3) • 1` are `1 / 3`, `1 / 3` and `-2 / 3`.
  have hdiff : ‖a * a - (2 / 3 : ℂ) • 1‖ = 2 / 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j ↦ ?_) ?_
    · fin_cases j <;> simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, a] <;>
        norm_num
    · refine le_of_eq_of_le ?_ (norm_le_pi_norm _ 2)
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, a]
      norm_num
  rw [norm_sumNormEquiv, hφ, hdiff, norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat]
  norm_num

/-- The sum norm is not submultiplicative: `‖a‖ * ‖a‖ = 1 < 4 / 3 = ‖a * a‖` in the sum norm. -/
theorem exists_norm_averageSplitting_mul_lt :
    ∃ x y : Fin 3 → ℂ,
      ‖averageSplitting x‖ * ‖averageSplitting y‖ < ‖averageSplitting (x * y)‖ :=
  ⟨a, a, by rw [norm_averageSplitting_a, norm_averageSplitting_a_mul_a]; norm_num⟩

end TauCeti.SumNormExample
