/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Uniform
import TauCeti.Analysis.Normed.Module.RademacherSum.ComplexSignHull
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Complex coefficients on real signs: the constant `π / 2` cannot be lowered

For independent real signs `rᵢ`, vectors `xᵢ` of a complex normed space and complex coefficients
`cᵢ` with `‖cᵢ‖ ≤ 1`, the contraction principle with complex coefficients states that
`‖∑ i, cᵢ rᵢ xᵢ‖_{Lᵖ}` is at most `π / 2` times `‖∑ i, rᵢ xᵢ‖_{Lᵖ}`, for every `1 ≤ p ≤ ∞`. It
follows by writing `c` as a combination of real sign vectors of total mass at most `π / 2`
(`TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one`) and absorbing each sign vector
into the signs `rᵢ`. This file shows that `π / 2` cannot be lowered: for every
`C < π / 2` there is a finite example in which the Rademacher sum with coefficients `c` is more
than `C` times the one with coefficients `1`, simultaneously for every exponent `0 < p ≤ ∞`
(`TauCeti.exists_complex_contraction_counterexample`).

The example lives on the sign cube `Fin n → Bool` with its uniform probability measure. Let
`ζⱼ = exp (2πj i / n)` and take the vectors `xⱼ(e) = ±ζⱼ`, the sign being that of `eⱼ`, in the space
of complex functions on the sign cube with the supremum norm, and the coefficients
`cⱼ = ζⱼ⁻¹ = exp (-2πj i / n)`, so that `cⱼ ζⱼ = 1`.

* For every choice of signs `r`, the coordinate of `∑ⱼ rⱼ cⱼ xⱼ` at `e = r` is `n`, and no
  coordinate exceeds `n` in modulus; so this sum has norm exactly `n`.
* Every coordinate of `∑ⱼ rⱼ xⱼ` is a real sign sum of the roots of unity `ζⱼ`, of modulus at most
  `2n / π + 2π` (`TauCeti.norm_sum_units_smul_exp_le`).

Both norms are independent of the signs, so the two `Lᵖ` norms are `n` and at most `2n / π + 2π`,
whose ratio tends to `π / 2`.

## Main declarations

* `TauCeti.exists_complex_contraction_counterexample`: no constant below `π / 2` works in the
  contraction principle for complex coefficients and real signs, at any exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 181–186.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped Real ENNReal NNReal

namespace TauCeti

/-- The `n`-th root of unity `ζⱼ = exp (2πj i / n)`, the `j`-th power of `exp (2π i / n)`. -/
private def unitRoot (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp ((2 * π * j / n : ℝ) * Complex.I)

/-- The test vector `xⱼ`: the function `e ↦ ±ζⱼ` on the sign cube, with the sign of `eⱼ`. -/
private def signedUnitRoot (n : ℕ) (j : Fin n) (e : Fin n → Bool) : ℂ :=
  if e j then unitRoot n j else -unitRoot n j

/-- The roots of unity `ζⱼ` have modulus `1`. -/
private lemma norm_unitRoot (n : ℕ) (j : Fin n) : ‖unitRoot n j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- A boolean sign times a boolean sign, applied to a product, is the corresponding real sign
acting on the product. -/
private lemma ite_neg_mul_ite_neg (a b : Bool) (u v : ℂ) :
    (if a then u else -u) * (if b then v else -v) =
      ((if a then 1 else -1 : ℤˣ) * (if b then 1 else -1 : ℤˣ)) • (u * v) := by
  cases a <;> cases b <;> simp

/-- The coordinates of the Rademacher sum with coefficients `1` are real sign sums of the
`n`-th roots of unity, so its supremum norm is at most `2n / π + 2π` for every choice of signs. -/
private lemma norm_sum_ite_smul_signedUnitRoot_le (n : ℕ) (r : Fin n → Bool) :
    ‖∑ j, (if r j then (1 : ℂ) else -1) • signedUnitRoot n j‖ ≤ 2 * n / π + 2 * π := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e ↦ ?_
  refine le_of_eq_of_le ?_ (norm_sum_units_smul_exp_le
    fun j ↦ (if r j then 1 else -1 : ℤˣ) * (if e j then 1 else -1 : ℤˣ))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signedUnitRoot]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases r j <;> cases e j <;> simp [unitRoot]

/-- With the inverse roots of unity `ζⱼ⁻¹` as coefficients, every coordinate of the Rademacher sum
is a sum of `n` signs, and the coordinate at the signs themselves is `n`; so its supremum norm is
exactly `n` for every choice of signs. -/
private lemma norm_sum_ite_smul_signedUnitRoot_eq (n : ℕ) (r : Fin n → Bool) :
    ‖∑ j, (if r j then (unitRoot n j)⁻¹ else -(unitRoot n j)⁻¹) • signedUnitRoot n j‖ = n := by
  -- each term at the coordinate `e` is the sign `±1` comparing `r j` with `e j`
  have hcoord (e : Fin n → Bool) :
      (∑ j, (if r j then (unitRoot n j)⁻¹ else -(unitRoot n j)⁻¹) • signedUnitRoot n j) e =
        ∑ j, (((if r j then 1 else -1 : ℤˣ) * (if e j then 1 else -1 : ℤˣ) : ℤˣ) : ℂ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signedUnitRoot]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_neg_mul_ite_neg, inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [norm_unitRoot])),
      Units.smul_def, zsmul_eq_mul, mul_one]
  have hunit (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  refine le_antisymm ((pi_norm_le_iff_of_nonneg n.cast_nonneg).2 fun e ↦ ?_) ?_
  · rw [hcoord]
    calc _ ≤ ∑ j, ‖(((if r j then 1 else -1 : ℤˣ) * (if e j then 1 else -1 : ℤˣ) : ℤˣ) : ℂ)‖ :=
          norm_sum_le _ _
      _ = n := by simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
  · refine le_of_eq_of_le ?_ (norm_le_pi_norm _ r)
    rw [hcoord]
    simp only [Int.units_mul_self, Units.val_one, Int.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast]

/-- **The constant `π / 2` in the complex contraction principle for real signs is optimal.**
For every `C < π / 2` there are `n`, vectors `xᵢ` of the complex space of functions on the sign
cube `Fin n → Bool` with the supremum norm, and complex coefficients `cᵢ` with `‖cᵢ‖ ≤ 1` such
that, under the uniform probability measure on the sign cube and for every exponent `p ≠ 0`
(including `p = ∞`), the `Lᵖ` norm of `r ↦ ∑ i, (±cᵢ) • xᵢ` exceeds `C` times that of
`r ↦ ∑ i, (±1) • xᵢ`, the signs being those of the coordinates `rᵢ`. -/
theorem exists_complex_contraction_counterexample {C : ℝ≥0} (hC : (C : ℝ) < π / 2) :
    ∃ (n : ℕ) (x : Fin n → (Fin n → Bool) → ℂ) (c : Fin n → ℂ), (∀ i, ‖c i‖ ≤ 1) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 →
        (C : ℝ≥0∞) * eLpNorm (fun r : Fin n → Bool ↦ ∑ i, (if r i then (1 : ℂ) else -1) • x i) p
            (Measure.uniformOfFinset univ) <
          eLpNorm (fun r : Fin n → Bool ↦ ∑ i, (if r i then c i else -c i) • x i) p
            (Measure.uniformOfFinset univ) := by
  -- choose `n` with `C (2n / π + 2π) < n`
  have hπ := Real.pi_pos
  have ha : 0 < 1 - 2 * C / π := by
    rw [sub_pos, div_lt_one hπ]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π * C / (1 - 2 * C / π))
  have hnpos : (0 : ℝ) < n := (div_nonneg (by positivity) ha.le).trans_lt hn
  have hCn : (C : ℝ) * (2 * n / π + 2 * π) < n := by
    have h := (div_lt_iff₀ ha).1 hn
    have hexpand : (C : ℝ) * (2 * n / π + 2 * π) = n - n * (1 - 2 * C / π) + 2 * π * C := by
      field_simp
      ring
    linarith
  refine ⟨n, signedUnitRoot n, fun j ↦ (unitRoot n j)⁻¹, fun j ↦ by simp [norm_unitRoot],
    fun p hp ↦ ?_⟩
  set μ := Measure.uniformOfFinset (univ : Finset (Fin n → Bool))
  -- the sum with coefficients `1` is at most `2n / π + 2π` in every `Lᵖ`
  have hle : eLpNorm (fun r : Fin n → Bool ↦
      ∑ j, (if r j then (1 : ℂ) else -1) • signedUnitRoot n j) p μ ≤
        ENNReal.ofReal (2 * n / π + 2 * π) := by
    refine (eLpNorm_le_of_ae_bound .of_discrete
      (.of_forall (norm_sum_ite_smul_signedUnitRoot_le n))).trans_eq ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  -- the sum with the inverse coefficients has norm `n` everywhere, hence `Lᵖ` norm `n`
  have heq : eLpNorm (fun r : Fin n → Bool ↦
      ∑ j, (if r j then (unitRoot n j)⁻¹ else -(unitRoot n j)⁻¹) • signedUnitRoot n j) p μ =
        n := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ (n : ℝ)) .of_discrete aestronglyMeasurable_const
      (.of_forall fun r ↦ by rw [norm_sum_ite_smul_signedUnitRoot_eq, Real.norm_natCast]),
      eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_natCast]
  rw [heq]
  calc (C : ℝ≥0∞) * _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * n / π + 2 * π) := by gcongr
    _ = ENNReal.ofReal (C * (2 * n / π + 2 * π)) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < n := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hnpos).2 hCn

end TauCeti
