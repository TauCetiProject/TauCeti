/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Complex.AngularProfile
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Angular maxima of complex sign sums

For complex scalars `zᵢ`, the largest norm of a signed sum is the largest, over unit complex
numbers `u`, of `∑ᵢ |Re(u zᵢ)|`. Every angular projection is bounded by the signed maximum,
and a rotation aligning a maximizing signed sum with the positive real axis attains equality.
The statements include the empty family and zero coefficients.

Regard the coordinate signs as vectors in the complex supremum-norm space of functions on
the sign cube. Their Rademacher sum has norm equal to the number of coordinates at every
outcome. The angular identity computes the norm of the same synthesis with arbitrary complex
coefficients; for real coefficients this norm is their `ℓ¹` norm. This is the deterministic
reduction used to compare circular random sums with sign sums, and with real random sums,
sharply, before estimating the angular maximum probabilistically.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 10–14, for comparison of symmetric coefficient laws.
-/

public noncomputable section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every angular absolute projection sum is at most the largest complex sign sum. -/
theorem sum_abs_re_mul_le_pi_norm_sum_units_smul (z : ι → ℂ) (u : Circle) :
    (∑ i, |((u : ℂ) * z i).re|) ≤ ‖fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i‖ := by
  let ε : ι → ℤˣ := fun i ↦ if 0 ≤ ((u : ℂ) * z i).re then 1 else -1
  have heq : ∑ i, |((u : ℂ) * z i).re| = ((u : ℂ) * ∑ i, ε i • z i).re := by
    rw [mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ ((u : ℂ) * z i).re
    · simp only [ε, ite_eq_left hi, one_smul, abs_of_nonneg hi]
    · simp only [ε, ite_eq_right hi, Int.units_smul_eq_cast_mul, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg, Complex.neg_re,
        abs_of_neg (lt_of_not_ge hi)]
  rw [heq]
  calc
    _ ≤ ‖(u : ℂ) * ∑ i, ε i • z i‖ := Complex.re_le_norm _
    _ = ‖∑ i, ε i • z i‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    _ ≤ ‖fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i‖ :=
      norm_le_pi_norm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i) ε

/-- Some angular projection attains the largest norm of a complex sign sum. -/
theorem exists_sum_abs_re_mul_eq_pi_norm_sum_units_smul (z : ι → ℂ) :
    ∃ u : Circle, (∑ i, |((u : ℂ) * z i).re|) =
      ‖fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i‖ := by
  obtain ⟨ε, hε⟩ := Pi.exists_norm_apply_eq_norm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i)
  let w := ∑ i, ε i • z i
  let u := Circle.exp (-Complex.arg w)
  have hrot : (u : ℂ) * w = (‖w‖ : ℂ) := Circle.exp_neg_arg_mul_self w
  refine ⟨u, le_antisymm (sum_abs_re_mul_le_pi_norm_sum_units_smul z u) ?_⟩
  rw [← hε]
  have hre : ‖w‖ = ∑ i, (((ε i : ℤ) : ℝ) * ((u : ℂ) * z i).re) := by
    rw [← Complex.ofReal_re ‖w‖, ← hrot]
    simp only [w, mul_sum, Complex.re_sum, Int.units_smul_eq_cast_mul,
      mul_left_comm (u : ℂ), ← Complex.ofReal_intCast, Complex.re_ofReal_mul]
  rw [hre]
  apply sum_le_sum
  intro i _
  simpa only [abs_mul, abs_unit_intCast, one_mul] using
    le_abs_self (((ε i : ℤ) : ℝ) * ((u : ℂ) * z i).re)

/-- The supremum norm of the complex sign-cube synthesis is the angular supremum of the
sum of the absolute real projections of its coefficients. -/
theorem pi_norm_sum_units_smul_eq_iSup_sum_abs_re_mul (z : ι → ℂ) :
    ‖fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i‖ =
      ⨆ u : Circle, ∑ i, |((u : ℂ) * z i).re| := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨exists_sum_abs_re_mul_eq_pi_norm_sum_units_smul z, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact sum_abs_re_mul_le_pi_norm_sum_units_smul z u

/-- The norm of the complex coordinate-sign synthesis is the angular supremum of the
sum of the absolute real projections of its coefficients. -/
theorem norm_sum_smul_intCast_apply_eq_iSup_sum_abs_re_mul (z : ι → ℂ) :
    ‖∑ i, z i • (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℂ))‖ =
      ⨆ u : Circle, ∑ i, |((u : ℂ) * z i).re| := by
  have hs : (∑ i, z i • (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℂ))) =
      (fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i) := by
    ext ε
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.units_smul_eq_cast_mul,
      mul_comm]
  rw [hs, pi_norm_sum_units_smul_eq_iSup_sum_abs_re_mul]

/-- The sign-cube synthesis and the sum of angular profiles have the same supremum norm. -/
theorem norm_sum_angularProfile_eq_norm_sum_smul_intCast_apply (z : ι → ℂ) :
    ‖∑ i, Complex.angularProfile (z i)‖ =
      ‖∑ i, z i • (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℂ))‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm,
    norm_sum_smul_intCast_apply_eq_iSup_sum_abs_re_mul]
  congr 1
  ext u
  simp only [FunLike.coe_sum, Finset.sum_apply, Complex.angularProfile_apply,
    Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Every signed sum of the complex coordinate-sign family in the supremum-norm space
of functions on its sign cube has norm equal to the number of coordinates. -/
@[simp] theorem norm_sum_units_smul_intCast_apply_eq_card (η : ι → ℤˣ) :
    ‖∑ i, η i • (fun ε : ι → ℤˣ ↦ (((ε i : ℤ) : ℂ)))‖ = Fintype.card ι := by
  apply le_antisymm
  · calc
      _ ≤ ∑ i, ‖η i • (fun ε : ι → ℤˣ ↦ (((ε i : ℤ) : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [norm_units_zsmul]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2
          (fun ε ↦ by simp only [Complex.norm_intCast, abs_unit_intCast, le_refl])
      _ = _ := by simp
  · have h := norm_le_pi_norm
      (∑ i, η i • (fun ε : ι → ℤˣ ↦ (((ε i : ℤ) : ℂ)))) η
    simpa [sum_apply, Int.units_smul_eq_cast_mul, Int.cast_units_mul_self] using h

/-- With real coefficients, the complex coordinate-sign synthesis has supremum norm equal to
the `ℓ¹` norm of its coefficients. -/
@[simp] theorem norm_sum_real_smul_intCast_apply (t : ι → ℝ) :
    ‖∑ i, t i • (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℂ))‖ = ∑ i, |t i| := by
  have hre (u : Circle) :
      ∑ i, |((u : ℂ) * (t i : ℂ)).re| = |(u : ℂ).re| * ∑ i, |t i| := by
    simp only [Complex.re_mul_ofReal, abs_mul, mul_sum]
  have hle (u : Circle) : |(u : ℂ).re| * ∑ i, |t i| ≤ ∑ i, |t i| :=
    mul_le_of_le_one_left (sum_nonneg fun i _ ↦ abs_nonneg (t i))
      ((Complex.abs_re_le_norm _).trans (Circle.norm_coe u).le)
  simp_rw [← Complex.coe_smul (t _), norm_sum_smul_intCast_apply_eq_iSup_sum_abs_re_mul, hre]
  refine le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨∑ i, |t i|, ?_⟩ 1 (by simp))
  rintro _ ⟨u, rfl⟩
  exact hle u

/-- Every Rademacher moment at a nonzero exponent of the complex coordinate-sign family
equals the number of coordinates. -/
@[simp] theorem rademacherMoment_intCast_apply_eq_card {p : ℝ} (hp : p ≠ 0) :
    rademacherMoment p (fun i (ε : ι → ℤˣ) ↦ (((ε i : ℤ) : ℂ))) = Fintype.card ι := by
  rw [rademacherMoment_def]
  simp_rw [norm_sum_units_smul_intCast_apply_eq_card]
  rw [Fintype.expect_const]
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp, Real.rpow_one]

end TauCeti
