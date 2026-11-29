/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Haar integrals through finite quotients

A measurable surjective homomorphism to a finite group pushes a left-invariant measure to
counting measure scaled by the volume of the kernel. For a function pulled back from the
quotient, this identifies the squared mass of its Haar conjugacy integral with the squared
energy of its finite conjugacy average. In particular, an estimate for a local mass integral
can be used in a finite character pairing with no loss depending on the quotient order.

The conjugacy-integral comparison is motivated by `New.Filling.integral_extendedBesselChar_conj_eq`
and `New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le` in
`New/Spanning/Unfolding/Moments.lean` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh/src
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace MonoidHom

variable {K Q : Type*} [Group K] [Group Q] [MeasurableSpace K] [MeasurableMul K]
  [MeasurableSpace Q] [MeasurableSingletonClass Q] (q : K →* Q)
  (μ : Measure K) [μ.IsMulLeftInvariant]

/-- A surjective measurable group homomorphism to a countable group pushes a left-invariant
measure to counting measure times the mass of its kernel. -/
theorem map_measure_eq_smul_count [Countable Q] (hq : Measurable q)
    (hsurj : Function.Surjective q) :
    μ.map q = μ (q.ker : Set K) • Measure.count := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj a
  have hfiber : q ⁻¹' {q x} = (x⁻¹ * ·) ⁻¹' (q.ker : Set K) := by
    ext y
    simpa [inv_mul_eq_one] using (eq_comm : q y = q x ↔ q x = q y)
  rw [Measure.map_apply hq (measurableSet_singleton _), hfiber, measure_preimage_mul]
  simp

variable [Fintype Q]

/-- Integrate a function pulled back from a finite quotient by summing its values with the
volume of the kernel as the weight per fiber. -/
theorem integral_comp_eq_measureReal_ker_smul_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hq : Measurable q) (hsurj : Function.Surjective q)
    (f : Q → E) : ∫ x, f (q x) ∂μ = μ.real (q.ker : Set K) • ∑ a, f a := by
  have hf : StronglyMeasurable f := (SimpleFunc.ofFinite f).stronglyMeasurable
  rw [← integral_map hq.aemeasurable hf.aestronglyMeasurable,
    q.map_measure_eq_smul_count μ hq hsurj, integral_smul_measure, integral_count, measureReal_def]

/-- The Haar conjugacy integral of a function pulled back from a finite quotient is the
finite conjugacy average at the image point, scaled by the total mass. -/
theorem integral_conj_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hq : Measurable q) (hsurj : Function.Surjective q) (f : Q → E) (x : K) :
    ∫ y, f (q (y * x * y⁻¹)) ∂μ =
      μ.real univ • ((Fintype.card Q : ℝ)⁻¹ • ∑ a : Q, f (a * q x * a⁻¹)) := by
  have hmass : μ.real univ = μ.real (q.ker : Set K) * Fintype.card Q := by
    have h := q.integral_comp_eq_measureReal_ker_smul_sum μ hq hsurj (fun _ ↦ (1 : ℝ))
    simpa [smul_eq_mul] using h
  simp only [map_mul, map_inv]
  rw [q.integral_comp_eq_measureReal_ker_smul_sum μ hq hsurj (fun a ↦ f (a * q x * a⁻¹)),
    hmass, smul_smul, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The squared mass of the Haar conjugacy integral of a function on a finite quotient equals
its finite conjugacy energy times the volume of one fiber and the square of the total volume.
The finite energy uses an unweighted sum of squares of the normalized conjugacy averages. -/
theorem lintegral_eNorm_integral_conj_comp_sq_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hq : Measurable q) (hsurj : Function.Surjective q)
    (f : Q → E) : ∫⁻ x, ‖(∫ y, f (q (y * x * y⁻¹)) ∂μ)‖ₑ ^ 2 ∂μ =
      μ (q.ker : Set K) * ENNReal.ofReal (μ.real univ) ^ 2 *
        ∑ a : Q, ‖((Fintype.card Q : ℝ)⁻¹ • ∑ b : Q, f (b * a * b⁻¹))‖ₑ ^ 2 := by
  let A (a : Q) := (Fintype.card Q : ℝ)⁻¹ • ∑ b : Q, f (b * a * b⁻¹)
  have hnorm (a : Q) : ‖μ.real univ • A a‖ₑ ^ 2 =
      ENNReal.ofReal (μ.real univ) ^ 2 * ‖A a‖ₑ ^ 2 := by
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg measureReal_nonneg, mul_pow]
  calc
    _ = ∫⁻ x, ‖μ.real univ • A (q x)‖ₑ ^ 2 ∂μ := by
      exact lintegral_congr fun x ↦ by rw [q.integral_conj_comp_eq μ hq hsurj f]
    _ = ∫⁻ a, ‖μ.real univ • A a‖ₑ ^ 2 ∂μ.map q :=
      (lintegral_map (measurable_of_countable fun a ↦ ‖μ.real univ • A a‖ₑ ^ 2) hq).symm
    _ = μ (q.ker : Set K) * ENNReal.ofReal (μ.real univ) ^ 2 * ∑ a, ‖A a‖ₑ ^ 2 := by
      rw [q.map_measure_eq_smul_count μ hq hsurj, lintegral_smul_measure, lintegral_count,
        tsum_fintype]
      simp only [hnorm, ← Finset.mul_sum, smul_eq_mul, mul_assoc]

end MonoidHom
