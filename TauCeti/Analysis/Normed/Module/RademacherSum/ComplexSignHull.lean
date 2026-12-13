/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.SignCos
import TauCeti.MeasureTheory.Integral.Bochner.Fintype

/-!
# Complex polydiscs and the absolutely convex hull of the real sign cube

Every vector `a : ι → ℂ` with `‖a i‖ ≤ 1` for all `i` is a complex combination
`a = ∑ ε, w ε • ε` of real sign vectors `ε : ι → ℤˣ` with total mass `∑ ε, ‖w ε‖ ≤ π / 2`
(`TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one`). In other words, the complex
polydisc lies in `π / 2` times the complex absolutely convex hull of the real sign cube. The
constant `π / 2` is optimal uniformly over the dimension
(`TauCeti.forall_exists_sum_norm_le_and_sum_units_smul_eq_iff`).

For a unit complex number the representation comes from averaging over a phase:
`exp (α i) = (1 / 4) ∫₀^{2π} sgn (cos (φ - α)) exp (φ i) dφ`
(`TauCeti.integral_sign_cos_sub_mul_exp`). Using the same phase `φ` for every coordinate makes
`φ ↦ (sgn (cos (φ - αᵢ)))ᵢ` a finitely valued map into the sign cube, whose fibres carry the
weights; this treats the torus (`TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_exp`). A point
`a = ‖a‖ exp (θ i)` of the closed unit disc is the midpoint of `exp ((θ ± δ) i)` for
`δ = arccos ‖a‖`, which costs no extra mass.

Optimality is tested on the `n`-th roots of unity `aⱼ = exp (2πj i / n)`. Pairing a
representation with `conj aⱼ` gives `n ≤ (∑ ε, ‖w ε‖) · max_ε ‖∑ⱼ εⱼ conj aⱼ‖`. The maximum is at
most the unweighted sample sum `sup_φ ∑ⱼ |sin (φ + 2πj / n)|`; for positive `n`, multiplying it by
the mesh `2π / n` gives a Riemann sum of `|sin|` over a period, which
`TauCeti.mul_sum_abs_sin_add_le` bounds by `4 + (2π)² / n`. So the maximum is at most
`2n / π + 2π` (`TauCeti.norm_sum_units_smul_exp_le`).

This is the deterministic step behind the complex contraction principle for real Rademacher sums
with constant `π / 2`.

## Main declarations

* `TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_exp`: the torus lies in `π / 2` times the
  absolutely convex hull of the real sign cube.
* `TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one`: so does the polydisc.
* `TauCeti.norm_sum_units_smul_exp_le`: real sign sums of the `n`-th roots of unity have norm at
  most `2n / π + 2π`.
* `TauCeti.pi_div_two_le_of_forall_exists_sum_norm_le_and_sum_units_smul_eq`: no smaller dilation
  works in every dimension.
* `TauCeti.forall_exists_sum_norm_le_and_sum_units_smul_eq_iff`: the dilation `C` works in every
  dimension if and only if `π / 2 ≤ C`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, §3.2, pp. 181–186 (contraction principles with real and complex coefficients).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace TauCeti

/-- A decomposition of complex coefficients into real sign vectors transports to any
family in a complex module. -/
theorem sum_smul_eq_sum_smul_sum_units_smul {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℂ E] (c : ι → ℂ) (w : (ι → ℤˣ) → ℂ)
    (hw : ∀ i, ∑ ε, ε i • w ε = c i) (f : ι → E) :
    ∑ i, c i • f i = ∑ ε, w ε • ∑ i, ε i • f i := by
  classical
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hw i, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [smul_assoc, smul_comm]

/-- **Points of the torus.** Every vector `i ↦ exp (β i * I)` of unit complex numbers is a
combination `∑ ε, w ε • ε` of the real sign vectors `ε : ι → ℤˣ` with complex weights of total mass
`∑ ε, ‖w ε‖ ≤ π / 2`. -/
theorem exists_sum_norm_le_and_sum_units_smul_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) :
    ∃ w : (ι → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ π / 2 ∧
      ∀ i, ∑ ε, ε i • w ε = Complex.exp (β i * Complex.I) := by
  -- the sign pattern of the phase `φ` relative to the angles `β`
  let E (φ : ℝ) : ι → ℤˣ := fun i ↦ if 0 ≤ Real.cos (φ - β i) then 1 else -1
  have hE (e : ι → ℤˣ) : MeasurableSet (E ⁻¹' {e}) := by
    have : E ⁻¹' {e} = ⋂ i, {φ | E φ i = e i} := by
      ext φ
      simp [funext_iff]
    rw [this]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hm : Measurable fun φ ↦ Real.cos (φ - β i) := by fun_prop
    rcases Int.units_eq_one_or (e i) with h | h <;> simp only [E, h]
    · simpa using measurableSet_le measurable_const hm
    · simpa using measurableSet_lt hm measurable_const
  -- away from the null set of zeros of the cosines, `E` gives the real sign of each cosine
  have hsign (i : ι) : ∀ᵐ φ, (((E φ i : ℤˣ) : ℤ) : ℂ) = (Real.sign (Real.cos (φ - β i)) : ℂ) := by
    have hzero : {φ | Real.cos (φ - β i) = 0} ⊆ range fun k : ℤ ↦ (2 * k + 1) * π / 2 + β i :=
      fun φ hφ ↦ by
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hφ
        exact ⟨k, by linarith⟩
    filter_upwards [((countable_range _).mono hzero).ae_notMem volume] with φ hφ
    rcases (Ne.symm hφ).lt_or_gt with h | h
    · simp [E, h.le, Real.sign_of_pos h]
    · simp [E, h.not_ge, Real.sign_of_neg h]
  let μ := volume.restrict (Ioc 0 (2 * π))
  let g : ℝ → ℂ := fun φ ↦ Complex.exp (φ * Complex.I)
  have hg : Integrable g μ := (by fun_prop : Continuous g).integrableOn_Ioc
  -- the weight of a sign vector is the integral of `exp (φ i)` over the phases producing it
  let W (e : ι → ℤˣ) : ℂ := ∫ φ in E ⁻¹' {e}, g φ ∂μ
  refine ⟨fun e ↦ W e / 4, ?_, fun i ↦ ?_⟩
  · have hW : ∑ e, ‖W e‖ ≤ 2 * π := by
      refine (sum_norm_setIntegral_preimage_singleton_le hE hg).trans_eq ?_
      simp [μ, g, Complex.norm_exp_ofReal_mul_I, Real.two_pi_pos.le]
    simp_rw [norm_div, Complex.norm_ofNat, ← Finset.sum_div]
    linarith
  · have hW : ∑ e, e i • W e = 4 * Complex.exp (β i * Complex.I) := by
      calc ∑ e, e i • W e = ∑ e, ((e i : ℤ) : ℂ) • W e :=
            Finset.sum_congr rfl fun e _ ↦ by rw [Int.units_smul_eq_cast_mul, smul_eq_mul]
        _ = ∫ φ in (0 : ℝ)..2 * π, (((E φ i : ℤˣ) : ℤ) : ℂ) * g φ := by
            rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
            simpa only [smul_eq_mul] using
              (integral_comp_smul_eq_sum_smul_setIntegral_preimage_singleton hE hg
                fun e : ι → ℤˣ ↦ ((e i : ℤ) : ℂ)).symm
        _ = ∫ φ in (0 : ℝ)..2 * π, (Real.sign (Real.cos (φ - β i)) : ℂ) * g φ :=
            intervalIntegral.integral_congr_ae ((hsign i).mono fun φ h _ ↦ by rw [h])
        _ = 4 * Complex.exp (β i * Complex.I) := by
            simpa using integral_sign_cos_sub_mul_exp 0 (β i)
    simp_rw [← smul_div_assoc, ← Finset.sum_div, hW]
    ring

/-- **The complex polydisc lies in `π / 2` times the absolutely convex hull of the real sign
cube.** Every `a : ι → ℂ` with `‖a i‖ ≤ 1` for all `i` is a combination `a = ∑ ε, w ε • ε` of the
real sign vectors `ε : ι → ℤˣ` with complex weights of total mass `∑ ε, ‖w ε‖ ≤ π / 2`. -/
theorem exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ w : (ι → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ π / 2 ∧ ∀ i, ∑ ε, ε i • w ε = a i := by
  -- `a i = ‖a i‖ exp (θ i)` is the midpoint of `exp ((θ ± δ) i)` for `δ = arccos ‖a i‖`
  obtain ⟨wp, hwp, hp⟩ := exists_sum_norm_le_and_sum_units_smul_eq_exp fun i ↦
    Complex.arg (a i) + Real.arccos ‖a i‖
  obtain ⟨wm, hwm, hm⟩ := exists_sum_norm_le_and_sum_units_smul_eq_exp fun i ↦
    Complex.arg (a i) - Real.arccos ‖a i‖
  refine ⟨fun e ↦ (wp e + wm e) / 2, ?_, fun i ↦ ?_⟩
  · calc ∑ e, ‖(wp e + wm e) / 2‖
        ≤ ∑ e, (‖wp e‖ + ‖wm e‖) / 2 := Finset.sum_le_sum fun e _ ↦ by
          rw [norm_div, Complex.norm_ofNat]
          gcongr
          exact norm_add_le _ _
      _ = ((∑ e, ‖wp e‖) + ∑ e, ‖wm e‖) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ π / 2 := by linarith
  · have hsplit : ∑ e, e i • ((wp e + wm e) / 2) =
        ((∑ e, e i • wp e) + ∑ e, e i • wm e) / 2 := by
      simp_rw [Int.units_smul_eq_cast_mul]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    have hcos : Complex.cos (Real.arccos ‖a i‖) = ‖a i‖ := by
      rw [← Complex.ofReal_cos, Real.cos_arccos (by linarith [norm_nonneg (a i)]) (ha i)]
    have hmid : Complex.exp (((Complex.arg (a i) + Real.arccos ‖a i‖ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((Complex.arg (a i) - Real.arccos ‖a i‖ : ℝ) : ℂ) * Complex.I) =
          2 * Complex.cos (Real.arccos ‖a i‖) * Complex.exp (Complex.arg (a i) * Complex.I) := by
      rw [Complex.two_cos]
      push_cast
      simp only [add_mul, sub_mul, neg_mul, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
      field_simp
    rw [hsplit, hp, hm, hmid, hcos]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (a i)]
    ring

/-- **Sign sums of roots of unity.** For every real sign vector `ε : Fin n → ℤˣ`,
`‖∑ j, εⱼ exp (2πj i / n)‖ ≤ 2n / π + 2π`. -/
theorem norm_sum_units_smul_exp_le {n : ℕ} (ε : Fin n → ℤˣ) :
    ‖∑ j, ε j • Complex.exp ((2 * π * j / n : ℝ) * Complex.I)‖ ≤ 2 * n / π + 2 * π := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Real.pi_pos.le]
  set T := ∑ j, ε j • Complex.exp ((2 * π * j / n : ℝ) * Complex.I) with hT
  set ψ := Complex.arg T
  -- the norm of `T` is the real part of `exp (-ψ i) T`, a signed sum of cosines
  have hre : ‖T‖ = ∑ j : Fin n, ((ε j : ℤ) : ℝ) * Real.cos ((j : ℕ) * (2 * π / n) - ψ) := by
    have hrot : (‖T‖ : ℂ) = Complex.exp (-(ψ * Complex.I)) * T := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I T]
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    -- the exponent of the `j`-th rotated term
    have hexp (j : Fin n) : -(ψ * Complex.I) + ((2 * π * j / n : ℝ) : ℂ) * Complex.I =
        (((j : ℕ) * (2 * π / n) - ψ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [← Complex.ofReal_re ‖T‖, hrot]
    simp only [hT, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Int.units_smul_eq_cast_mul, mul_left_comm (Complex.exp _), ← Complex.exp_add,
      hexp, ← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hbound := mul_sum_abs_sin_add_le n (-ψ + π / 2)
  rw [hre]
  calc ∑ j : Fin n, ((ε j : ℤ) : ℝ) * Real.cos ((j : ℕ) * (2 * π / n) - ψ)
      ≤ ∑ j : Fin n, |Real.cos ((j : ℕ) * (2 * π / n) - ψ)| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h, le_abs_self, neg_le_abs]
    _ = ∑ j ∈ Finset.range n, |Real.sin (-ψ + π / 2 + j * (2 * π / n))| := by
        -- `cos x = sin (x + π / 2)`
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ |Real.cos (j * (2 * π / n) - ψ)|) n]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Real.sin_add_pi_div_two]
        ring_nf
    _ ≤ 2 * n / π + 2 * π := by
        rw [← le_div_iff₀' (by positivity)] at hbound
        refine hbound.trans_eq ?_
        field_simp
        ring

/-- The `n`-th roots of unity are expensive to represent: every complex combination of real sign
vectors equal to `j ↦ exp (2πj i / n)` has total mass at least `n / (2n / π + 2π)`. -/
private theorem le_mul_sum_norm_of_sum_units_smul_eq_exp {n : ℕ} (w : (Fin n → ℤˣ) → ℂ)
    (hw : ∀ j : Fin n, ∑ ε, ε j • w ε = Complex.exp ((2 * π * j / n : ℝ) * Complex.I)) :
    (n : ℝ) ≤ (∑ ε, ‖w ε‖) * (2 * n / π + 2 * π) := by
  set a : Fin n → ℂ := fun j ↦ Complex.exp ((2 * π * j / n : ℝ) * Complex.I) with ha
  -- pair the representation with `conj a`
  have hpair : (n : ℂ) = ∑ ε, w ε * (starRingEnd ℂ) (∑ j, ε j • a j) := by
    have h1 : (n : ℂ) = ∑ j, (starRingEnd ℂ) (a j) * a j := by
      simp only [ha, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
      simp
    rw [h1]
    calc ∑ j, (starRingEnd ℂ) (a j) * a j
        = ∑ j, ∑ ε, (starRingEnd ℂ) (a j) * (((ε j : ℤ) : ℂ) * w ε) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [ha]
          rw [← hw j]
          simp_rw [Int.units_smul_eq_cast_mul]
      _ = ∑ ε, w ε * (starRingEnd ℂ) (∑ j, ε j • a j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          simp_rw [map_sum, Int.units_smul_eq_cast_mul, map_mul, map_intCast, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc (n : ℝ) = ‖(n : ℂ)‖ := by simp
    _ = ‖∑ ε, w ε * (starRingEnd ℂ) (∑ j, ε j • a j)‖ := by rw [hpair]
    _ ≤ ∑ ε, ‖w ε‖ * ‖∑ j, ε j • a j‖ :=
        (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul, Complex.norm_conj])
    _ ≤ ∑ ε, ‖w ε‖ * (2 * n / π + 2 * π) :=
        Finset.sum_le_sum fun ε _ ↦
          mul_le_mul_of_nonneg_left (norm_sum_units_smul_exp_le ε) (norm_nonneg _)
    _ = (∑ ε, ‖w ε‖) * (2 * n / π + 2 * π) := (Finset.sum_mul _ _ _).symm

/-- **Optimality of `π / 2`.** If every point of every complex polydisc is a complex combination
of real sign vectors of total mass at most `C`, then `π / 2 ≤ C`. -/
theorem pi_div_two_le_of_forall_exists_sum_norm_le_and_sum_units_smul_eq (C : ℝ)
    (hC : ∀ (n : ℕ) (a : Fin n → ℂ), (∀ i, ‖a i‖ ≤ 1) →
      ∃ w : (Fin n → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ C ∧ ∀ i, ∑ ε, ε i • w ε = a i) :
    π / 2 ≤ C := by
  have hn (n : ℕ) (hn : 0 < n) : 1 ≤ C * (2 / π + 2 * π / n) := by
    obtain ⟨w, hwC, hw⟩ := hC n (fun j ↦ Complex.exp ((2 * π * j / n : ℝ) * Complex.I))
      fun j ↦ by rw [Complex.norm_exp_ofReal_mul_I]
    have h := le_mul_sum_norm_of_sum_units_smul_eq_exp w hw
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h' : (n : ℝ) ≤ C * (2 * n / π + 2 * π) :=
      h.trans (mul_le_mul_of_nonneg_right hwC (by positivity))
    have hfactor : 2 * (n : ℝ) / π + 2 * π = n * (2 / π + 2 * π / n) := by field_simp
    rw [hfactor] at h'
    nlinarith
  have hlim : Tendsto (fun n : ℕ ↦ C * (2 / π + 2 * π / n)) atTop (𝓝 (C * (2 / π + 0))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).const_mul C
  have := ge_of_tendsto hlim (eventually_gt_atTop 0 |>.mono hn)
  rw [add_zero] at this
  rw [div_le_iff₀ two_pos]
  have := Real.pi_pos
  calc π = π * 1 := (mul_one _).symm
    _ ≤ π * (C * (2 / π)) := by gcongr
    _ = C * 2 := by field_simp

/-- **The sharp dilation of the sign-cube hull containing the polydisc.** A constant `C` bounds the
total mass of some representation of every point of every complex polydisc `{a : Fin n → ℂ | ∀ i,
‖a i‖ ≤ 1}` as a complex combination of real sign vectors if and only if `π / 2 ≤ C`. -/
theorem forall_exists_sum_norm_le_and_sum_units_smul_eq_iff (C : ℝ) :
    (∀ (n : ℕ) (a : Fin n → ℂ), (∀ i, ‖a i‖ ≤ 1) →
      ∃ w : (Fin n → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ C ∧ ∀ i, ∑ ε, ε i • w ε = a i) ↔ π / 2 ≤ C := by
  refine ⟨pi_div_two_le_of_forall_exists_sum_norm_le_and_sum_units_smul_eq C, fun hC n a ha ↦ ?_⟩
  obtain ⟨w, hw, hwa⟩ := exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one a ha
  exact ⟨w, hw.trans hC, hwa⟩

end TauCeti
