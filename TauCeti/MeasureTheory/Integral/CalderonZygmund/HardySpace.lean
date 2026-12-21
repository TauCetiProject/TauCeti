/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.SingularIntegral
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType

/-!
# Calderón–Zygmund operators on the atomic Hardy space `H¹_q(X)`

This file proves the `H¹_q(X) → L¹(μ; F)` boundedness of Calderón–Zygmund operators on a
pseudometric measure space `(X, d, μ)` with an `s`-finite doubling measure `μ`, following
Coifman and Weiss (1977). The target `F` is an arbitrary real Banach space, covering both scalar
operators and Hilbert-space-valued kernels.

* `TauCeti.eLpNorm_one_le_of_isHardyAtom_of_hormander`: for `2 ≤ q ≤ ∞`, an `L²`-bounded
  linear operator `T : Lp E 2 μ →L[ℝ] Lp F 2 μ` with an off-support kernel `K` satisfying
  Hörmander's condition with constant `B` maps every `(1, q)`-atom `a` into `L¹(μ; F)` with
  `‖T a‖₁ ≤ D * ‖T‖ + B`. On `closedBall x₀ (2r)` this uses Cauchy–Schwarz, doubling
  (`closedBall x₀ (2r) ⊆ ball x₀ (4r)`), and the `L²` bound; off `closedBall x₀ (2r)` it calls
  `TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander`; for constant atoms when
  `μ(univ) < ∞` it uses Cauchy–Schwarz and derives `1 ≤ D` from doubling on `⋃ n, ball x n`.
* `TauCeti.eLpNorm_one_le_of_calderonZygmund`: combining the uniform bound on atoms with
  `TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`, any operator `T_ext` assumed to satisfy a
  weak-type `(1, 1)` bound and to agree with `T` on `L¹ ∩ L²` satisfies
  `‖T_ext f‖₁ ≤ (D * ‖T‖ + B) * ‖f‖_{H¹_q}` for all `f` with finite atomic `(1, q)`-norm
  (`2 ≤ q ≤ ∞`, including `q = ∞`).

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section CalderonZygmund

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} {D : ℝ≥0} {q : ℝ≥0∞}

omit [OpensMeasurableSpace X] [CompleteSpace E] [CompleteSpace F] in
/-- Near-field `L¹` bound on `closedBall x₀ (2r)` for an `L²`-bounded operator acting on a
ball `(1, 2)`-atom. -/
private theorem setLIntegral_closedBall_two_mul_le_of_isDoubling
    (hD : IsDoubling μ D) (T : Lp E 2 μ →L[ℝ] Lp F 2 μ)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hμB : μ (ball x₀ r) < ∞) {a : X → E} (ha2 : MemLp a 2 μ)
    (hnorm2 : eLpNorm a 2 μ ≤ μ (ball x₀ r) ^ (1 / (2 : ℝ≥0∞).toReal - 1)) :
    ∫⁻ x in closedBall x₀ (2 * r), ‖(T (ha2.toLp a)) x‖ₑ ∂μ ≤ (D : ℝ≥0∞) * ‖T‖ₑ := by
  set B := ball x₀ r
  set B2 := closedBall x₀ (2 * r)
  have hsub : B2 ⊆ ball x₀ (2 ^ 2 * r) := closedBall_subset_ball (by linarith)
  have hμB2_le : μ B2 ≤ (D : ℝ≥0∞) ^ 2 * μ B :=
    (measure_mono hsub).trans (by simpa using hD.measure_ball_two_pow_mul_le x₀ r 2)
  have hTa_meas : AEStronglyMeasurable (T (ha2.toLp a)) μ := Lp.aestronglyMeasurable _
  by_cases hμB0 : μ B = 0
  · have hμB2 : μ B2 = 0 := le_antisymm (hμB2_le.trans (by simp [hμB0])) bot_le
    rw [Measure.restrict_eq_zero.2 hμB2, lintegral_zero_measure]
    exact bot_le
  have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (hTa_meas.restrict (s := B2))
  rw [eLpNorm_one_eq_lintegral_eNorm hTa_meas.restrict, Measure.restrict_apply_univ] at hcs
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at hcs
  have hTa2 : eLpNorm (T (ha2.toLp a)) 2 (μ.restrict B2) ≤ ‖T‖ₑ * eLpNorm a 2 μ := by
    calc eLpNorm (T (ha2.toLp a)) 2 (μ.restrict B2)
        ≤ eLpNorm (T (ha2.toLp a)) 2 μ := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ‖T (ha2.toLp a)‖ₑ := (Lp.eNorm_def _).symm
      _ ≤ ‖T‖ₑ * ‖ha2.toLp a‖ₑ := ContinuousLinearMap.le_opENorm T _
      _ = ‖T‖ₑ * eLpNorm a 2 μ := by rw [Lp.eNorm_def, eLpNorm_congr_ae ha2.coeFn_toLp]
  have ha2_bound : eLpNorm a 2 μ ≤ (μ B) ^ (-(1 / 2 : ℝ)) := by
    have h2 : (1 / (2 : ℝ≥0∞).toReal - 1) = -(1 / 2 : ℝ) := by norm_num
    rwa [h2] at hnorm2
  have hB2_rpow : (μ B2) ^ (1 / 2 : ℝ) ≤ (D : ℝ≥0∞) * (μ B) ^ (1 / 2 : ℝ) := by
    calc (μ B2) ^ (1 / 2 : ℝ)
        ≤ ((D : ℝ≥0∞) ^ 2 * μ B) ^ (1 / 2 : ℝ) := by gcongr
      _ = ((D : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (μ B) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_two]
      _ = (D : ℝ≥0∞) * (μ B) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
  calc ∫⁻ x in B2, ‖(T (ha2.toLp a)) x‖ₑ ∂μ
      ≤ eLpNorm (T (ha2.toLp a)) 2 (μ.restrict B2) * (μ B2) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (‖T‖ₑ * eLpNorm a 2 μ) * ((D : ℝ≥0∞) * (μ B) ^ (1 / 2 : ℝ)) := by gcongr
    _ ≤ (‖T‖ₑ * (μ B) ^ (-(1 / 2 : ℝ))) * ((D : ℝ≥0∞) * (μ B) ^ (1 / 2 : ℝ)) := by gcongr
    _ = ((D : ℝ≥0∞) * ‖T‖ₑ) * ((μ B) ^ (-(1 / 2 : ℝ)) * (μ B) ^ (1 / 2 : ℝ)) := by ring
    _ = (D : ℝ≥0∞) * ‖T‖ₑ := by
        rw [← ENNReal.rpow_add _ _ hμB0 hμB.ne, neg_add_cancel, ENNReal.rpow_zero, mul_one]

omit [OpensMeasurableSpace X] [CompleteSpace E] [CompleteSpace F] in
/-- `L¹` bound for an `L²`-bounded operator acting on a constant atom when `μ univ < ∞`. -/
private theorem eLpNorm_one_le_of_const_atom
    (hD : IsDoubling μ D) (T : Lp E 2 μ →L[ℝ] Lp F 2 μ)
    {a : X → E} (ha2 : MemLp a 2 μ) {c₀ : E} (hμ_fin : μ univ < ∞)
    (hae : a =ᵐ[μ] fun _ ↦ c₀) (hnorm_c : ‖c₀‖ₑ * μ univ ≤ 1) :
    eLpNorm (T (ha2.toLp a)) 1 μ ≤ (D : ℝ≥0∞) * ‖T‖ₑ := by
  by_cases hμ0 : μ univ = 0
  · have hzero : ∀ g : X → ℝ≥0∞, ∫⁻ x, g x ∂μ = 0 := fun g ↦ by
      rw [Measure.measure_univ_eq_zero.1 hμ0, lintegral_zero_measure]
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), hzero]
    exact bot_le
  have hD1 : (1 : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by
    obtain ⟨x⟩ : Nonempty X := by
      by_contra h; rw [not_nonempty_iff] at h; exact hμ0 (by simp [univ_eq_empty_iff.2 h])
    obtain ⟨n, hn0⟩ : ∃ n : ℕ, μ (ball x n) ≠ 0 := by
      by_contra! h0; exact hμ0 (by rw [← iUnion_ball_nat x]; exact measure_iUnion_null h0)
    have hntop : μ (ball x n) ≠ ∞ := ((measure_mono (subset_univ _)).trans_lt hμ_fin).ne
    have hle : (1 : ℝ≥0∞) * μ (ball x n) ≤ (D : ℝ≥0∞) * μ (ball x n) := by
      rw [one_mul]
      exact (measure_mono (ball_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) n]))).trans
        (hD.measure_ball_two_mul_le x n)
    exact (ENNReal.mul_le_mul_iff_left hn0 hntop).1 hle
  have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (Lp.aestronglyMeasurable (T (ha2.toLp a)))
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at hcs
  have ha2_eq : eLpNorm a 2 μ = ‖c₀‖ₑ * (μ univ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae hae, eLpNorm_const' (c := c₀) (by norm_num) (by norm_num)]; norm_num
  have hTa2 : eLpNorm (T (ha2.toLp a)) 2 μ ≤ ‖T‖ₑ * (‖c₀‖ₑ * (μ univ) ^ (1 / 2 : ℝ)) := by
    rw [← Lp.eNorm_def, ← ha2_eq]
    calc ‖T (ha2.toLp a)‖ₑ ≤ ‖T‖ₑ * ‖ha2.toLp a‖ₑ := ContinuousLinearMap.le_opENorm T _
      _ = ‖T‖ₑ * eLpNorm a 2 μ := by rw [Lp.eNorm_def, eLpNorm_congr_ae ha2.coeFn_toLp]
  calc eLpNorm (T (ha2.toLp a)) 1 μ
      ≤ eLpNorm (T (ha2.toLp a)) 2 μ * (μ univ) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (‖T‖ₑ * (‖c₀‖ₑ * (μ univ) ^ (1 / 2 : ℝ))) * (μ univ) ^ (1 / 2 : ℝ) := by gcongr
    _ = ‖T‖ₑ * (‖c₀‖ₑ * ((μ univ) ^ (1 / 2 : ℝ) * (μ univ) ^ (1 / 2 : ℝ))) := by ring
    _ = ‖T‖ₑ * (‖c₀‖ₑ * μ univ) := by rw [← ENNReal.rpow_add _ _ hμ0 hμ_fin.ne]; norm_num
    _ ≤ ‖T‖ₑ * 1 := by gcongr
    _ = 1 * ‖T‖ₑ := by rw [mul_one, one_mul]
    _ ≤ (D : ℝ≥0∞) * ‖T‖ₑ := by gcongr

/-- **Uniform `L¹` bound on `(1, q)`-atoms (`2 ≤ q ≤ ∞`) for a Calderón–Zygmund operator**.

Let `μ` be an `s`-finite doubling measure with constant `D`, `T : Lp E 2 μ →L[ℝ] Lp F 2 μ`
a bounded linear operator, and `K : X → X → E →L[ℝ] F` an off-support kernel satisfying
Hörmander's integral condition with constant `B`. Then for every `2 ≤ q` and every
`(1, q)`-atom `a`, `eLpNorm (T a) 1 μ ≤ D * ‖T‖ₑ + B`.

Notice `F` is an arbitrary real Banach space, so this covers both scalar operators (`F = ℝ, ℂ`)
and Hilbert-space-valued kernels (`F = 𝓗`). -/
theorem eLpNorm_one_le_of_isHardyAtom_of_hormander [SFinite μ]
    (hD : IsDoubling μ D) (hq : 2 ≤ q)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {K : X → X → E →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ),
      (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
        ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    {a : X → E} (ha : IsHardyAtom a q μ) :
    eLpNorm (T ((ha.mono_exponent hq).memLp.toLp a)) 1 μ ≤ (D : ℝ≥0∞) * ‖T‖ₑ + B := by
  have ha2_atom : IsHardyAtom a 2 μ := ha.mono_exponent hq
  have ha2 : MemLp a 2 μ := ha2_atom.memLp
  have h1q : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq
  rcases ha2_atom with @⟨x₀, r, hr, hμB, _, hsupp, hnorm2, hmean⟩ | @⟨c₀, hμ_fin, hae, hnorm_c⟩
  · rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← lintegral_add_compl _ (isClosed_closedBall (x := x₀) (ε := 2 * r)).measurableSet]
    have hsupp_c : ∀ᵐ y ∂μ, y ∉ closedBall x₀ r → a y = 0 :=
      hsupp.mono fun _ hy hnot ↦ hy fun hmem ↦ hnot (ball_subset_closedBall hmem)
    have hsupp_b : ∀ᵐ y ∂μ, y ∉ closedBall x₀ r → (ha2.toLp a) y = 0 := by
      filter_upwards [hsupp_c, ha2.coeFn_toLp] with y hy heq hnot using heq.trans (hy hnot)
    have hrep_a : ∀ᵐ x ∂μ, x ∉ closedBall x₀ r → (T (ha2.toLp a)) x = ∫ y, K x y (a y) ∂μ := by
      filter_upwards [hrep (ha2.toLp a) x₀ r hsupp_b] with x hx hnot
      rw [hx hnot]
      exact integral_congr_ae (ha2.coeFn_toLp.mono fun y hy ↦ congrArg (K x y) hy)
    have hfar : ∫⁻ x in (closedBall x₀ (2 * r))ᶜ, ‖(T (ha2.toLp a)) x‖ₑ ∂μ ≤ B := by
      calc ∫⁻ x in (closedBall x₀ (2 * r))ᶜ, ‖(T (ha2.toLp a)) x‖ₑ ∂μ
          ≤ B * ∫⁻ y, ‖a y‖ₑ ∂μ := setLIntegral_compl_closedBall_enorm_le_of_hormander
            hK hB (ha.integrable h1q) hsupp_c hmean hrep_a
        _ = B * eLpNorm a 1 μ := by
            rw [eLpNorm_one_eq_lintegral_eNorm ha.aestronglyMeasurable]
        _ ≤ B * 1 := by gcongr; exact ha.eLpNorm_one_le_one h1q
        _ = B := mul_one B
    exact add_le_add (setLIntegral_closedBall_two_mul_le_of_isDoubling hD T hr hμB ha2 hnorm2) hfar
  · exact (eLpNorm_one_le_of_const_atom hD T ha2 hμ_fin hae hnorm_c).trans le_self_add

/-- **Coifman–Weiss `H¹_q(X) → L¹(μ; F)` bound** (for `2 ≤ q ≤ ∞`, including `q = ∞`, and
for any real Banach space `F`).

Given an `L²`-bounded operator `T` with a Hörmander kernel `K` on an `s`-finite doubling
space, and an extension `T_ext` assumed to satisfy a weak-type `(1, 1)` bound (`hweak`) and
to agree with `T` on `L¹ ∩ L²` (`hagree`), every `f` with finite atomic `(1, q)`-norm
satisfies `eLpNorm (T_ext f) 1 μ ≤ (D * ‖T‖ₑ + B) * eAtomicNorm f q μ`. -/
theorem eLpNorm_one_le_of_calderonZygmund [SFinite μ]
    (hD : IsDoubling μ D) (hq : 2 ≤ q)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) (T_ext : (X → E) → (X → F))
    {K : X → X → E →L[ℝ] F} (hK : StronglyMeasurable (Function.uncurry K)) {C₁ B : ℝ≥0∞}
    (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T_ext (f + g) =ᵐ[μ] T_ext f + T_ext g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T_ext (c • f) =ᵐ[μ] c • T_ext f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T_ext f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hagree : ∀ (f : X → E) (hf2 : MemLp f 2 μ), Integrable f μ →
      T_ext f =ᵐ[μ] T (hf2.toLp f))
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ),
      (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
        ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    {f : X → E} (hf : eAtomicNorm f q μ ≠ ∞) :
    eLpNorm (T_ext f) 1 μ ≤ ((D : ℝ≥0∞) * ‖T‖ₑ + B) * eAtomicNorm f q μ := by
  have h1q : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq
  refine eLpNorm_one_le_mul_eAtomicNorm_of_weakType h1q hC₁ hadd hsmul hweak ?_ hf
  intro a ha
  have ha2 : MemLp a 2 μ := (ha.mono_exponent hq).memLp
  rw [eLpNorm_congr_ae (hagree a ha2 (ha.integrable h1q))]
  exact eLpNorm_one_le_of_isHardyAtom_of_hormander hD hq T hK hB hrep ha

end CalderonZygmund

end TauCeti
