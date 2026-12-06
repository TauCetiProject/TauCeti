/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Riesz–Thorin constant is sharp

The Riesz–Thorin theorem (`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm`) bounds a linear operator
`T` with `‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` on the intermediate exponents by

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`, where `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`.

This file shows that the constant `M₀ ^ (1 - θ) M₁ ^ θ` cannot be lowered: for every choice of
the endpoint constants `M₀, M₁` and of two distinct pairs of exponents `(p₀, q₀) ≠ (p₁, q₁)` with
`p₀, p₁ ≥ 1` and `q₀, q₁ ≠ 0`, there is an operator satisfying both endpoint bounds whose least
constant from `Lᵖ` to `L^q` is exactly `M₀ ^ (1 - θ) M₁ ^ θ`, at every `0 < θ < 1` simultaneously
(`TauCeti.exists_eLpNorm_le_and_isLeast_rpow_mul_rpow`). The measure spaces only need sets of
every finite measure; additive Haar measures on nontrivial finite-dimensional real normed spaces,
such as Lebesgue measure on `ℝⁿ`, have them
(`TauCeti.exists_eLpNorm_le_and_isLeast_rpow_mul_rpow_of_isAddHaarMeasure`).

By contrast, the constant of the Marcinkiewicz theorem is not sharp, even for the identity
(`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_mul_rpow_one_sub_div_mul_inv`).

The operators are of rank one, `T f = (c ∫_A f) 1_B` for sets `A`, `B` of finite positive measure.
Hölder's inequality on `A`, with equality for `f = 1_A`, shows that the least constant of `T` from
`Lᵖ` to `L^q` is `|c| μ(A) ^ (1 - 1 / p) ν(B) ^ (1 / q)` for `p ≥ 1`. Its logarithm is affine in
`(1 / p, 1 / q)`, so along the interpolation segment it is exactly the geometric mean of its
values at the endpoints, and the three parameters `|c|`, `μ(A)` and `ν(B)` fit any two endpoint
constants as soon as the two pairs of exponents differ.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.4.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} {A : Set α} {B : Set β}

namespace RieszThorinSharpness

/-- The rank-one operator `f ↦ (c ∫_A f) 1_B` on simple functions, for `μ A < ∞`. -/
private noncomputable def rankOne (μ : Measure α) (ν : Measure β) (hA : μ A ≠ ∞) (c : ℂ)
    (hB : MeasurableSet B) : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
  LinearMap.smulRight
    { toFun := fun f => c * ∫ x in A, f x ∂μ
      map_add' := fun f g => by
        have := isFiniteMeasure_restrict.2 hA
        simp only [FunLike.coe_add, Pi.add_apply]
        rw [integral_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure, mul_add]
      map_smul' := fun a f => by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          integral_const_mul]
        ring }
    (AEEqFun.mk (B.indicator fun _ => (1 : ℂ)) (aestronglyMeasurable_const.indicator hB))

private theorem eLpNorm_rankOne (hA : μ A ≠ ∞) (c : ℂ) (hB : MeasurableSet B) (hνB : ν B ≠ 0)
    {q : ℝ≥0∞} (hq : q ≠ 0) (f : SimpleFunc α ℂ) :
    eLpNorm (rankOne μ ν hA c hB f) q ν =
      ‖c‖ₑ * ‖∫ x in A, f x ∂μ‖ₑ * ν B ^ (1 / q.toReal) := by
  rw [rankOne, LinearMap.smulRight_apply, eLpNorm_congr_ae (AEEqFun.coeFn_smul _ _),
    eLpNorm_congr_ae ((AEEqFun.coeFn_mk _ _).const_smul _), eLpNorm_const_smul,
    eLpNorm_indicator_const' hB.nullMeasurableSet hνB hq]
  simp [mul_assoc]

/-- Hölder's inequality on a set of finite measure, against the integral. -/
private theorem enorm_setIntegral_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    ‖∫ x in A, f x ∂μ‖ₑ ≤ μ A ^ (1 - 1 / p.toReal) * eLpNorm f p μ := by
  calc ‖∫ x in A, f x ∂μ‖ₑ ≤ eLpNorm f 1 (μ.restrict A) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm f p (μ.restrict A) * μ.restrict A univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.restrict
    _ ≤ _ := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, mul_comm]
        gcongr
        exact Measure.restrict_le_self

/-- The least constant of the rank-one operator `f ↦ (c ∫_A f) 1_B` from `Lᵖ` to `L^q`, for
`1 ≤ p`, is `|c| μ(A) ^ (1 - 1 / p) ν(B) ^ (1 / q)`: Hölder's inequality on `A` gives the bound,
and `f = 1_A` attains it. -/
private theorem isLeast_rankOne {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hAm : MeasurableSet A)
    (hμA : μ A = a) (hBm : MeasurableSet B) (hνB : ν B = b) (c : ℂ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : q ≠ 0) :
    IsLeast
      {C : ℝ≥0 | ∀ f,
        eLpNorm (rankOne μ ν (A := A) (by simp [hμA]) c hBm f) q ν ≤ C * eLpNorm f p μ}
      (‖c‖₊ * a ^ (1 - 1 / p.toReal) * b ^ (1 / q.toReal)) := by
  have hνB0 : ν B ≠ 0 := by simp [hνB, hb.ne']
  refine ⟨fun f => ?_, fun C hC => ?_⟩
  · rw [eLpNorm_rankOne _ c hBm hνB0 hq, hνB]
    calc ‖c‖ₑ * ‖∫ x in A, f x ∂μ‖ₑ * (b : ℝ≥0∞) ^ (1 / q.toReal)
        ≤ ‖c‖ₑ * (μ A ^ (1 - 1 / p.toReal) * eLpNorm f p μ) * (b : ℝ≥0∞) ^ (1 / q.toReal) := by
          gcongr
          exact enorm_setIntegral_le hp f.aestronglyMeasurable
      _ = _ := by
          simp only [hμA, ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero ha.ne',
            ENNReal.coe_rpow_of_ne_zero hb.ne', eNorm_eq_nnNorm]
          ring
  -- Test the operator on `1_A`.
  have h := hC ((SimpleFunc.const α (1 : ℂ)).restrict A)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- `Function.const α 1` unfolds to `fun _ => 1`, the form of `eLpNorm_indicator_const'`.
  have h1 : ⇑((SimpleFunc.const α (1 : ℂ)).restrict A) = A.indicator fun _ => (1 : ℂ) := by
    rw [SimpleFunc.coe_restrict _ hAm, SimpleFunc.coe_const]
    rfl
  rw [eLpNorm_rankOne _ c hBm hνB0 hq, h1, setIntegral_indicator hAm, inter_self,
    setIntegral_const, eLpNorm_indicator_const' hAm.nullMeasurableSet (by simp [hμA, ha.ne']) hp0,
    hνB] at h
  have hint : ‖μ.real A • (1 : ℂ)‖ₑ = a := by
    rw [Measure.real, hμA, ENNReal.coe_toReal, Complex.real_smul, mul_one, eNorm_eq_nnNorm,
      ENNReal.coe_inj]
    ext
    simp
  rw [hint, hμA, eNorm_one, one_mul] at h
  have hN : ‖c‖₊ * a * b ^ (1 / q.toReal) ≤ C * a ^ (1 / p.toReal) := by
    rw [← ENNReal.coe_le_coe]
    simpa [ENNReal.coe_rpow_of_ne_zero ha.ne', ENNReal.coe_rpow_of_ne_zero hb.ne',
      eNorm_eq_nnNorm] using h
  refine le_of_mul_le_mul_right ?_ (NNReal.rpow_pos ha : 0 < a ^ (1 / p.toReal))
  calc ‖c‖₊ * a ^ (1 - 1 / p.toReal) * b ^ (1 / q.toReal) * a ^ (1 / p.toReal)
      = ‖c‖₊ * (a ^ (1 - 1 / p.toReal) * a ^ (1 / p.toReal)) * b ^ (1 / q.toReal) := by ring
    _ = ‖c‖₊ * a * b ^ (1 / q.toReal) := by
        rw [← NNReal.rpow_add ha.ne', sub_add_cancel, NNReal.rpow_one]
    _ ≤ C * a ^ (1 / p.toReal) := hN

/-- Two distinct exponents `x₀ ≠ x₁` fit `K a ^ xᵢ` to any two positive constants. -/
private theorem exists_mul_rpow_eq {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) {M₀ M₁ : ℝ≥0} (h₀ : M₀ ≠ 0)
    (h₁ : M₁ ≠ 0) : ∃ a K : ℝ≥0, 0 < a ∧ K * a ^ x₀ = M₀ ∧ K * a ^ x₁ = M₁ := by
  set a := (M₀ / M₁) ^ (x₀ - x₁)⁻¹
  have ha : 0 < a := by positivity
  refine ⟨a, M₀ * a ^ (-x₀), ha, ?_, ?_⟩
  · rw [mul_assoc, ← NNReal.rpow_add ha.ne', neg_add_cancel, NNReal.rpow_zero, mul_one]
  · have hx' : (x₀ - x₁)⁻¹ * (-x₀ + x₁) = -1 := by
      field_simp [sub_ne_zero.2 hx]
      ring
    rw [mul_assoc, ← NNReal.rpow_add ha.ne', ← NNReal.rpow_mul, hx', NNReal.rpow_neg_one, inv_div,
      mul_div_cancel₀ _ h₀]

/-- The map `s ↦ 1 / s.toReal` is injective on nonzero exponents. -/
private theorem eq_of_one_div_toReal_eq {s t : ℝ≥0∞} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : 1 / s.toReal = 1 / t.toReal) : s = t := by
  rw [one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv] at h
  exact inv_inj.1 <|
    (ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.2 hs) (ENNReal.inv_ne_top.2 ht)).1 h

/-- For two distinct pairs of exponents, `K a ^ (1 - 1 / pᵢ) b ^ (1 / qᵢ)` fits any two positive
constants `Mᵢ`: `a` moves if `p₀ ≠ p₁`, and `b` otherwise. -/
private theorem exists_mul_rpow_mul_rpow_eq {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) (hpq : p₀ ≠ p₁ ∨ q₀ ≠ q₁) {M₀ M₁ : ℝ≥0} (hM₀ : M₀ ≠ 0)
    (hM₁ : M₁ ≠ 0) :
    ∃ a b K : ℝ≥0, 0 < a ∧ 0 < b ∧
      K * a ^ (1 - 1 / p₀.toReal) * b ^ (1 / q₀.toReal) = M₀ ∧
      K * a ^ (1 - 1 / p₁.toReal) * b ^ (1 / q₁.toReal) = M₁ := by
  by_cases hp : p₀ = p₁
  · have hy : 1 / q₀.toReal ≠ 1 / q₁.toReal := fun h =>
      hpq.resolve_left (not_not.2 hp) (eq_of_one_div_toReal_eq hq₀ hq₁ h)
    obtain ⟨b, K, hb, h₀, h₁⟩ := exists_mul_rpow_eq hy hM₀ hM₁
    exact ⟨1, b, K, one_pos, hb, by simpa using h₀, by simpa [hp] using h₁⟩
  · have hx : 1 - 1 / p₀.toReal ≠ 1 - 1 / p₁.toReal := fun h =>
      hp (eq_of_one_div_toReal_eq hp₀ hp₁ (sub_right_injective h))
    obtain ⟨a, K, ha, h₀, h₁⟩ := exists_mul_rpow_eq hx hM₀ hM₁
    exact ⟨a, 1, K, ha, one_pos, by simpa using h₀, by simpa using h₁⟩

/-- Along the interpolation segment, `K a ^ (1 - 1 / p) b ^ (1 / q)` is the geometric mean of its
values at the endpoints. -/
private theorem mul_rpow_mul_rpow_interpolate {θ : ℝ} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)
    (hq : q.toReal⁻¹ = (1 - θ) * q₀.toReal⁻¹ + θ * q₁.toReal⁻¹) {a b : ℝ≥0} (ha : 0 < a)
    (hb : 0 < b) (K : ℝ≥0) :
    (K * a ^ (1 - 1 / p₀.toReal) * b ^ (1 / q₀.toReal)) ^ (1 - θ) *
        (K * a ^ (1 - 1 / p₁.toReal) * b ^ (1 / q₁.toReal)) ^ θ =
      K * a ^ (1 - 1 / p.toReal) * b ^ (1 / q.toReal) := by
  have e : ∀ z : ℝ≥0, 0 < z → ∀ u v : ℝ,
      (z ^ u) ^ (1 - θ) * (z ^ v) ^ θ = z ^ ((1 - θ) * u + θ * v) := fun z hz u v => by
    rw [← NNReal.rpow_mul, ← NNReal.rpow_mul, ← NNReal.rpow_add hz.ne']
    ring_nf
  have hx : (1 - θ) * (1 - 1 / p₀.toReal) + θ * (1 - 1 / p₁.toReal) = 1 - 1 / p.toReal := by
    simp only [one_div, hp]
    ring
  have hy : (1 - θ) * (1 / q₀.toReal) + θ * (1 / q₁.toReal) = 1 / q.toReal := by
    simp only [one_div, hq]
  calc (K * a ^ (1 - 1 / p₀.toReal) * b ^ (1 / q₀.toReal)) ^ (1 - θ) *
        (K * a ^ (1 - 1 / p₁.toReal) * b ^ (1 / q₁.toReal)) ^ θ
      = (K ^ (1 - θ) * K ^ θ) *
          ((a ^ (1 - 1 / p₀.toReal)) ^ (1 - θ) * (a ^ (1 - 1 / p₁.toReal)) ^ θ) *
          ((b ^ (1 / q₀.toReal)) ^ (1 - θ) * (b ^ (1 / q₁.toReal)) ^ θ) := by
        simp only [NNReal.mul_rpow]
        ring
    _ = K * a ^ (1 - 1 / p.toReal) * b ^ (1 / q.toReal) := by
        rw [e a ha, e b hb, hx, hy, ← NNReal.rpow_add' (by simp), sub_add_cancel,
          NNReal.rpow_one]

end RieszThorinSharpness

open RieszThorinSharpness in
/-- **The Riesz–Thorin constant is sharp.** Let `(α, μ)` and `(β, ν)` have measurable sets of
every finite measure, let `p₀, p₁ ≥ 1` and `q₀, q₁ ≠ 0` with `(p₀, q₀) ≠ (p₁, q₁)`, and let
`M₀, M₁ ≥ 0`. There is a complex-linear map `T` from simple functions on `α` to almost-everywhere
classes on `β` with `‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for which, at every
`0 < θ < 1` and the intermediate exponents `1 / p = (1 - θ) / p₀ + θ / p₁`,
`1 / q = (1 - θ) / q₀ + θ / q₁`, the least constant `C` with `‖T f‖_q ≤ C ‖f‖_p` for all `f` is
`M₀ ^ (1 - θ) M₁ ^ θ`. So the bound of the Riesz–Thorin theorem
`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm` cannot be improved. -/
theorem exists_eLpNorm_le_and_isLeast_rpow_mul_rpow
    (hμ : ∀ a : ℝ≥0, ∃ A, MeasurableSet A ∧ μ A = a)
    (hν : ∀ b : ℝ≥0, ∃ B, MeasurableSet B ∧ ν B = b) {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₁ : 1 ≤ p₁) (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) (hpq : p₀ ≠ p₁ ∨ q₀ ≠ q₁) (M₀ M₁ : ℝ≥0) :
    ∃ T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ),
      (∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ) ∧
      (∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ p q : ℝ≥0∞,
        p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
        q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ →
        IsLeast {C : ℝ≥0 | ∀ f, eLpNorm (T f) q ν ≤ C * eLpNorm f p μ}
          (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  -- If one endpoint constant vanishes, so does the interpolated one, and `T = 0` works.
  by_cases hM : M₀ = 0 ∨ M₁ = 0
  · have h0 : ∀ (r s : ℝ≥0∞) (C : ℝ≥0) (f : SimpleFunc α ℂ),
        eLpNorm ((0 : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)) f) s ν ≤ C * eLpNorm f r μ := by
      intro r s C f
      rw [LinearMap.zero_apply, eLpNorm_congr_ae AEEqFun.coeFn_zero, eLpNorm_zero]
      exact zero_le
    refine ⟨0, h0 _ _ _, h0 _ _ _, fun θ hθ p q _ _ => ⟨h0 _ _ _, fun C _ => ?_⟩⟩
    rcases hM with rfl | rfl
    · rw [NNReal.zero_rpow (by linarith [hθ.2]), zero_mul]
      exact zero_le
    · rw [NNReal.zero_rpow hθ.1.ne', mul_zero]
      exact zero_le
  push Not at hM
  obtain ⟨a, b, K, ha, hb, h₀, h₁⟩ :=
    exists_mul_rpow_mul_rpow_eq hp₀0 hp₁0 hq₀ hq₁ hpq hM.1 hM.2
  obtain ⟨A, hAm, hμA⟩ := hμ a
  obtain ⟨B, hBm, hνB⟩ := hν b
  have hc : ‖((K : ℝ) : ℂ)‖₊ = K := by simp
  have key := fun (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : q ≠ 0) =>
    hc ▸ isLeast_rankOne ha hb hAm hμA hBm hνB ((K : ℝ) : ℂ) hp hq
  refine ⟨rankOne μ ν (A := A) (by simp [hμA]) ((K : ℝ) : ℂ) hBm, fun f => ?_, fun f => ?_,
    fun θ hθ p q hp hq => ?_⟩
  · rw [← h₀]
    exact (key p₀ q₀ hp₀ hq₀).1 f
  · rw [← h₁]
    exact (key p₁ q₁ hp₁ hq₁).1 f
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
  have hq0 : q ≠ 0 := by
    rw [← ENNReal.inv_ne_top, hq]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.2 hq₀), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.2 hq₁)⟩
  rw [← h₀, ← h₁, mul_rpow_mul_rpow_interpolate (inv_toReal_eq_of_inv_eq hp₀0 hp₁0 hθ' hp)
    (inv_toReal_eq_of_inv_eq hq₀ hq₁ hθ' hq) ha hb]
  exact key p q (one_le_of_inv_eq hp₀ hp₁ hθ' hp) hq0

/-- **The Riesz–Thorin constant is sharp on Euclidean spaces.** For additive Haar measures `μ`
and `ν` on nontrivial finite-dimensional real normed spaces, such as Lebesgue measure on `ℝⁿ`,
exponents `p₀, p₁ ≥ 1` and `q₀, q₁ ≠ 0` with `(p₀, q₀) ≠ (p₁, q₁)`, and constants `M₀, M₁ ≥ 0`,
there is a complex-linear map `T` from simple functions to almost-everywhere classes with
`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` whose least constant from `Lᵖ` to `L^q` is
`M₀ ^ (1 - θ) M₁ ^ θ` at every `0 < θ < 1` and the intermediate exponents `p`, `q`. -/
theorem exists_eLpNorm_le_and_isLeast_rpow_mul_rpow_of_isAddHaarMeasure {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0)
    (hpq : p₀ ≠ p₁ ∨ q₀ ≠ q₁) (M₀ M₁ : ℝ≥0) :
    ∃ T : SimpleFunc E ℂ →ₗ[ℂ] (F →ₘ[ν] ℂ),
      (∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ) ∧
      (∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ p q : ℝ≥0∞,
        p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
        q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ →
        IsLeast {C : ℝ≥0 | ∀ f, eLpNorm (T f) q ν ≤ C * eLpNorm f p μ}
          (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  refine exists_eLpNorm_le_and_isLeast_rpow_mul_rpow (fun a => ?_) (fun b => ?_) hp₀ hp₁ hq₀
    hq₁ hpq M₀ M₁
  · obtain ⟨r, -, hr⟩ := μ.exists_nonneg_addHaar_ball_eq (ENNReal.coe_ne_top (r := a))
    exact ⟨_, measurableSet_ball, hr⟩
  · obtain ⟨r, -, hr⟩ := ν.exists_nonneg_addHaar_ball_eq (ENNReal.coe_ne_top (r := b))
    exact ⟨_, measurableSet_ball, hr⟩

end TauCeti
