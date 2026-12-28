/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.WeightCrossing
import TauCeti.LinearAlgebra.TotallyReal.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The operator `∂s + i ∂t - λ(s)` on complex functions with real boundary values

Let `λ` be a continuous function of `s` with limits `α` at `-∞` and `β` at `∞`. This file studies
`∂s + i ∂t - λ(s)` from the complex-valued `W^{1,2}` functions on the strip `ℝ × [0, 1]` with real
boundary values to `L²`, `TauCeti.StripSobolev.realLineOperator`. It is the case `V = ℂ`,
`L₀ = L₁ = ℝ` of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.WeightCrossing`. The eigenvalues
of `i ∂t` on paths with real endpoints are the multiples of `π`, so the operator is

* onto with a one-dimensional kernel for `α ∈ (0, π)` and `β ∈ (-π, 0)`;
* an isomorphism for `α, β ∈ (0, π)`, in either order.

If `w' = λ` and `exp w` is square integrable, the kernel contains `(s, t) ↦ exp (w s)`.

A holomorphic function on the strip which grows like `exp (α s)` at `-∞` and like `exp (β s)` at `∞`
is compared to a smooth weight. The exponent is `TauCeti.StripSobolev.cornerExponent α β`, and
`TauCeti.StripSobolev.cornerWeight α β` is a smooth function at bounded distance from it whose
derivative `TauCeti.StripSobolev.cornerRate α β` runs from `α` to `β`.

## Main definitions

* `TauCeti.StripSobolev.realLineOperator`: the operator `∂s + i ∂t - λ(s)`.
* `TauCeti.StripSobolev.cornerExponent`, `TauCeti.StripSobolev.cornerWeight`,
  `TauCeti.StripSobolev.cornerRate`: the exponent, its smoothing and the derivative of that.

## Main results

* `TauCeti.StripSobolev.surjective_realLineOperator`,
  `TauCeti.StripSobolev.finrank_ker_realLineOperator`: one eigenvalue is crossed.
* `TauCeti.StripSobolev.bijective_realLineOperator`: no eigenvalue is crossed.
* `TauCeti.StripSobolev.exists_realLineOperator_eq_zero`: the element `exp w` of the kernel.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §§4 and 7.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

local notation "Jℂ" => AlmostComplexStructure.ofComplexModule ℂ

local notation "ℓ" => Submodule.span ℝ {(1 : ℂ)}

/-- The operator `∂s + i ∂t - λ(s)` from complex-valued `W^{1,2}` functions on the strip
`ℝ × [0, 1]` with real boundary values to `L²`. It is meaningful for `λ` measurable and bounded:
otherwise its coefficients need not be essentially bounded, and it is `0` by the convention of
`TauCeti.jetOperator`. -/
def realLineOperator (lam : ℝ → ℝ) : H1 ℓ ℓ →L[ℝ] Lp ℂ 2 stripMeasure :=
  (jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
    (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap)
    (-lam z.1 • ContinuousLinearMap.id ℝ ℂ)).comp (H1 ℓ ℓ).subtypeL

/-- `realLineOperator λ` is the first-order operator with the coefficients of
`∂s + i ∂t - λ(s)`. -/
theorem realLineOperator_def (lam : ℝ → ℝ) : realLineOperator lam =
    (jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
      (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap)
      (-lam z.1 • ContinuousLinearMap.id ℝ ℂ)).comp (H1 ℓ ℓ).subtypeL := (rfl)

/-- The real line in `ℂ` is Lagrangian. -/
private theorem isLagrangian_span_one : stdComplexSymplecticForm.IsLagrangian ℓ :=
  isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one (finrank_span_singleton one_ne_zero)

/-- The real line and its rotation by an angle outside `πℤ` are transverse. -/
private theorem disjoint_span_one_map_rotation {c : ℝ} (hc : sin c ≠ 0) :
    Disjoint ℓ ((ℓ).map ((Jℂ).rotation (cos c, sin c) : ℂ →ₗ[ℝ] ℂ)) := by
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨y, hy, rfl⟩
  have hy' := Complex.mem_span_one_iff.1 hy
  have hx' := Complex.mem_span_one_iff.1 hx
  have hre : y.re = 0 := by simpa [hy', hc, ← Complex.ofReal_sin] using hx'
  simp [Complex.ext_iff (z := y) (w := 0) |>.2 ⟨hre, hy'⟩]

/-- Between a limit in `(-π, 0)` and one in `(0, π)`, only `c = 0` contributes to the kernel. -/
private theorem finsum_finrank_span_one_inf_map_rotation {a b : ℝ} (ha : a ∈ Ioo (-π) 0)
    (hb : b ∈ Ioo 0 π) :
    ∑ᶠ c ∈ Ioo a b,
      (finrank ℝ ↥(ℓ ⊓ (ℓ).map ((Jℂ).rotation (cos c, sin c) : ℂ →ₗ[ℝ] ℂ)) : ℤ) = 1 := by
  rw [finsum_mem_inter_support_eq' _ _ {0} fun c hc ↦ ?_, finsum_mem_singleton]
  · have h : (ℓ).map ((Jℂ).rotation (cos 0, sin 0) : ℂ →ₗ[ℝ] ℂ) = ℓ := by
      have hid : ((Jℂ).rotation (cos 0, sin 0) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id :=
        LinearMap.ext fun v ↦ by simp
      rw [hid, Submodule.map_id]
    rw [h, inf_idem, finrank_span_singleton one_ne_zero, Nat.cast_one]
  · refine ⟨fun hcab ↦ by_contra fun h0 ↦ hc ?_, fun h ↦ h ▸ ⟨ha.2, hb.1⟩⟩
    have hs : sin c ≠ 0 := fun h ↦ h0 <|
      (sin_eq_zero_iff_of_lt_of_lt (ha.1.trans hcab.1) (hcab.2.trans hb.2)).1 h
    beta_reduce
    rw [(disjoint_span_one_map_rotation hs).eq_bot, finrank_bot, Nat.cast_zero]

section Limits

variable {lam : ℝ → ℝ} {α β : ℝ} (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 α))
  (htop : Tendsto lam atTop (𝓝 β))
include hlam hbot htop

/-- For `λ` with limits `α` at `-∞` and `β ≤ α` at `∞`, neither of them a multiple of `π`, the
operator `∂s + i ∂t - λ(s)` is onto. -/
theorem surjective_realLineOperator (hα : sin α ≠ 0) (hβ : sin β ≠ 0) (hle : β ≤ α) :
    Surjective (realLineOperator lam) :=
  surjective_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hbot htop (disjoint_span_one_map_rotation hα)
    (disjoint_span_one_map_rotation hβ) hle

/-- For `λ` with limits `α ∈ (0, π)` at `-∞` and `β ∈ (-π, 0)` at `∞`, the kernel of
`∂s + i ∂t - λ(s)` has dimension one. -/
theorem finrank_ker_realLineOperator (hα : α ∈ Ioo 0 π) (hβ : β ∈ Ioo (-π) 0) :
    finrank ℝ (realLineOperator lam).ker = 1 := by
  have h := finrank_ker_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL_eq_finsum
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hbot htop
    (disjoint_span_one_map_rotation (sin_pos_of_mem_Ioo hα).ne')
    (disjoint_span_one_map_rotation (sin_neg_of_neg_of_neg_pi_lt hβ.2 hβ.1).ne)
    (hβ.2.trans hα.1).le
  exact_mod_cast h.trans (finsum_finrank_span_one_inf_map_rotation hβ hα)

/-- For `λ` with limits `α, β ∈ (0, π)` at `-∞` and `∞`, in either order, the operator
`∂s + i ∂t - λ(s)` is an isomorphism. -/
theorem bijective_realLineOperator (hα : α ∈ Ioo 0 π) (hβ : β ∈ Ioo 0 π) :
    Bijective (realLineOperator lam) :=
  bijective_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hbot htop fun _ hc ↦ disjoint_span_one_map_rotation
      (sin_pos_of_mem_Ioo (ordConnected_Ioo.uIcc_subset hα hβ hc)).ne'

end Limits

/-- For `w' = λ` with `λ` continuous and bounded and `exp w` square integrable, `(s, t) ↦ exp (w s)`
is in the kernel of `∂s + i ∂t - λ(s)`. -/
theorem exists_realLineOperator_eq_zero {lam w : ℝ → ℝ} {K : ℝ} (hlam : Continuous lam)
    (hK : ∀ s, ‖lam s‖ ≤ K) (hw : ∀ s, HasDerivAt w (lam s) s)
    (hw2 : MemLp (fun s ↦ rexp (w s)) 2) :
    ∃ x, realLineOperator lam x = 0 ∧
      valueL ℓ ℓ 2 x =ᵐ[stripMeasure] fun z ↦ (rexp (w z.1) : ℂ) := by
  obtain ⟨x, hx, hxv⟩ := exists_jetOperator_firstOrderJetCoeff_neg_smul_eq_zero
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hK hw hw2
    (Submodule.mem_span_singleton_self 1) (Submodule.mem_span_singleton_self 1)
  exact ⟨x, hx, hxv.trans (.of_forall fun z ↦ by simp)⟩

/-! ### Weights with different exponential rates at the two ends -/

variable {α β : ℝ}

/-- The exponent which is `α s` for `s ≤ 0` and `β s` for `s ≥ 0`. -/
def cornerExponent (α β s : ℝ) : ℝ := α * min s 0 + β * max s 0

/-- On the negative half-line the exponent is `α s`. -/
theorem cornerExponent_of_nonpos {s : ℝ} (hs : s ≤ 0) : cornerExponent α β s = α * s := by
  simp [cornerExponent, hs]

/-- On the positive half-line the exponent is `β s`. -/
theorem cornerExponent_of_nonneg {s : ℝ} (hs : 0 ≤ s) : cornerExponent α β s = β * s := by
  simp [cornerExponent, hs]

/-- For `β ≤ α` the exponent is the smaller of `α s` and `β s`. -/
theorem cornerExponent_eq_min (h : β ≤ α) (s : ℝ) :
    cornerExponent α β s = min (α * s) (β * s) := by
  rcases le_total s 0 with hs | hs
  · rw [cornerExponent_of_nonpos hs, min_eq_left (mul_le_mul_of_nonpos_right h hs)]
  · rw [cornerExponent_of_nonneg hs, min_eq_right (mul_le_mul_of_nonneg_right h hs)]

/-- The exponent in terms of `|s|`. -/
theorem cornerExponent_eq_add_abs (α β s : ℝ) :
    cornerExponent α β s = (α + β) / 2 * s + (β - α) / 2 * |s| := by
  rcases le_total s 0 with hs | hs
  · rw [cornerExponent_of_nonpos hs, abs_of_nonpos hs]
    ring
  · rw [cornerExponent_of_nonneg hs, abs_of_nonneg hs]
    ring

/-- The exponent is continuous. -/
@[fun_prop]
theorem continuous_cornerExponent : Continuous (cornerExponent α β) := by
  unfold cornerExponent
  fun_prop

/-- The exponent is Lipschitz with constant `|α| + |β|`. -/
theorem abs_cornerExponent_sub_le (α β a b : ℝ) :
    |cornerExponent α β a - cornerExponent α β b| ≤ (|α| + |β|) * |a - b| := by
  have h : cornerExponent α β a - cornerExponent α β b =
      α * (min a 0 - min b 0) + β * (max a 0 - max b 0) := by
    unfold cornerExponent
    ring
  rw [h, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  · simpa using abs_min_sub_min_le_max a 0 b 0
  · exact abs_max_sub_max_le_abs a b 0

/-- A smooth function at bounded distance from `cornerExponent α β`. -/
def cornerWeight (α β s : ℝ) : ℝ := (α + β) / 2 * s + (β - α) / 2 * log (cosh s)

/-- The derivative of `cornerWeight α β`, which runs from `α` to `β`. -/
def cornerRate (α β s : ℝ) : ℝ := (α + β) / 2 + (β - α) / 2 * tanh s

/-- The weight is smooth. -/
theorem contDiff_cornerWeight {n : WithTop ℕ∞} : ContDiff ℝ n (cornerWeight α β) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (contDiff_cosh.log fun s ↦ (cosh_pos s).ne'))

/-- `cornerRate α β` is the derivative of `cornerWeight α β`. -/
theorem hasDerivAt_cornerWeight (s : ℝ) :
    HasDerivAt (cornerWeight α β) (cornerRate α β s) s := by
  have h := ((hasDerivAt_id s).const_mul ((α + β) / 2)).add
    ((hasDerivAt_log_cosh s).const_mul ((β - α) / 2))
  rwa [mul_one] at h

/-- The derivative of the weight is continuous. -/
theorem continuous_cornerRate : Continuous (cornerRate α β) :=
  continuous_const.add (continuous_const.mul continuous_tanh)

/-- The derivative of the weight tends to `α` at `-∞`. -/
theorem tendsto_cornerRate_atBot : Tendsto (cornerRate α β) atBot (𝓝 α) := by
  have h := (tendsto_tanh_atBot.const_mul ((β - α) / 2)).const_add ((α + β) / 2)
  rwa [show (α + β) / 2 + (β - α) / 2 * -1 = α by ring] at h

/-- The derivative of the weight tends to `β` at `∞`. -/
theorem tendsto_cornerRate_atTop : Tendsto (cornerRate α β) atTop (𝓝 β) := by
  have h := (tendsto_tanh_atTop.const_mul ((β - α) / 2)).const_add ((α + β) / 2)
  rwa [show (α + β) / 2 + (β - α) / 2 * 1 = β by ring] at h

/-- The derivative of the weight is bounded. -/
theorem exists_forall_norm_cornerRate_le (α β : ℝ) : ∃ K, ∀ s, ‖cornerRate α β s‖ ≤ K :=
  continuous_cornerRate.exists_forall_norm_le_of_tendsto tendsto_cornerRate_atBot
    tendsto_cornerRate_atTop

/-- The weight is at distance at most `|β - α| / 2 * log 2` from the exponent. -/
theorem abs_cornerWeight_sub_cornerExponent_le (α β s : ℝ) :
    |cornerWeight α β s - cornerExponent α β s| ≤ |β - α| / 2 * log 2 := by
  have h : cornerWeight α β s - cornerExponent α β s =
      (β - α) / 2 * (log (cosh s) - |s|) := by
    rw [cornerExponent_eq_add_abs, cornerWeight]
    ring
  rw [h, abs_mul, abs_div, abs_two]
  gcongr
  exact abs_le.2 ⟨by linarith [abs_sub_log_two_le_log_cosh s],
    by linarith [log_cosh_le_abs s, log_nonneg one_le_two]⟩

/-- For `α > 0 > β` the exponential of the weight decays at both ends, so it is square
integrable. -/
theorem memLp_exp_cornerWeight (hα : 0 < α) (hβ : β < 0) :
    MemLp (fun s ↦ rexp (cornerWeight α β s)) 2 := by
  refine ((memLp_exp_neg_mul_abs (lt_min hα (neg_pos.2 hβ)) 2 two_ne_zero).const_mul
    (rexp (|β - α| / 2 * log 2))).of_le
    (contDiff_cornerWeight (n := 0)).continuous.rexp.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le,
    norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
  have hle : cornerExponent α β s ≤ -(min α (-β) * |s|) := by
    rcases le_total s 0 with hs | hs
    · rw [cornerExponent_of_nonpos hs, abs_of_nonpos hs, mul_neg, neg_neg]
      exact mul_le_mul_of_nonpos_right (min_le_left _ _) hs
    · rw [cornerExponent_of_nonneg hs, abs_of_nonneg hs]
      linarith [mul_le_mul_of_nonneg_right (min_le_right α (-β)) hs]
  linarith [(abs_le.1 (abs_cornerWeight_sub_cornerExponent_le α β s)).2]

end TauCeti.StripSobolev
