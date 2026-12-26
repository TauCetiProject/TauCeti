/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# The Robin form on an interval

For `L > 0` and real `μ, ν` this file defines the bounded symmetric bilinear form

`q(u, w) = ∫₀ᴸ u' w' + μ u(0) w(0) - ν u(L) w(L)`

on `H¹(0, L)`, the weak form of `-u''` with the Robin conditions `u'(0) = μ u(0)` and
`u'(L) = ν u(L)`. Both conditions prescribe the derivative in the direction of increasing `x`, not
the outward normal derivative, which is why the two boundary terms have opposite signs.

No sign is imposed on `μ` and `ν`, so `q` need not be nonnegative. The trace inequality
`TauCeti.W1p.intervalRepresentativeL_sq_le` absorbs the boundary terms into half of the gradient
term, at the price of a multiple of `‖u‖²`; hence `q(u, w) + c ⟪u, w⟫` is coercive on `H¹(0, L)`
for some `c`. Since `H¹(0, L)` is compactly and densely included in `L²(0, L)`, the form and the
inclusion are a compact form pair, and the spectral theory of `TauCeti.CompactFormPair` applies.

## Main declarations

* `TauCeti.robinForm`, `TauCeti.robinForm_apply`, `TauCeti.robinForm_comm`: the form, its values
  and its symmetry.
* `TauCeti.exists_isCoercive_shiftedForm_robinForm`: coercivity after a shift.
* `TauCeti.robinFormPair`, `TauCeti.mem_formEigenspace_robinFormPair_iff`: the compact form pair of
  the Robin form, and its variational eigenspaces.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Section 8.4 (boundary value problems on an interval and their weak forms).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {L : ℝ}

/-- The form `⟪g, g'⟫ + μ z₁ z₁' - ν z₂ z₂'` on triples of a gradient and two boundary values. -/
private def boundaryForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ ν : ℝ) :
    H × ℝ × ℝ →L[ℝ] H × ℝ × ℝ →L[ℝ] ℝ :=
  let z₁ : H × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ H (ℝ × ℝ))
  let z₂ : H × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ H (ℝ × ℝ))
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  I.bilinearComp (.fst ℝ H (ℝ × ℝ)) (.fst ℝ H (ℝ × ℝ)) +
    μ • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp z₁ z₁ -
    ν • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp z₂ z₂

private theorem boundaryForm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ ν : ℝ) (p q : H × ℝ × ℝ) : boundaryForm H μ ν p q =
      ⟪p.1, q.1⟫_ℝ + μ * (p.2.1 * q.2.1) - ν * (p.2.2 * q.2.2) := by
  have h (x y : H) : (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) x y = ⟪x, y⟫_ℝ := innerSL_apply_apply ℝ x y
  simp [boundaryForm, h]

/-- The Robin form `q(u, w) = ∫₀ᴸ u' w' + μ u(0) w(0) - ν u(L) w(L)` on `H¹(0, L)`, the weak form of
`-u''` with the conditions `u'(0) = μ u(0)` and `u'(L) = ν u(L)`. See `robinForm_apply`. -/
def robinForm (hL : 0 < L) (μ ν : ℝ) :
    W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 →L[ℝ] W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  let D := (W1p.gradient (mu := volume) (Omega := ⟨Ioo 0 L, isOpen_Ioo⟩) (p := 2)).prod
    (W1p.intervalTraceL hL)
  (boundaryForm _ μ ν).bilinearComp D D

/-- The values of the Robin form; the two components of the trace `W1p.intervalTraceL` are the
values at `0` and at `L`. -/
-- Rewrite before simplification of the open-set coercion inside the Sobolev carrier.
@[simp↓]
theorem robinForm_apply (hL : 0 < L) (μ ν : ℝ) (u v : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    robinForm hL μ ν u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
      μ * ((W1p.intervalTraceL hL u).1 * (W1p.intervalTraceL hL v).1) -
      ν * ((W1p.intervalTraceL hL u).2 * (W1p.intervalTraceL hL v).2) := by
  rw [robinForm, ContinuousLinearMap.bilinearComp_apply, boundaryForm_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]

/-- The Robin form is symmetric. -/
theorem robinForm_comm (hL : 0 < L) (μ ν : ℝ) (u v : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    robinForm hL μ ν u v = robinForm hL μ ν v u := by
  rw [robinForm_apply, robinForm_apply, real_inner_comm]
  ring

/-- **Coercivity of the shifted Robin form.** For all real `μ, ν` there is a `c` such that
`q(u, w) + c ⟪u, w⟫`, with the inner product of `L²(0, L)`, is coercive on `H¹(0, L)`. -/
theorem exists_isCoercive_shiftedForm_robinForm (hL : 0 < L) (μ ν : ℝ) :
    ∃ c : ℝ, IsCoercive (shiftedForm
      (W1p.value (mu := volume) (Omega := ⟨Ioo 0 L, isOpen_Ioo⟩) (p := 2))
      (robinForm hL μ ν) c) := by
  -- Both boundary terms are bounded by the trace inequality with `(|μ| + |ν|) ε ≤ 1 / 2`.
  set M := |μ| + |ν|
  have : 0 ≤ M := by positivity
  set ε := (2 * (M + 1))⁻¹
  have hε : 0 < ε := by positivity
  have hMε : M * ε ≤ 1 / 2 := by
    simp only [ε]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  set K := L⁻¹ + ε⁻¹
  refine ⟨1 / 2 + M * K, 1 / 2, by norm_num, fun u ↦ ?_⟩
  have h0 := W1p.intervalRepresentativeL_sq_le hL u hε ⟨0, left_mem_Icc.2 hL.le⟩
  have h1 := W1p.intervalRepresentativeL_sq_le hL u hε ⟨L, right_mem_Icc.2 hL.le⟩
  rw [sub_zero] at h0 h1
  set D := K * ‖W1p.value u‖ ^ 2 + ε * ‖W1p.gradient u‖ ^ 2
  have hμ : -(|μ| * D) ≤ μ * (W1p.intervalTraceL hL u).1 ^ 2 := by
    rw [W1p.intervalTraceL_apply]
    have := mul_le_mul_of_nonneg_left h0 (abs_nonneg μ)
    have := mul_le_mul_of_nonneg_right (neg_abs_le μ) (sq_nonneg
      (W1p.intervalRepresentativeL hL u ⟨0, left_mem_Icc.2 hL.le⟩))
    dsimp only
    linarith
  have hν : -(|ν| * D) ≤ -(ν * (W1p.intervalTraceL hL u).2 ^ 2) := by
    rw [W1p.intervalTraceL_apply]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg ν)
    have := mul_le_mul_of_nonneg_right (le_abs_self ν) (sq_nonneg
      (W1p.intervalRepresentativeL hL u ⟨L, right_mem_Icc.2 hL.le⟩))
    dsimp only
    linarith
  have hg := mul_le_mul_of_nonneg_right hMε (sq_nonneg ‖W1p.gradient u‖)
  have hnorm := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  rw [shiftedForm_apply, RCLike.ofReal_real_eq_id, id, robinForm_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have hMD : M * D = M * K * ‖W1p.value u‖ ^ 2 + M * ε * ‖W1p.gradient u‖ ^ 2 := by ring
  have hMD' : M * D = |μ| * D + |ν| * D := by ring
  linarith [hμ, hν, hg, hnorm, hMD, hMD']

/-- The **compact form pair of the Robin problem**: the inclusion `H¹(0, L) → L²(0, L)` with the
Robin form. -/
def robinFormPair (hL : 0 < L) (μ ν : ℝ) :
    CompactFormPair ℝ (W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
      (Lp ℝ 2 (volume.restrict ((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))) where
  inclusion := W1p.value
  injective := W1p.value_injective
  denseRange := W1p0.denseRange_valueL_two.mono <| by
    rintro _ ⟨w, rfl⟩
    exact ⟨w, (W1p0.valueL_apply w).symm⟩
  isCompactOperator := W1p.isCompactOperator_value_Ioo 0 L
  form := robinForm hL μ ν
  hermitian u v := by rw [star_trivial, robinForm_comm]
  exists_shifted_coercive := by
    obtain ⟨c, κ, hκ, h⟩ := exists_isCoercive_shiftedForm_robinForm hL μ ν
    refine ⟨κ, hκ, c, fun u ↦ ?_⟩
    have := h u
    rwa [shiftedForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← sq] at this

@[simp]
theorem robinFormPair_inclusion (hL : 0 < L) (μ ν : ℝ) :
    (robinFormPair hL μ ν).inclusion = W1p.value :=
  (rfl)

@[simp]
theorem robinFormPair_form (hL : 0 < L) (μ ν : ℝ) :
    (robinFormPair hL μ ν).form = robinForm hL μ ν :=
  (rfl)

/-- The variational eigenspace of the Robin form pair at `lam` consists of the solutions of the weak
Robin eigenvalue problem `q(U, w) = lam ⟪U, w⟫` for every `w ∈ H¹(0, L)`. -/
theorem mem_formEigenspace_robinFormPair_iff {hL : 0 < L} {μ ν lam : ℝ}
    {U : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2} :
    U ∈ (robinFormPair hL μ ν).formEigenspace lam ↔
      ∀ w, robinForm hL μ ν U w = lam * ⟪W1p.value U, W1p.value w⟫_ℝ := by
  simp only [CompactFormPair.mem_formEigenspace, robinFormPair_form, robinFormPair_inclusion,
    RCLike.ofReal_real_eq_id, id]

end TauCeti
