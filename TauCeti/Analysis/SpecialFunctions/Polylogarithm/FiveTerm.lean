/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BlochWigner
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The five-term relation for the Bloch–Wigner function

The Bloch–Wigner function `D` satisfies the five-term relation exactly, on all of `ℂ`, with no
branch corrections. This is the property that lets `D` descend to a linear map on the pre-Bloch
group, spanned by symbols `[z]` modulo five-term relations, and makes it the regulator of
weight two. We prove three equivalent forms:

* the **cyclic form**: for all `x, y`,
  `D(x) + D(y) + D((1 - x) / (1 - x y)) + D(1 - x y) + D((1 - y) / (1 - x y)) = 0`;
* the **alternating form**: for `x, y ≠ 0`,
  `D(x) - D(y) + D(y / x) - D((1 - x⁻¹) / (1 - y⁻¹)) + D((1 - x) / (1 - y)) = 0`,
  whose left side is the alternating sum of `D` at the cross-ratios of the four-point
  subconfigurations of `∞, 0, 1, x, y`;
* **Abel's form**: for all `x, y`,
  `D(x y / ((1 - x)(1 - y))) = D(y / (1 - x)) + D(x / (1 - y)) - D(x) - D(y)`.

With Lean's convention `a / 0 = 0` the hypotheses are exactly what each statement needs: in the
alternating form at `x = 0` the left side becomes `D(y)`, nonzero off the real axis.

## Main results

* `TauCeti.Polylog.blochWigner_fiveTerm_cyclic`: the cyclic form.
* `TauCeti.Polylog.blochWigner_fiveTerm`: the alternating form.
* `TauCeti.Polylog.blochWigner_abel`: Abel's form.

## Implementation notes

The five arguments `z₁ = x`, `z₂ = (1 - x) / (1 - x y)`, `z₃ = (1 - y) / (1 - x y)`, `z₄ = y`,
`z₅ = 1 - x y` of the cyclic form satisfy `1 - zₙ = zₙ₋₁ zₙ₊₁` (indices mod `5`). Since
`dD = Im ((log |z| / (z - 1) - log |1 - z| / z) dz)` off `{0, 1}`
(`TauCeti.Polylog.hasFDerivAt_blochWigner`), the differentials of the five terms are the
imaginary parts of the forms `log |zₙ| (d zₙ₋₁ / zₙ₋₁ + d zₙ₊₁ / zₙ₊₁) -
(log |zₙ₋₁| + log |zₙ₊₁|) d zₙ / zₙ`, whose sum over `n` cancels. For fixed `y ∉ {0, 1}` the sum
is therefore locally constant in `x` on `ℂ \ {0, 1, y⁻¹}`, which is connected; by continuity of
`D` (`TauCeti.Polylog.continuous_blochWigner`) its value is its value at `x = 0`, namely
`D(y) + D(1 - y) = 0`. The other two forms follow from the cyclic one by the sixfold symmetry
of `D`.

## References

* Don Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics, and
  Geometry II (2007), Part I, §2, p. 9, and §3, (4), p. 11.
* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §4.1, (32) and (34), pp. 59–60.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Polylog

/-- The chain rule for `D ∘ g` with `g` complex differentiable at `x` and `g x ∉ {0, 1}`. -/
private lemma hasFDerivAt_blochWigner_comp {g : ℂ → ℂ} {g' x : ℂ} (hg : HasDerivAt g g' x)
    (h₀ : g x ≠ 0) (h₁ : g x ≠ 1) :
    HasFDerivAt (fun w ↦ blochWigner (g w)) (Complex.imCLM.comp
      (((Real.log ‖g x‖ / (g x - 1) - Real.log ‖1 - g x‖ / g x) * g' : ℂ) •
        ContinuousLinearMap.id ℝ ℂ)) x := by
  refine ((hasFDerivAt_blochWigner h₀ h₁).comp x
    (hg.hasFDerivAt.restrictScalars ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Complex.imCLM_apply]
  ring_nf

/-- The cyclic five-term sum as a function of `x`, for fixed `y`. -/
private noncomputable def cyclicSum (y x : ℂ) : ℝ :=
  blochWigner x + blochWigner y + blochWigner ((1 - x) / (1 - x * y)) +
    blochWigner (1 - x * y) + blochWigner ((1 - y) / (1 - x * y))

/-- The complex coefficient of the differential of the cyclic five-term sum in `x` vanishes:
the terms `log |zₙ| (d zₙ₋₁ / zₙ₋₁ + d zₙ₊₁ / zₙ₊₁) - (log |zₙ₋₁| + log |zₙ₊₁|) d zₙ / zₙ`
cancel in pairs. -/
private lemma cyclicSum_coeff_eq_zero {x y : ℂ} (hy₀ : y ≠ 0) (hy₁ : y ≠ 1) (hx₀ : x ≠ 0)
    (hx₁ : x ≠ 1) (hxy : 1 - x * y ≠ 0) :
    (Real.log ‖x‖ / (x - 1) - Real.log ‖1 - x‖ / x) * 1 +
      (Real.log ‖(1 - x) / (1 - x * y)‖ / ((1 - x) / (1 - x * y) - 1) -
        Real.log ‖1 - (1 - x) / (1 - x * y)‖ / ((1 - x) / (1 - x * y))) *
        ((y - 1) / (1 - x * y) ^ 2) +
      (Real.log ‖1 - x * y‖ / (1 - x * y - 1) - Real.log ‖1 - (1 - x * y)‖ / (1 - x * y)) * -y +
      (Real.log ‖(1 - y) / (1 - x * y)‖ / ((1 - y) / (1 - x * y) - 1) -
        Real.log ‖1 - (1 - y) / (1 - x * y)‖ / ((1 - y) / (1 - x * y))) *
        ((1 - y) * y / (1 - x * y) ^ 2) = 0 := by
  have hx₁' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₁)
  have hy₁' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₁)
  -- The logarithms of the norms of the five arguments and of their complements.
  have ln {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ :=
    by rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  have ld {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : Real.log ‖a / b‖ = Real.log ‖a‖ - Real.log ‖b‖ :=
    by rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  have e₂ : 1 - (1 - x) / (1 - x * y) = x * (1 - y) / (1 - x * y) := by
    rw [one_sub_div hxy]; ring
  have e₃ : 1 - (1 - y) / (1 - x * y) = y * (1 - x) / (1 - x * y) := by
    rw [one_sub_div hxy]; ring
  have f₂ : (1 - x) / (1 - x * y) - 1 = -(x * (1 - y)) / (1 - x * y) := by
    rw [div_sub_one hxy]; ring
  have f₃ : (1 - y) / (1 - x * y) - 1 = -(y * (1 - x)) / (1 - x * y) := by
    rw [div_sub_one hxy]; ring
  rw [e₂, e₃, f₂, f₃, sub_sub_cancel, ld hx₁' hxy, ld hy₁' hxy,
    ld (mul_ne_zero hx₀ hy₁') hxy, ld (mul_ne_zero hy₀ hx₁') hxy, ln hx₀ hy₁', ln hy₀ hx₁',
    ln hx₀ hy₀, show x - 1 = -(1 - x) by ring, show 1 - x * y - 1 = -(x * y) by ring]
  push_cast
  field_simp
  ring

/-- For `y ∉ {0, 1}` the cyclic five-term sum has zero differential in `x` off `{0, 1, y⁻¹}`. -/
private lemma hasFDerivAt_cyclicSum {x y : ℂ} (hy₀ : y ≠ 0) (hy₁ : y ≠ 1) (hx₀ : x ≠ 0)
    (hx₁ : x ≠ 1) (hxy : 1 - x * y ≠ 0) : HasFDerivAt (cyclicSum y) (0 : ℂ →L[ℝ] ℝ) x := by
  have hx₁' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₁)
  have hy₁' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₁)
  -- The complex derivatives of the three nonconstant arguments other than `x`.
  have h₂ : HasDerivAt (fun x ↦ (1 - x) / (1 - x * y)) ((y - 1) / (1 - x * y) ^ 2) x := by
    refine (((hasDerivAt_id' x).const_sub 1).div
      (((hasDerivAt_id' x).mul_const y).const_sub 1) hxy).congr_deriv ?_
    field_simp
    ring
  have h₃ : HasDerivAt (fun x ↦ (1 - y) / (1 - x * y)) ((1 - y) * y / (1 - x * y) ^ 2) x := by
    refine ((hasDerivAt_const x (1 - y)).div
      (((hasDerivAt_id' x).mul_const y).const_sub 1) hxy).congr_deriv ?_
    field_simp
    ring
  have h₅ : HasDerivAt (fun x ↦ 1 - x * y) (-y) x := by
    simpa using ((hasDerivAt_id' x).mul_const y).const_sub 1
  -- None of the five arguments is `0` or `1`.
  have n₂ : (1 - x) / (1 - x * y) ≠ 0 := div_ne_zero hx₁' hxy
  have n₂' : (1 - x) / (1 - x * y) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hxy]
    intro h
    have : x * (y - 1) = 0 := by linear_combination h
    exact (mul_ne_zero hx₀ (sub_ne_zero.mpr hy₁)) this
  have n₃ : (1 - y) / (1 - x * y) ≠ 0 := div_ne_zero hy₁' hxy
  have n₃' : (1 - y) / (1 - x * y) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hxy]
    intro h
    have : y * (x - 1) = 0 := by linear_combination h
    exact (mul_ne_zero hy₀ (sub_ne_zero.mpr hx₁)) this
  have n₅' : 1 - x * y ≠ 1 := fun h ↦ mul_ne_zero hx₀ hy₀ (by linear_combination -h)
  have key := cyclicSum_coeff_eq_zero hy₀ hy₁ hx₀ hx₁ hxy
  have hd := ((((hasFDerivAt_blochWigner_comp (hasDerivAt_id' x) hx₀ hx₁).add
    (hasFDerivAt_const (blochWigner y) x)).add (hasFDerivAt_blochWigner_comp h₂ n₂ n₂')).add
    (hasFDerivAt_blochWigner_comp h₅ hxy n₅')).add (hasFDerivAt_blochWigner_comp h₃ n₃ n₃')
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv := congrArg Complex.im (congrArg (· * v) key)
  simp only [add_mul, zero_mul, Complex.add_im, Complex.zero_im] at hv
  simpa using hv

/-- For `y ∉ {0, 1}` the cyclic five-term sum vanishes at every `x` with `x y ≠ 1`. -/
private lemma cyclicSum_eq_zero {x y : ℂ} (hy₀ : y ≠ 0) (hy₁ : y ≠ 1) (hxy : 1 - x * y ≠ 0) :
    cyclicSum y x = 0 := by
  set B : Set ℂ := {0, 1, y⁻¹}
  have hB : B.Countable := (toFinite B).countable
  have hBc : IsOpen Bᶜ := (toFinite B).isClosed.isOpen_compl
  have hcon : IsPreconnected Bᶜ := (hB.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hd : ∀ w ∈ Bᶜ, HasFDerivAt (cyclicSum y) (0 : ℂ →L[ℝ] ℝ) w := by
    intro w hw
    simp only [B, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
    refine hasFDerivAt_cyclicSum hy₀ hy₁ hw.1 hw.2.1 fun h ↦ hw.2.2 ?_
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  obtain ⟨c, hc⟩ := hBc.exists_is_const_of_fderiv_eq_zero hcon
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) fun w hw ↦ (hd w hw).fderiv
  -- `cyclicSum y` is continuous where `1 - x y ≠ 0`, and `Bᶜ` is dense there.
  have hcont : ContinuousOn (cyclicSum y) {w | 1 - w * y ≠ 0} := by
    intro w hw
    have hw : 1 - w * y ≠ 0 := hw
    refine ContinuousAt.continuousWithinAt ?_
    unfold cyclicSum
    fun_prop (disch := exact hw)
  have hval := Set.EqOn.of_subset_closure (f := cyclicSum y) (g := fun _ ↦ c) hc hcont
    continuousOn_const (fun w hw ↦ ?_) (by rw [(hB.dense_compl ℝ).closure_eq]; exact subset_univ _)
  · have h0 : cyclicSum y 0 = 0 := by simp [cyclicSum]
    rw [hval hxy, ← h0, hval (by simp)]
  · simp only [B, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
    exact fun h ↦ hw.2.2 (eq_inv_of_mul_eq_one_left (by linear_combination -h))

/-- **The five-term relation for the Bloch–Wigner function**, cyclic form: for all `x, y`,
`D(x) + D(y) + D((1 - x) / (1 - x y)) + D(1 - x y) + D((1 - y) / (1 - x y)) = 0`. On the curve
`x y = 1`, where `1 - x y = 0`, the identity reduces to `D(x) + D(x⁻¹) = 0`. -/
theorem blochWigner_fiveTerm_cyclic (x y : ℂ) :
    blochWigner x + blochWigner y + blochWigner ((1 - x) / (1 - x * y)) +
      blochWigner (1 - x * y) + blochWigner ((1 - y) / (1 - x * y)) = 0 := by
  by_cases hxy : x * y = 1
  · obtain rfl := eq_inv_of_mul_eq_one_right hxy
    simp [hxy]
  have hxy' : 1 - x * y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  rcases eq_or_ne y 0 with rfl | hy₀
  · simp
  rcases eq_or_ne y 1 with rfl | hy₁
  · have hx : 1 - x ≠ 0 := by simpa using hxy'
    simp [div_self hx]
  exact cyclicSum_eq_zero hy₀ hy₁ hxy'

/-- **The five-term relation for the Bloch–Wigner function**, alternating form: for `x, y ≠ 0`,
`D(x) - D(y) + D(y / x) - D((1 - x⁻¹) / (1 - y⁻¹)) + D((1 - x) / (1 - y)) = 0`. Its left side is
the alternating sum of `D` at the cross-ratios of the four-point subconfigurations of
`∞, 0, 1, x, y`, two of whose terms are written through `D(1 / z) = -D(z)`. -/
theorem blochWigner_fiveTerm {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    blochWigner x - blochWigner y + blochWigner (y / x) -
      blochWigner ((1 - x⁻¹) / (1 - y⁻¹)) + blochWigner ((1 - x) / (1 - y)) = 0 := by
  rcases eq_or_ne y 1 with rfl | hy₁
  · simp
  have h := blochWigner_fiveTerm_cyclic x (y / x)
  have hy₁' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₁)
  have e : (1 - y / x) / (1 - y) = 1 - (1 - x⁻¹) / (1 - y⁻¹) := by
    field_simp
    ring
  rw [mul_div_cancel₀ _ hx, blochWigner_one_sub, e, blochWigner_one_sub] at h
  linarith

/-- **Abel's five-term relation for the Bloch–Wigner function**: for all `x, y`,
`D(x y / ((1 - x)(1 - y))) = D(y / (1 - x)) + D(x / (1 - y)) - D(x) - D(y)`. -/
theorem blochWigner_abel (x y : ℂ) :
    blochWigner (x * y / ((1 - x) * (1 - y))) =
      blochWigner (y / (1 - x)) + blochWigner (x / (1 - y)) - blochWigner x -
        blochWigner y := by
  rcases eq_or_ne x 1 with rfl | hx₁
  · simp
  rcases eq_or_ne y 1 with rfl | hy₁
  · simp
  have hx₁' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₁)
  have hy₁' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₁)
  have hx₁'' : x - 1 ≠ 0 := sub_ne_zero.mpr hx₁
  have hy₁'' : y - 1 ≠ 0 := sub_ne_zero.mpr hy₁
  rcases eq_or_ne (1 - x - y) 0 with hs | hs
  · -- On the line `x + y = 1` every term but `D(x) + D(y) = D(x) + D(1 - x) = 0` is `D(1)`.
    obtain rfl : y = 1 - x := by linear_combination -hs
    have hx₀ : x ≠ 0 := by rintro rfl; simp at hy₁
    rw [sub_sub_cancel, div_self hx₁', div_self hx₀, mul_comm x (1 - x),
      div_self (mul_ne_zero hx₁' hx₀)]
    simp
  -- Apply the cyclic form at `x / (x - 1)` and `y / (y - 1)`.
  have h := blochWigner_fiveTerm_cyclic (x / (x - 1)) (y / (y - 1))
  have hs' : 1 - y - x ≠ 0 := by rwa [sub_right_comm]
  have e : 1 - x / (x - 1) * (y / (y - 1)) = (1 - x - y) / ((x - 1) * (y - 1)) := by
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hx₁'' hy₁'')]
    ring
  have e₁ : (1 - x / (x - 1)) / (1 - x / (x - 1) * (y / (y - 1))) = (1 - x / (1 - y))⁻¹ := by
    rw [e]
    field_simp
    ring
  have e₂ : (1 - y / (y - 1)) / (1 - x / (x - 1) * (y / (y - 1))) = (1 - y / (1 - x))⁻¹ := by
    rw [e]
    field_simp
    ring
  have e₃ : 1 - x / (x - 1) * (y / (y - 1)) = 1 - x * y / ((1 - x) * (1 - y)) := by
    rw [e]
    field_simp
    ring
  rw [e₁, e₂, e₃, blochWigner_inv_one_sub, blochWigner_inv_one_sub, blochWigner_one_sub,
    blochWigner_div_sub_one, blochWigner_div_sub_one] at h
  linarith

end TauCeti.Polylog
