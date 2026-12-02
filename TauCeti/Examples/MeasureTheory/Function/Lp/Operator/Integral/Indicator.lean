/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Indicator
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Examples: Schur's test for indicator kernels on the line

These examples pin the constants of Schur's test for integral operators with operator-valued
kernels on `Lᵖ(ℝ)`, `1 ≤ p ≤ ∞` (`TauCeti.integralOperatorLp`,
`TauCeti.norm_integralOperatorLp_le`):
if the operator-norm row integrals of the kernel are at most `A` and its column integrals at most
`B`, the operator has norm at most `A ^ (1 - 1/p) B ^ (1/p)`. Each kernel below is an indicator
kernel `1_s(x) 1_t(y) L`, for which this bound is the norm
(`TauCeti.norm_integralOperatorLp_curry_indicator_prod`).

* **A scalar kernel.** `K(x, y) = 2` on `[0, 1]²` has row and column bounds `2`. It sends `1_[0,1]`,
  of norm `1`, to `2 · 1_[0,1]`, of norm `2`, and has norm `2` on every `Lᵖ`. For `p = 2` the
  scalar Schur estimate `∫ (∫ k(x, y) g(y) dy)² dx ≤ A^(p-1) B ∫ g^p` of
  `TauCeti.lintegral_rpow_lintegral_mul_le` for the input `g = 1_[0,1]` reads `4 ≤ 2 · 2 · 1 = 4`.
* **A matrix kernel.** On `ℂ²`, `K(x, y) = diag(2, 3)` on `[0, 1]²` has operator-norm row and
  column bounds `3`, not the entry `2`. It sends `1_[0,1] (0, 1)`, of norm `1`, to
  `1_[0,1] (0, 3)`, of norm `3`, and has norm `3` on every `Lᵖ`.
* **The zero kernel** gives the zero operator on every `Lᵖ`, for any row and column bounds,
  including `A = 0` at `p = 1`.
* **A row bound alone does not suffice.** `K(x, y) = 1` on `[0, 2] × [0, 1]` has row integrals at
  most `1` and column integrals at most `2`. It sends `1_[0,1]`, of norm `1`, to `1_[0,2]`, and
  has norm `2 ^ (1/p)`: `2`, `√2` and `1` on `L¹`, `L²` and `L∞`. So for `p < ∞` its norm
  exceeds the row bound `1`.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.Examples.SchurTest

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem volume_Icc_zero_one' : volume (Icc (0 : ℝ) 1) = 1 := by
  simp [Real.volume_Icc]

private theorem volume_real_Icc_zero_one : volume.real (Icc (0 : ℝ) 1) = 1 := by
  simp [Real.volume_real_Icc]

private theorem volume_real_Icc_zero_two : volume.real (Icc (0 : ℝ) 2) = 2 := by
  simp [Real.volume_real_Icc]

/-! ### The scalar kernel `2` on the unit square -/

section Scalar

private theorem norm_two_smul_id : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 2 := by
  rw [norm_smul, ContinuousLinearMap.norm_id]
  norm_num

/-- The row integrals of the kernel `2 · 1_[0,1](x) 1_[0,1](y)` are at most `2`. -/
theorem ae_lintegral_enorm_two_left_le :
    ∀ᵐ x ∂volume, ∫⁻ y, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ ((2 : ℝ≥0) : ℝ≥0∞) :=
  ae_lintegral_enorm_curry_indicator_prod_left_le measurableSet_Icc <| by
    simp [← ofReal_norm, norm_two_smul_id]

/-- The column integrals of the kernel `2 · 1_[0,1](x) 1_[0,1](y)` are at most `2`. -/
theorem ae_lintegral_enorm_two_right_le :
    ∀ᵐ y ∂volume, ∫⁻ x, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ ((2 : ℝ≥0) : ℝ≥0∞) :=
  ae_lintegral_enorm_curry_indicator_prod_right_le measurableSet_Icc <| by
    simp [← ofReal_norm, norm_two_smul_id]

variable {hK : AEStronglyMeasurable (uncurry (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))) (volume.prod volume)}
  {A B : ℝ≥0}
  {hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ A}
  {hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ B}

/-- The kernel `2 · 1_[0,1](x) 1_[0,1](y)` sends `1_[0,1]` to `2 · 1_[0,1]`. -/
theorem integralOperatorLp_two_indicatorConstLp_one :
    integralOperatorLp (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
        fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) p hK hA hB
        (indicatorConstLp (s := Icc (0 : ℝ) 1) p measurableSet_Icc (by simp) (1 : ℝ)) =
      indicatorConstLp (s := Icc (0 : ℝ) 1) p measurableSet_Icc (by simp) (2 : ℝ) := by
  rw [integralOperatorLp_curry_indicator_prod_indicatorConstLp measurableSet_Icc
    measurableSet_Icc (by simp) (by simp)]
  simp

/-- The kernel `2 · 1_[0,1](x) 1_[0,1](y)` has norm `2` on every `Lᵖ`, the bound of Schur's
test for the row and column bounds `2`. -/
theorem norm_integralOperatorLp_two :
    ‖integralOperatorLp (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) p hK hA hB‖ = 2 := by
  rw [norm_integralOperatorLp_curry_indicator_prod measurableSet_Icc measurableSet_Icc
    (by simp) (by simp), norm_two_smul_id,
    volume_real_Icc_zero_one]
  simp

/-- The hypotheses of `TauCeti.integralOperatorLp` hold for this kernel with `A = B = 2`. -/
example : ‖integralOperatorLp (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) 2
    (aestronglyMeasurable_uncurry_curry_indicator_prod measurableSet_Icc measurableSet_Icc _)
    ae_lintegral_enorm_two_left_le ae_lintegral_enorm_two_right_le‖ = 2 :=
  norm_integralOperatorLp_two

end Scalar

/-- **The scalar Schur estimate at `p = 2`.** For the kernel `k = 2 · 1_[0,1](x) 1_[0,1](y)`,
with row and column bounds `2`, and the input `g = 1_[0,1]`, both sides of
`∫ (∫ k(x, y) g(y) dy)² dx ≤ 2 ^ (2 - 1) · 2 · ∫ g²` of `TauCeti.lintegral_rpow_lintegral_mul_le`
equal `4`. -/
theorem lintegral_rpow_lintegral_two_mul_indicator :
    ∫⁻ x, (∫⁻ y, (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ 2) (x, y) *
        (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) y) ^ (2 : ℝ) = 4 ∧
      (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) * 2 *
        ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) y ^ (2 : ℝ) = 4 := by
  have hrow (x : ℝ) : ∫⁻ y, (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ 2) (x, y) *
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) y = (Icc (0 : ℝ) 1).indicator (fun _ ↦ 2) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      calc ∫⁻ y, (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ 2) (x, y) *
            (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) y
          = ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun _ ↦ 2) y := lintegral_congr fun y ↦ by
            by_cases hy : y ∈ Icc (0 : ℝ) 1
            · rw [indicator_of_mem (mk_mem_prod hx hy), indicator_of_mem hy, indicator_of_mem hy,
                mul_one]
            · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
        _ = 2 := by
          rw [lintegral_indicator_const measurableSet_Icc, volume_Icc_zero_one', mul_one]
    · rw [indicator_of_notMem hx]
      refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
      rw [indicator_of_notMem (show (x, y) ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from fun h ↦ hx h.1),
        zero_mul]
  have hsq (x : ℝ) : (Icc (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ≥0∞)) x ^ (2 : ℝ) =
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ 4) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
    norm_num
  have hone (y : ℝ) : (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ^ (2 : ℝ) =
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) y := by
    by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [hy]
  simp_rw [hrow, hsq, hone]
  rw [lintegral_indicator_const measurableSet_Icc, lintegral_indicator_const measurableSet_Icc,
    volume_Icc_zero_one']
  norm_num

/-! ### The matrix kernel `diag(2, 3)` on the unit square -/

section Matrix

/-- The diagonal matrix `diag(2, 3)` acting on `ℂ²`, here `Fin 2 → ℂ` with the sup norm. -/
def diagTwoThree : (Fin 2 → ℂ) →L[ℂ] Fin 2 → ℂ :=
  ContinuousLinearMap.pi fun i ↦ (![2, 3] i : ℂ) • ContinuousLinearMap.proj i

@[simp]
theorem diagTwoThree_apply (v : Fin 2 → ℂ) : diagTwoThree v = ![2 * v 0, 3 * v 1] := by
  ext i
  fin_cases i <;> simp [diagTwoThree]

/-- `diag(2, 3)` has operator norm `3`, the larger of its entries. -/
theorem norm_diagTwoThree : ‖diagTwoThree‖ = 3 := by
  refine le_antisymm (diagTwoThree.opNorm_le_bound (by norm_num) fun v ↦ ?_) ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hv0 := norm_le_pi_norm v 0
    have hv1 := norm_le_pi_norm v 1
    have hv := norm_nonneg v
    fin_cases i <;> simp <;> linarith
  · have h := diagTwoThree.le_opNorm (Pi.single 1 1)
    have h3 : diagTwoThree (Pi.single 1 1) = Pi.single 1 3 := by
      ext i
      fin_cases i <;> simp
    rwa [h3, Pi.norm_single, Pi.norm_single, norm_one, mul_one, Complex.norm_ofNat] at h

/-- The operator-norm row integrals of the kernel `diag(2, 3) · 1_[0,1](x) 1_[0,1](y)` are at
most `3`. -/
theorem ae_lintegral_enorm_diagTwoThree_left_le :
    ∀ᵐ x ∂volume, ∫⁻ y, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ diagTwoThree) x y‖ₑ ≤ ((3 : ℝ≥0) : ℝ≥0∞) :=
  ae_lintegral_enorm_curry_indicator_prod_left_le measurableSet_Icc <| by
    simp [← ofReal_norm, norm_diagTwoThree]

/-- The operator-norm column integrals of the kernel `diag(2, 3) · 1_[0,1](x) 1_[0,1](y)` are
at most `3`. -/
theorem ae_lintegral_enorm_diagTwoThree_right_le :
    ∀ᵐ y ∂volume, ∫⁻ x, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ diagTwoThree) x y‖ₑ ≤ ((3 : ℝ≥0) : ℝ≥0∞) :=
  ae_lintegral_enorm_curry_indicator_prod_right_le measurableSet_Icc <| by
    simp [← ofReal_norm, norm_diagTwoThree]

variable {hK : AEStronglyMeasurable (uncurry (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ diagTwoThree))) (volume.prod volume)}
  {A B : ℝ≥0}
  {hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ diagTwoThree) x y‖ₑ ≤ A}
  {hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ diagTwoThree) x y‖ₑ ≤ B}

/-- The kernel `diag(2, 3) · 1_[0,1](x) 1_[0,1](y)` sends `1_[0,1] (0, 1)` to `1_[0,1] (0, 3)`. -/
theorem integralOperatorLp_diagTwoThree_indicatorConstLp :
    integralOperatorLp (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
        fun _ ↦ diagTwoThree)) p hK hA hB
        (indicatorConstLp (s := Icc (0 : ℝ) 1) p measurableSet_Icc (by simp) ![0, 1]) =
      indicatorConstLp (s := Icc (0 : ℝ) 1) p measurableSet_Icc (by simp) ![0, 3] := by
  rw [integralOperatorLp_curry_indicator_prod_indicatorConstLp measurableSet_Icc
    measurableSet_Icc (by simp) (by simp)]
  simp

/-- The kernel `diag(2, 3) · 1_[0,1](x) 1_[0,1](y)` has norm `3` on every `Lᵖ`: Schur's test
takes the operator norm of the matrix, not one of its entries. -/
theorem norm_integralOperatorLp_diagTwoThree :
    ‖integralOperatorLp (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ diagTwoThree)) p hK hA hB‖ = 3 := by
  rw [norm_integralOperatorLp_curry_indicator_prod measurableSet_Icc measurableSet_Icc
    (by simp) (by simp), norm_diagTwoThree, volume_real_Icc_zero_one]
  simp

/-- The hypotheses of `TauCeti.integralOperatorLp` hold for this kernel with `A = B = 3`. -/
example : ‖integralOperatorLp (curry ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ diagTwoThree)) 1
    (aestronglyMeasurable_uncurry_curry_indicator_prod measurableSet_Icc measurableSet_Icc _)
    ae_lintegral_enorm_diagTwoThree_left_le ae_lintegral_enorm_diagTwoThree_right_le‖ = 3 :=
  norm_integralOperatorLp_diagTwoThree

end Matrix

/-! ### The zero kernel -/

/-- The zero kernel admits the row and column bounds `0`. -/
theorem ae_lintegral_enorm_zero_le :
    ∀ᵐ _ ∂(volume : Measure ℝ), ∫⁻ _ : ℝ, ‖(0 : ℝ →L[ℝ] ℝ)‖ₑ ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
  simp [← ofReal_norm]

/-- The zero kernel gives the zero operator on every `Lᵖ`, whatever its row and column bounds; in
particular for `A = 0` at `p = 1`, where the bound `A ^ (1 - 1/p) B ^ (1/p)` is `B`. -/
theorem integralOperatorLp_zero {hK : AEStronglyMeasurable (uncurry fun _ _ : ℝ ↦
      (0 : ℝ →L[ℝ] ℝ)) (volume.prod volume)} {A B : ℝ≥0}
    {hA : ∀ᵐ _ ∂(volume : Measure ℝ), ∫⁻ _ : ℝ, ‖(0 : ℝ →L[ℝ] ℝ)‖ₑ ≤ A}
    {hB : ∀ᵐ _ ∂(volume : Measure ℝ), ∫⁻ _ : ℝ, ‖(0 : ℝ →L[ℝ] ℝ)‖ₑ ≤ B} :
    integralOperatorLp (fun _ _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) p hK hA hB = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ integralOperatorLp_eq_iff.2 ?_
  filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure ℝ)] with x hx
  rw [zero_apply, hx]
  simp

/-- The zero kernel, with the bounds `A = B = 0`, gives the zero operator on `L¹`. -/
example : integralOperatorLp (fun _ _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) 1
    (aestronglyMeasurable_const (b := (0 : ℝ →L[ℝ] ℝ))) ae_lintegral_enorm_zero_le
    ae_lintegral_enorm_zero_le = 0 :=
  integralOperatorLp_zero

/-! ### A row bound alone does not bound the operator -/

section Row

/-- The row integrals of the kernel `1_[0,2](x) 1_[0,1](y)` are at most `1`. -/
theorem ae_lintegral_enorm_rect_left_le :
    ∀ᵐ x ∂volume, ∫⁻ y, ‖curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
  ae_lintegral_enorm_curry_indicator_prod_left_le measurableSet_Icc <| by
    simp [← ofReal_norm]

/-- The column integrals of the kernel `1_[0,2](x) 1_[0,1](y)` are at most `2`. -/
theorem ae_lintegral_enorm_rect_right_le :
    ∀ᵐ y ∂volume, ∫⁻ x, ‖curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ ((2 : ℝ≥0) : ℝ≥0∞) :=
  ae_lintegral_enorm_curry_indicator_prod_right_le measurableSet_Icc <| by
    simp [← ofReal_norm]

variable {hK : AEStronglyMeasurable (uncurry (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ ContinuousLinearMap.id ℝ ℝ))) (volume.prod volume)}
  {A B : ℝ≥0}
  {hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ A}
  {hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ ContinuousLinearMap.id ℝ ℝ) x y‖ₑ ≤ B}

/-- The kernel `1_[0,2](x) 1_[0,1](y)` sends `1_[0,1]` to `1_[0,2]`. -/
theorem integralOperatorLp_rect_indicatorConstLp :
    integralOperatorLp (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
        fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) p hK hA hB
        (indicatorConstLp (s := Icc (0 : ℝ) 1) p measurableSet_Icc (by simp) (1 : ℝ)) =
      indicatorConstLp (s := Icc (0 : ℝ) 2) p measurableSet_Icc (by simp) (1 : ℝ) := by
  rw [integralOperatorLp_curry_indicator_prod_indicatorConstLp measurableSet_Icc
    measurableSet_Icc (by simp) (by simp)]
  simp

/-- The kernel `1_[0,2](x) 1_[0,1](y)` has norm `2 ^ (1/p)` on `Lᵖ`, the bound of Schur's test
for the row bound `1` and the column bound `2`. -/
theorem norm_integralOperatorLp_rect :
    ‖integralOperatorLp (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) p hK hA hB‖ = 2 ^ p.toReal⁻¹ := by
  rw [norm_integralOperatorLp_curry_indicator_prod measurableSet_Icc measurableSet_Icc
    (by simp) (by simp), ContinuousLinearMap.norm_id, volume_real_Icc_zero_one,
    volume_real_Icc_zero_two]
  simp

/-- On `L¹` the kernel `1_[0,2](x) 1_[0,1](y)` has norm `2`. -/
theorem norm_integralOperatorLp_rect_one :
    ‖integralOperatorLp (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) 1 hK hA hB‖ = 2 := by
  rw [norm_integralOperatorLp_rect]
  simp

/-- On `L²` the kernel `1_[0,2](x) 1_[0,1](y)` has norm `√2`. -/
theorem norm_integralOperatorLp_rect_two :
    ‖integralOperatorLp (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) 2 hK hA hB‖ = √2 := by
  rw [norm_integralOperatorLp_rect, Real.sqrt_eq_rpow]
  norm_num

/-- On `L∞` the kernel `1_[0,2](x) 1_[0,1](y)` has norm `1`, its row bound. -/
theorem norm_integralOperatorLp_rect_top :
    ‖integralOperatorLp (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) ∞ hK hA hB‖ = 1 := by
  rw [norm_integralOperatorLp_rect]
  simp

/-- **A row bound alone does not suffice.** For `p < ∞` the kernel `1_[0,2](x) 1_[0,1](y)`, whose
row integrals are at most `1` (`ae_lintegral_enorm_rect_left_le`), has norm greater than `1` on
`Lᵖ`. -/
theorem one_lt_norm_integralOperatorLp_rect (hp : p ≠ ∞) :
    1 < ‖integralOperatorLp (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) p hK hA hB‖ := by
  rw [norm_integralOperatorLp_rect]
  exact Real.one_lt_rpow (by norm_num)
    (inv_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp))

/-- The hypotheses of `TauCeti.integralOperatorLp` hold for this kernel with `A = 1`, `B = 2`. -/
example : ‖integralOperatorLp (curry ((Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1).indicator
    fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) 2
    (aestronglyMeasurable_uncurry_curry_indicator_prod measurableSet_Icc measurableSet_Icc _)
    ae_lintegral_enorm_rect_left_le ae_lintegral_enorm_rect_right_le‖ = √2 :=
  norm_integralOperatorLp_rect_two

end Row

end TauCeti.Examples.SchurTest
