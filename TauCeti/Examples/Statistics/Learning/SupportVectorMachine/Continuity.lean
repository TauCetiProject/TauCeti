/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Polynomial
import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# Examples: how the kernel support vector machine moves with its sample

The kernel support vector machine without offset, `TauCeti.svm`, depends continuously on the
sample points when the labels are held fixed: for `λ > 0` and samples `S`, `S'` of size `n` with
the same labels, the machines `h_S = svm H λ S` and `h_S' = svm H λ S'` satisfy the Hölder bound

`λ √λ ‖h_S - h_S'‖² ≤ n⁻¹ ∑ᵢ ‖K(·, xᵢ) - K(·, x'ᵢ)‖`.

This file computes both sides exactly on small samples for the linear kernel `K(x, y) = xy` on
`ℝ`, whose reproducing-kernel Hilbert space consists of the functions `x ↦ w x`; every kernel
section is a multiple of `e = K(·, 1)`, `‖e‖ = 1` and `‖K(·, x) - K(·, x')‖ = |x - x'|`. Each
machine is identified by a maximizer of the dual objective `TauCeti.kernelDual` on the box
`[0, C]ⁿ`, `C = (2λn)⁻¹`, through `TauCeti.isMaxOn_kernelDual_iff`.

* `S = ((3, true))` and `S' = ((-3, true))`, for `0 < λ ≤ 9/2`: the machines are `e/3` and
  `-e/3` (the functions `x/3` and `-x/3`); the left side is `(4/9) λ √λ`, the right side `6`, and
  the bound holds. At `λ = 1/4` the left side is `1/18`.
* `S = ((1, true), (-1, false))` and `S' = ((2, true), (-1, false))`: for `0 < λ ≤ 1/4` both
  machines are `e`, and at `λ = 1` both are `e/2`; the left side is `0` and the right side `1/2`.
* The labels must agree: `S = ((1, true))` and `S' = ((1, false))` have the same points, so the
  right side is `0`, but for `0 < λ ≤ 1/2` the machines are `e` and `-e`, and the left side is
  `4 λ √λ > 0`.

The last section instantiates these computations in the Kolmogorov space
`Matrix.PosSemidef.KolmogorovSpace` of the linear kernel `TauCeti.polynomialKernel 0 1` on `ℝ`,
which shows that the kernel hypothesis can be met.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, Prop. 14.4, p. 338, for the stability of the machine in its sample.
-/

public section

open Set

namespace TauCeti.Examples.KernelSVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Certifying the machine -/

section Certificate

variable {X ι : Type*} [Fintype ι] [RKHS ℝ H X ℝ]

/-- For `λ > 0`, a point `α` of the box `[0, (2λn)⁻¹]ⁿ` whose margins satisfy complementary
slackness has the machine as its kernel expansion. -/
private theorem svm_eq_kernelExpansion_of_margins (S : ι → X × Bool) {lam : ℝ} (hlam : 0 < lam)
    (α : ι → ℝ) (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
    (hs : ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
      (α i < (2 * lam * Fintype.card ι)⁻¹ →
        1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1)) :
    svm H lam S = kernelExpansion H S α := by
  rw [kernelExpansion_def]
  exact (((isMaxOn_kernelDual_iff lam hlam S).2 α hα).2
    ((isMaxOn_kernelDual_iff_of_mem_Icc S hα).2 hs)).1

end Certificate

/-! ### The linear kernel on `ℝ` -/

section Linear

variable [RKHS ℝ H ℝ ℝ]

/-- For the linear kernel `K(x, y) = xy` on `ℝ`, every kernel section is a multiple of `K(·, 1)`:
`K(·, x) = x • K(·, 1)`. -/
private theorem kerFun_eq_smul_kerFun_one (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) (x : ℝ) :
    RKHS.kerFun H x 1 = x • RKHS.kerFun H 1 1 := by
  ext z
  simp [RKHS.coe_smul, RKHS.kerFun_apply, hK, mul_comm]

/-- For the linear kernel on `ℝ`, the section `K(·, 1)` has norm `1`. -/
private theorem norm_kerFun_one (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) :
    ‖RKHS.kerFun H (1 : ℝ) 1‖ = 1 := by
  have h := RKHS.kernel_self_one_eq_norm_sq (H := H) (1 : ℝ)
  simp only [hK, one_mul, RCLike.ofReal_real_eq_id, id_eq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm

/-- For the linear kernel on `ℝ`, the distance between two kernel sections is the distance
between their centres: `‖K(·, x) - K(·, x')‖ = |x - x'|`. -/
private theorem norm_kerFun_sub_kerFun_eq_abs (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y)
    (x x' : ℝ) : ‖RKHS.kerFun H x 1 - RKHS.kerFun H x' 1‖ = |x - x'| := by
  rw [kerFun_eq_smul_kerFun_one hK x, kerFun_eq_smul_kerFun_one hK x', ← sub_smul, norm_smul,
    norm_kerFun_one hK, mul_one, Real.norm_eq_abs]

/-- For the linear kernel on `ℝ`, the kernel expansion of a dual point `α` is the multiple
`(∑ⱼ αⱼ yⱼ xⱼ) • K(·, 1)`, the function `z ↦ (∑ⱼ αⱼ yⱼ xⱼ) z`. -/
private theorem kernelExpansion_eq_smul_kerFun_one (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y)
    {ι : Type*} [Fintype ι] (S : ι → ℝ × Bool) (α : ι → ℝ) :
    kernelExpansion H S α = (∑ j, α j * labelSign (S j).2 * (S j).1) • RKHS.kerFun H 1 1 := by
  rw [kernelExpansion_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kerFun_eq_smul_kerFun_one hK (S j).1, smul_smul]

/-! #### Two samples of one point with the same label -/

/-- For the linear kernel on `ℝ` and `0 < λ ≤ 9/2`, the machine trained on the point `3`
labelled `true` is `K(·, 1)/3`, the function `x ↦ x/3`. -/
theorem svm_three_true (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) {lam : ℝ} (hlam : 0 < lam)
    (hlam' : lam ≤ 9 / 2) :
    svm H lam ![((3 : ℝ), true)] = (1 / 3 : ℝ) • RKHS.kerFun H 1 1 := by
  have hC : (1 / 9 : ℝ) ≤ (2 * lam * 1)⁻¹ := by
    rw [mul_one, le_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  rw [svm_eq_kernelExpansion_of_margins ![((3 : ℝ), true)] hlam ![1 / 9]
    ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; simpa using hC⟩
    fun i ↦ by fin_cases i; norm_num [kernelExpansion_apply, hK, labelSign_true],
    kernelExpansion_eq_smul_kerFun_one hK]
  norm_num [labelSign_true]

/-- For the linear kernel on `ℝ` and `0 < λ ≤ 9/2`, the machine trained on the point `-3`
labelled `true` is `-K(·, 1)/3`, the function `x ↦ -x/3`. -/
theorem svm_neg_three_true (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) {lam : ℝ}
    (hlam : 0 < lam) (hlam' : lam ≤ 9 / 2) :
    svm H lam ![((-3 : ℝ), true)] = (-1 / 3 : ℝ) • RKHS.kerFun H 1 1 := by
  have hC : (1 / 9 : ℝ) ≤ (2 * lam * 1)⁻¹ := by
    rw [mul_one, le_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  rw [svm_eq_kernelExpansion_of_margins ![((-3 : ℝ), true)] hlam ![1 / 9]
    ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; simpa using hC⟩
    fun i ↦ by fin_cases i; norm_num [kernelExpansion_apply, hK, labelSign_true],
    kernelExpansion_eq_smul_kerFun_one hK]
  norm_num [labelSign_true]

/-- For the linear kernel on `ℝ` and `0 < λ ≤ 9/2`, the samples `((3, true))` and `((-3, true))`
give `λ √λ ‖h_S - h_S'‖² = (4/9) λ √λ`, while the average distance of their kernel sections is
`6`; the first is at most the second. -/
theorem mul_sqrt_mul_norm_svm_sub_sq_three_neg_three
    (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) {lam : ℝ}
    (hlam : 0 < lam) (hlam' : lam ≤ 9 / 2) :
    lam * √lam * ‖svm H lam ![((3 : ℝ), true)] - svm H lam ![((-3 : ℝ), true)]‖ ^ 2 =
        4 / 9 * (lam * √lam) ∧
      (∑ i, ‖RKHS.kerFun H (![((3 : ℝ), true)] i).1 1 -
          RKHS.kerFun H (![((-3 : ℝ), true)] i).1 1‖) / Fintype.card (Fin 1) = 6 ∧
      4 / 9 * (lam * √lam) ≤ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [svm_three_true hK hlam hlam', svm_neg_three_true hK hlam hlam', ← sub_smul, norm_smul,
      norm_kerFun_one hK]
    norm_num
    ring
  · simp [norm_kerFun_sub_kerFun_eq_abs hK]
    norm_num
  · have hs : √lam ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    nlinarith [Real.sqrt_nonneg lam]

/-- At `λ = 1/4` the left side of the Hölder bound for the samples `((3, true))` and
`((-3, true))` is `1/18`. -/
theorem mul_sqrt_mul_norm_svm_sub_sq_three_neg_three_one_div_four
    (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) :
    1 / 4 * √(1 / 4) *
        ‖svm H (1 / 4) ![((3 : ℝ), true)] - svm H (1 / 4) ![((-3 : ℝ), true)]‖ ^ 2 = 1 / 18 := by
  rw [(mul_sqrt_mul_norm_svm_sub_sq_three_neg_three hK (by norm_num) (by norm_num)).1,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! #### Two samples of two points that have the same machine -/

/-- The sample of the points `1` and `-1`, labelled `true` and `false`. -/
abbrev pairOne : Fin 2 → ℝ × Bool := ![(1, true), (-1, false)]

/-- The sample of the points `2` and `-1`, labelled `true` and `false`. -/
abbrev pairTwo : Fin 2 → ℝ × Bool := ![(2, true), (-1, false)]

/-- For the linear kernel on `ℝ` and `0 < λ ≤ 1/4`, the machines trained on `pairOne` and on
`pairTwo` are both `K(·, 1)`, the identity function. -/
theorem svm_pairOne_eq_svm_pairTwo (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) {lam : ℝ}
    (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) :
    svm H lam pairOne = RKHS.kerFun H 1 1 ∧ svm H lam pairTwo = RKHS.kerFun H 1 1 := by
  have hC : (1 : ℝ) ≤ (2 * lam * 2)⁻¹ := by
    rw [le_inv_comm₀ one_pos (by positivity)]
    linarith
  constructor
  · rw [svm_eq_kernelExpansion_of_margins pairOne hlam ![1 / 2, 1 / 2]
      ⟨fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> simpa using (show (1 / 2 : ℝ) ≤ 1 by norm_num).trans hC⟩
      fun i ↦ by
        fin_cases i <;> norm_num [kernelExpansion_apply, hK, labelSign_true, labelSign_false],
      kernelExpansion_eq_smul_kerFun_one hK]
    norm_num [labelSign_true, labelSign_false]
  · rw [svm_eq_kernelExpansion_of_margins pairTwo hlam ![0, 1]
      ⟨fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by
          fin_cases i
          · simpa using hlam.le
          · simpa using hC⟩
      fun i ↦ by
        fin_cases i <;> norm_num [kernelExpansion_apply, hK, labelSign_true, labelSign_false],
      kernelExpansion_eq_smul_kerFun_one hK]
    norm_num [labelSign_true, labelSign_false]

/-- For the linear kernel on `ℝ` and `λ = 1`, the machines trained on `pairOne` and on `pairTwo`
are both `K(·, 1)/2`, the function `x ↦ x/2`. -/
theorem svm_pairOne_eq_svm_pairTwo_one (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) :
    svm H 1 pairOne = (1 / 2 : ℝ) • RKHS.kerFun H 1 1 ∧
      svm H 1 pairTwo = (1 / 2 : ℝ) • RKHS.kerFun H 1 1 := by
  constructor
  · rw [svm_eq_kernelExpansion_of_margins pairOne one_pos ![1 / 4, 1 / 4]
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
      fun i ↦ by
        fin_cases i <;> norm_num [kernelExpansion_apply, hK, labelSign_true, labelSign_false],
      kernelExpansion_eq_smul_kerFun_one hK]
    norm_num [labelSign_true, labelSign_false]
  · rw [svm_eq_kernelExpansion_of_margins pairTwo one_pos ![1 / 8, 1 / 4]
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
      fun i ↦ by
        fin_cases i <;> norm_num [kernelExpansion_apply, hK, labelSign_true, labelSign_false],
      kernelExpansion_eq_smul_kerFun_one hK]
    norm_num [labelSign_true, labelSign_false]

/-- For the linear kernel on `ℝ`, the average distance of the kernel sections of `pairOne` and
`pairTwo` is `1/2`, while for `0 < λ ≤ 1/4` and for `λ = 1` their machines agree, so the left
side of the Hölder bound is `0`. -/
theorem mul_sqrt_mul_norm_svm_sub_sq_pairOne_pairTwo
    (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) {lam : ℝ}
    (hlam : 0 < lam ∧ lam ≤ 1 / 4 ∨ lam = 1) :
    lam * √lam * ‖svm H lam pairOne - svm H lam pairTwo‖ ^ 2 = 0 ∧
      (∑ i, ‖RKHS.kerFun H (pairOne i).1 1 - RKHS.kerFun H (pairTwo i).1 1‖) /
        Fintype.card (Fin 2) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · have h : svm H lam pairOne = svm H lam pairTwo := by
      rcases hlam with ⟨h0, h1⟩ | rfl
      · obtain ⟨e1, e2⟩ := svm_pairOne_eq_svm_pairTwo hK h0 h1
        rw [e1, e2]
      · obtain ⟨e1, e2⟩ := svm_pairOne_eq_svm_pairTwo_one hK
        rw [e1, e2]
    simp [h]
  · simp [Fin.sum_univ_two, norm_kerFun_sub_kerFun_eq_abs hK]
    norm_num

/-! #### The labels must agree -/

/-- For the linear kernel on `ℝ` and `0 < λ ≤ 1/2`, the machine trained on the point `1`
labelled `true` is `K(·, 1)`, and the machine trained on the same point labelled `false` is
`-K(·, 1)`. -/
theorem svm_one_true_and_svm_one_false (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) {lam : ℝ}
    (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2) :
    svm H lam ![((1 : ℝ), true)] = RKHS.kerFun H 1 1 ∧
      svm H lam ![((1 : ℝ), false)] = -RKHS.kerFun H 1 1 := by
  have hC : (1 : ℝ) ≤ (2 * lam * 1)⁻¹ := by
    rw [mul_one, le_inv_comm₀ one_pos (by positivity)]
    linarith
  constructor
  · rw [svm_eq_kernelExpansion_of_margins ![((1 : ℝ), true)] hlam ![1]
      ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; simpa using hC⟩
      fun i ↦ by fin_cases i; norm_num [kernelExpansion_apply, hK, labelSign_true],
      kernelExpansion_eq_smul_kerFun_one hK]
    norm_num [labelSign_true]
  · rw [svm_eq_kernelExpansion_of_margins ![((1 : ℝ), false)] hlam ![1]
      ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; simpa using hC⟩
      fun i ↦ by fin_cases i; norm_num [kernelExpansion_apply, hK, labelSign_false],
      kernelExpansion_eq_smul_kerFun_one hK]
    norm_num [labelSign_false]

/-- **The labels must agree.** For the linear kernel on `ℝ` and `0 < λ ≤ 1/2`, the samples
`((1, true))` and `((1, false))` have the same point, so the average distance of their kernel
sections is `0`, but `λ √λ ‖h_S - h_S'‖² = 4 λ √λ > 0`: the Hölder bound fails for samples whose
labels differ. -/
theorem not_mul_sqrt_mul_norm_svm_sub_sq_le_one_true_one_false
    (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) {lam : ℝ}
    (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2) :
    lam * √lam * ‖svm H lam ![((1 : ℝ), true)] - svm H lam ![((1 : ℝ), false)]‖ ^ 2 =
        4 * (lam * √lam) ∧
      (∑ i, ‖RKHS.kerFun H (![((1 : ℝ), true)] i).1 1 -
          RKHS.kerFun H (![((1 : ℝ), false)] i).1 1‖) / Fintype.card (Fin 1) = 0 ∧
      ¬ lam * √lam * ‖svm H lam ![((1 : ℝ), true)] - svm H lam ![((1 : ℝ), false)]‖ ^ 2 ≤
        (∑ i, ‖RKHS.kerFun H (![((1 : ℝ), true)] i).1 1 -
          RKHS.kerFun H (![((1 : ℝ), false)] i).1 1‖) / Fintype.card (Fin 1) := by
  have hl : lam * √lam * ‖svm H lam ![((1 : ℝ), true)] - svm H lam ![((1 : ℝ), false)]‖ ^ 2 =
      4 * (lam * √lam) := by
    obtain ⟨e1, e2⟩ := svm_one_true_and_svm_one_false hK hlam hlam'
    rw [e1, e2, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_kerFun_one hK]
    norm_num
    ring
  have hr : (∑ i, ‖RKHS.kerFun H (![((1 : ℝ), true)] i).1 1 -
      RKHS.kerFun H (![((1 : ℝ), false)] i).1 1‖) / Fintype.card (Fin 1) = 0 := by
    simp
  refine ⟨hl, hr, ?_⟩
  rw [hl, hr, not_le]
  have := Real.sqrt_pos.2 hlam
  positivity

end Linear

/-! ### The examples in the Kolmogorov space of the linear kernel -/

section Kolmogorov

/-- The linear kernel `x y ↦ xy` on `ℝ` is the kernel of the Kolmogorov space of
`TauCeti.polynomialKernel 0 1`. -/
theorem kernel_kolmogorovSpace_polynomialKernel_zero_one (x y : ℝ) :
    RKHS.kernel (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace x y 1 =
      x * y := by
  simp [polynomialKernel_def, mul_comm]

/-- The left side of the Hölder bound for `((3, true))` and `((-3, true))` at `λ = 1/4`, in the
Kolmogorov space of the linear kernel on `ℝ`. -/
example :
    1 / 4 * √(1 / 4) *
      ‖svm (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace (1 / 4)
          ![((3 : ℝ), true)] -
        svm (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace (1 / 4)
          ![((-3 : ℝ), true)]‖ ^ 2 = 1 / 18 :=
  mul_sqrt_mul_norm_svm_sub_sq_three_neg_three_one_div_four
    kernel_kolmogorovSpace_polynomialKernel_zero_one

/-- The failure of the Hölder bound for the samples `((1, true))` and `((1, false))` at
`λ = 1/4`, in the Kolmogorov space of the linear kernel on `ℝ`. -/
example :
    ¬ 1 / 4 * √(1 / 4) *
        ‖svm (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace (1 / 4)
            ![((1 : ℝ), true)] -
          svm (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace (1 / 4)
            ![((1 : ℝ), false)]‖ ^ 2 ≤
      (∑ i, ‖RKHS.kerFun (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace
            (![((1 : ℝ), true)] i).1 1 -
          RKHS.kerFun (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace
            (![((1 : ℝ), false)] i).1 1‖) / Fintype.card (Fin 1) :=
  (not_mul_sqrt_mul_norm_svm_sub_sq_le_one_true_one_false
    kernel_kolmogorovSpace_polynomialKernel_zero_one (by norm_num) (by norm_num)).2.2

end Kolmogorov

end TauCeti.Examples.KernelSVM
