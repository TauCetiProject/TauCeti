/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Analysis.PositiveDefinite.Kernel.Polynomial

/-!
# Examples: the kernel support vector machine and its box-constrained dual

Small samples on which the kernel support vector machine without offset, `TauCeti.svm`, and the
maximizers of its dual objective `TauCeti.kernelDual` on the box `[0, C]ⁿ`, `C = (2λn)⁻¹`, can be
computed exactly. Each example is stated for every reproducing-kernel Hilbert space with the
stated kernel.

* One point `x` with `K(x, x) = 1`, labelled `true`: the objective at `c K(·, x)` is
  `max(0, 1 - c) + λc²`. The machine is `K(·, x)` at `λ = 1/8`, with least value `1/8`, and
  `K(·, x)/2` at `λ = 1`, with least value `3/4`. At `λ = 0` the minimizers among the multiples
  `c K(·, x)` are exactly those with `c ≥ 1`, so the minimizer is not unique.
* The empty sample: the objective is `λ‖h‖²` and the machine is `0`.
* A kernel vanishing at the sample points (for instance the zero kernel): the unique maximizer
  of the dual on the box is the corner `(C, …, C)`, with dual value `nC = (2λ)⁻¹`; the machine is
  `0`, with least value `1`.
* Four points of `ℝ²` with the linear kernel, `(1, 0)` and `(0, 1)` labelled `true`, `(-1, 0)`
  and `(1/2, 1/2)` labelled `false`, at `λ = 1/4`, so `C = 1/2`: the corner `(1/2, …, 1/2)`
  maximizes the dual, with value `27/16`; the machine is `⟪(3/4, 1/4), ·⟫`, with least value
  `27/32 = 2λ · 27/16`.
* Two copies of the point `1 ∈ ℝ`, labelled `true`, with the linear kernel, at `λ = 1/4`, so
  `C = 1`: the maximizers of the dual are the `α` of the box with `α₀ + α₁ = 1`, so they are not
  unique, while the machine `K(·, 1)` is.
* The quadratic kernel `(1 + xy)²` on the points `-1, 0, 1 ∈ ℝ`, labelled `true, false, true`, a
  sample that is not linearly separable: at `λ = 1, 1/4, 1/16` the dual maximizers are
  `(1/6, 1/6, 1/6)`, `(5/12, 2/3, 5/12)` and `(11/12, 8/3, 11/12)`, the machines are
  `1/6 + x²/3`, `1/6 + 5x²/6` and `-5/6 + 11x²/6`, and strong duality reads
  `31/36 = 2 · 31/72`, `41/72 = (1/2) · 41/36` and `89/288 = (1/8) · 89/36`.

The kernel hypotheses are met by the Kolmogorov space `Matrix.PosSemidef.KolmogorovSpace` of the
polynomial kernel `TauCeti.polynomialKernel` (linear for offset `0` and degree `1`, quadratic for
offset `1` and degree `2`); the last section instantiates the examples there. The linear kernel
on `ℝ` vanishes at the origin, so a sample of copies of the origin is an instance of the
vanishing case.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.6), p. 207, for the objective.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, (5.33), p. 91, for the dual.
-/

public section

open Set

namespace TauCeti.Examples.KernelSVM

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Certifying a dual maximizer -/

section Certificate

variable {ι : Type*} [Fintype ι] [RKHS ℝ H X ℝ]

/-- A point `α` of the box `[0, C]ⁿ`, `C = (2λn)⁻¹`, whose margins satisfy complementary slackness
maximizes the dual objective on the box; the machine is then its kernel expansion, and the least
value of the objective is `2λ` times its dual value. This packages `TauCeti.isMaxOn_kernelDual_iff`
for the computations below. -/
private theorem isMaxOn_kernelDual_of_margins (S : ι → X × Bool) (lam C : ℝ) (α : ι → ℝ)
    (hlam : 0 < lam) (hC : (2 * lam * Fintype.card ι)⁻¹ = C) (hα : α ∈ Icc 0 fun _ ↦ C)
    (hs : ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
      (α i < C → 1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1)) :
    IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α ∧ svm H lam S = kernelExpansion H S α ∧
      svmObjective H lam S (svm H lam S) = 2 * lam * kernelDual H S α := by
  subst hC
  have hmax := (isMaxOn_kernelDual_iff_of_mem_Icc S hα).2 hs
  obtain ⟨hsvm, hval⟩ := ((isMaxOn_kernelDual_iff lam hlam S).2 α hα).2 hmax
  rw [← kernelExpansion_def] at hsvm
  exact ⟨hmax, hsvm, hval⟩

end Certificate

/-! ### One sample point -/

section OnePoint

variable [RKHS ℝ H X ℝ] {x : X}

/-- On one point `x` with `K(x, x) = 1`, labelled `true`, the objective at `c K(·, x)` is
`max(0, 1 - c) + λc²`. -/
theorem svmObjective_smul_kerFun (hx : RKHS.kernel H x x 1 = 1) (lam c : ℝ) :
    svmObjective H lam ![(x, true)] (c • RKHS.kerFun H x 1) = max 0 (1 - c) + lam * c ^ 2 := by
  have hn : ‖RKHS.kerFun H x 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.inner_kerFun, RKHS.kerFun_apply, hx]
    simp
  rw [svmObjective_def, norm_smul, mul_pow, hn]
  simp [RKHS.coe_smul, RKHS.kerFun_apply, hx, labelSign_true]

/-- On one point `x` with `K(x, x) = 1`, labelled `true`, at `λ = 1/8` the machine is `K(·, x)`
and the least value of the objective is `1/8`. -/
theorem svm_one_div_eight (hx : RKHS.kernel H x x 1 = 1) :
    svm H (1 / 8) ![(x, true)] = RKHS.kerFun H x 1 ∧
      svmObjective H (1 / 8) ![(x, true)] (svm H (1 / 8) ![(x, true)]) = 1 / 8 := by
  obtain ⟨-, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := H) ![(x, true)] (1 / 8) 4 ![1]
    (by norm_num) (by norm_num) ⟨fun i ↦ by fin_cases i; simp,
      fun i ↦ by fin_cases i; norm_num⟩
    (fun i ↦ by fin_cases i; simp [hx, labelSign_true])
  refine ⟨by simpa [kernelExpansion_def, labelSign_true] using hsvm, ?_⟩
  rw [hval, kernelDual_def]
  norm_num [hx, labelSign_true]

/-- On one point `x` with `K(x, x) = 1`, labelled `true`, at `λ = 1` the machine is `K(·, x)/2`
and the least value of the objective is `3/4`. -/
theorem svm_one (hx : RKHS.kernel H x x 1 = 1) :
    svm H 1 ![(x, true)] = (1 / 2 : ℝ) • RKHS.kerFun H x 1 ∧
      svmObjective H 1 ![(x, true)] (svm H 1 ![(x, true)]) = 3 / 4 := by
  obtain ⟨-, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := H) ![(x, true)] 1 (1 / 2) ![1 / 2]
    (by norm_num) (by norm_num) ⟨fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; norm_num⟩
    (fun i ↦ by fin_cases i; norm_num [hx, labelSign_true])
  refine ⟨by simpa [kernelExpansion_def, labelSign_true] using hsvm, ?_⟩
  rw [hval, kernelDual_def]
  norm_num [hx, labelSign_true]

/-- At `λ = 0` the minimizer is not unique: on one point `x` with `K(x, x) = 1`, labelled
`true`, the multiple `c K(·, x)` minimizes the objective exactly when `c ≥ 1`. -/
theorem isMinOn_svmObjective_zero_smul_kerFun_iff (hx : RKHS.kernel H x x 1 = 1) (c : ℝ) :
    IsMinOn (svmObjective H 0 ![(x, true)]) univ (c • RKHS.kerFun H x 1) ↔ 1 ≤ c := by
  have hnonneg (h : H) : 0 ≤ svmObjective H 0 ![(x, true)] h := by
    rw [svmObjective_def]
    simp
  rw [isMinOn_univ_iff, svmObjective_smul_kerFun hx]
  constructor
  · intro h
    have := h (RKHS.kerFun H x 1)
    rw [← one_smul ℝ (RKHS.kerFun H x 1), svmObjective_smul_kerFun hx] at this
    norm_num at this
    linarith
  · intro hc h
    rw [max_eq_left (by linarith), zero_mul, add_zero]
    exact hnonneg h

end OnePoint

/-! ### The empty sample -/

section Empty

variable [RKHS ℝ H X ℝ] {ι : Type*} [Fintype ι] [IsEmpty ι]

/-- On the empty sample the objective is `λ‖h‖²`. -/
example (lam : ℝ) (S : ι → X × Bool) (h : H) : svmObjective H lam S h = lam * ‖h‖ ^ 2 := by
  simp [svmObjective_def]

/-- On the empty sample the machine is `0`, for `λ > 0`. -/
example {lam : ℝ} (hlam : 0 < lam) (S : ι → X × Bool) : svm H lam S = 0 := by
  refine ((isMinOn_svmObjective_iff hlam S).1 (isMinOn_univ_iff.2 fun h ↦ ?_)).symm
  simp only [svmObjective_def, Finset.univ_eq_empty, Finset.sum_empty, zero_div, zero_add,
    norm_zero, zero_pow two_ne_zero, mul_zero]
  positivity

end Empty

/-! ### A kernel vanishing at the sample points -/

section ZeroKernel

variable [RKHS ℝ H X ℝ] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- If the kernel vanishes at every sample point (for instance, for the zero kernel), then for
`λ > 0` the unique maximizer of the dual objective on the box `[0, C]ⁿ`, `C = (2λn)⁻¹`, is the
corner `(C, …, C)`, with dual value `nC = (2λ)⁻¹`; the machine is `0`, and the least value of the
objective is `1`. -/
theorem isMaxOn_kernelDual_iff_of_kernel_eq_zero {lam : ℝ} (hlam : 0 < lam) (S : ι → X × Bool)
    (h0 : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) :
    (∀ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹),
      IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α ↔
        α = fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∧
      kernelDual H S (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) = (2 * lam)⁻¹ ∧
      svm H lam S = 0 ∧ svmObjective H lam S (svm H lam S) = 1 := by
  set C := (2 * lam * Fintype.card ι)⁻¹ with hC
  have hCpos : 0 < C := by positivity
  have hker : ∀ i, RKHS.kerFun H (S i).1 1 = 0 := fun i ↦ by
    rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, ← real_inner_self_eq_norm_sq,
      RKHS.inner_kerFun, RKHS.kerFun_apply, h0]
    simp
  have hexp : ∀ α, kernelExpansion H S α = 0 := fun α ↦ by
    simp [kernelExpansion_def, hker]
  have hcorner : (fun _ ↦ C) ∈ Icc (0 : ι → ℝ) (fun _ ↦ C) :=
    ⟨fun _ ↦ hCpos.le, fun _ ↦ le_rfl⟩
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := H) S lam C _ hlam hC.symm
    hcorner fun i ↦ by simp [hexp]
  have hdual : kernelDual H S (fun _ ↦ C) = (2 * lam)⁻¹ := by
    rw [kernelDual_eq_sum_sub_norm_sq, hexp]
    have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp [hC]
  refine ⟨fun α hα ↦ ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ hmax⟩, hdual,
    hsvm.trans (hexp _), by rw [hval, hdual]; field_simp⟩
  have hs := ((isMaxOn_kernelDual_iff_of_mem_Icc S hα).1 h i).2
  simp only [hexp, RKHS.coe_zero, Pi.zero_apply, mul_zero] at hs
  by_contra hne
  exact absurd (hs (lt_of_le_of_ne (hα.2 i) hne)) (by norm_num)

end ZeroKernel

/-! ### Four points of the plane with the linear kernel -/

section FourPoints

variable [RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) ℝ]

/-- The sample of four points of `ℝ²`: `(1, 0)` and `(0, 1)` labelled `true`, `(-1, 0)` and
`(1/2, 1/2)` labelled `false`. -/
noncomputable abbrev fourPoints : Fin 4 → EuclideanSpace ℝ (Fin 2) × Bool :=
  ![(!₂[1, 0], true), (!₂[0, 1], true), (!₂[-1, 0], false), (!₂[1 / 2, 1 / 2], false)]

/-- For the linear kernel on `ℝ²` and the sample `fourPoints`, at `λ = 1/4` (so `C = 1/2`) the
corner `(1/2, …, 1/2)` maximizes the dual objective on the box, with value `27/16`; the machine
is `⟪(3/4, 1/4), ·⟫`, and the least value of the objective is `27/32 = 2λ · 27/16`. -/
theorem svm_fourPoints (hK : ∀ x y, RKHS.kernel H x y 1 = inner ℝ x y) :
    IsMaxOn (kernelDual H fourPoints) (Icc 0 fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) ∧
      kernelDual H fourPoints (fun _ ↦ 1 / 2) = 27 / 16 ∧
      (∀ z, svm H (1 / 4) fourPoints z = inner ℝ !₂[3 / 4, 1 / 4] z) ∧
      svmObjective H (1 / 4) fourPoints (svm H (1 / 4) fourPoints) = 27 / 32 := by
  have hexp : ∀ z, kernelExpansion H fourPoints (fun _ ↦ 1 / 2) z =
      inner ℝ !₂[3 / 4, 1 / 4] z := fun z ↦ by
    simp only [kernelExpansion_apply, hK, Fin.sum_univ_four, fourPoints]
    simp [PiLp.inner_apply, Fin.sum_univ_two, labelSign_true, labelSign_false]
    ring
  have hdual : kernelDual H fourPoints (fun _ ↦ 1 / 2) = 27 / 16 := by
    simp only [kernelDual_def, hK, Fin.sum_univ_four, fourPoints, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [labelSign_true, labelSign_false]
    norm_num
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := H) fourPoints (1 / 4)
    (1 / 2) (fun _ ↦ 1 / 2) (by norm_num) (by norm_num) ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩
    fun i ↦ by
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
      rw [hexp]
      fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two, labelSign_true,
        labelSign_false] <;> norm_num
  exact ⟨hmax, hdual, fun z ↦ by rw [hsvm, hexp], by rw [hval, hdual]; norm_num⟩

end FourPoints

/-! ### Two copies of one point: the dual maximizer is not unique -/

section TwoCopies

variable [RKHS ℝ H ℝ ℝ]

/-- For the linear kernel on `ℝ` and two copies of the point `1` labelled `true`, at `λ = 1/4`
(so `C = 1`) a point `α` of the box maximizes the dual objective exactly when `α₀ + α₁ = 1`, and
the machine is `K(·, 1)`. The dual maximizers are not unique, while the machine is. -/
theorem isMaxOn_kernelDual_twoCopies_iff (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = x * y) :
    (∀ α ∈ Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1),
      IsMaxOn (kernelDual H ![((1 : ℝ), true), (1, true)]) (Icc 0 fun _ ↦ 1) α ↔
        α 0 + α 1 = 1) ∧
      svm H (1 / 4) ![((1 : ℝ), true), (1, true)] = RKHS.kerFun H 1 1 := by
  have hm : ∀ (α : Fin 2 → ℝ) (i : Fin 2), labelSign (![((1 : ℝ), true), (1, true)] i).2 *
      kernelExpansion H ![((1 : ℝ), true), (1, true)] α (![((1 : ℝ), true), (1, true)] i).1 =
        α 0 + α 1 := fun α i ↦ by
    fin_cases i <;> simp [hK, Fin.sum_univ_two, labelSign_true]
  have key : ∀ α ∈ Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1),
      IsMaxOn (kernelDual H ![((1 : ℝ), true), (1, true)]) (Icc 0 fun _ ↦ 1) α ↔
        α 0 + α 1 = 1 := fun α hα ↦ by
    rw [isMaxOn_kernelDual_iff_of_mem_Icc _ hα]
    simp only [hm]
    have h0 := hα.1 0; have h1 := hα.1 1
    simp only [Pi.zero_apply] at h0 h1
    constructor
    · intro h
      rcases lt_trichotomy (α 0 + α 1) 1 with hlt | heq | hgt
      · exact absurd ((h 0).2 (by linarith)) (by linarith)
      · exact heq
      · rcases lt_or_ge 0 (α 0) with hp | hp
        · exact absurd ((h 0).1 hp) (by linarith)
        · exact absurd ((h 1).1 (by linarith)) (by linarith)
    · intro h i
      exact ⟨fun _ ↦ h.le, fun _ ↦ h.ge⟩
  have hα : (![1, 0] : Fin 2 → ℝ) ∈ Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1) :=
    ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp⟩
  obtain ⟨-, hsvm, -⟩ := isMaxOn_kernelDual_of_margins (H := H)
    ![((1 : ℝ), true), (1, true)] (1 / 4) 1 ![1, 0] (by norm_num) (by norm_num) hα fun i ↦ by
      rw [hm]
      simp
  refine ⟨key, ?_⟩
  rw [hsvm, kernelExpansion_def]
  simp [Fin.sum_univ_two, labelSign_true]

end TwoCopies

/-! ### Strong duality for the quadratic kernel -/

section Quadratic

variable [RKHS ℝ H ℝ ℝ]

/-- The sample of the points `-1, 0, 1 ∈ ℝ` labelled `true, false, true`. -/
abbrev threePoints : Fin 3 → ℝ × Bool := ![(-1, true), (0, false), (1, true)]

/-- For the quadratic kernel `(1 + xy)²` and the sample `threePoints`, at `λ = 1` (so `C = 1/6`)
the corner `(1/6, 1/6, 1/6)` maximizes the dual objective on the box, with value `31/72`; the
machine is `1/6 + x²/3`, and the least value of the objective is `31/36 = 2λ · 31/72`. -/
theorem svm_threePoints_one (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = (1 + x * y) ^ 2) :
    IsMaxOn (kernelDual H threePoints) (Icc 0 fun _ ↦ 1 / 6) (fun _ ↦ 1 / 6) ∧
      kernelDual H threePoints (fun _ ↦ 1 / 6) = 31 / 72 ∧
      (∀ z, svm H 1 threePoints z = 1 / 6 + z ^ 2 / 3) ∧
      svmObjective H 1 threePoints (svm H 1 threePoints) = 31 / 36 := by
  have hexp : ∀ z, kernelExpansion H threePoints (fun _ ↦ 1 / 6) z = 1 / 6 + z ^ 2 / 3 :=
    fun z ↦ by
      simp only [kernelExpansion_apply, hK, Fin.sum_univ_three, threePoints]
      simp [labelSign_true, labelSign_false]
      ring
  have hdual : kernelDual H threePoints (fun _ ↦ 1 / 6) = 31 / 72 := by
    simp only [kernelDual_def, hK, Fin.sum_univ_three, threePoints]
    simp [labelSign_true, labelSign_false]
    norm_num
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := H) threePoints 1 (1 / 6)
    (fun _ ↦ 1 / 6) one_pos (by norm_num) ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩ fun i ↦ by
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
      rw [hexp]
      fin_cases i <;> simp [labelSign_true, labelSign_false] <;> norm_num
  exact ⟨hmax, hdual, fun z ↦ by rw [hsvm, hexp], by rw [hval, hdual]; norm_num⟩

/-- For the quadratic kernel `(1 + xy)²` and the sample `threePoints`, at `λ = 1/4` (so
`C = 2/3`) the point `(5/12, 2/3, 5/12)` maximizes the dual objective on the box, with value
`41/36`; the machine is `1/6 + 5x²/6`, and the least value of the objective is
`41/72 = 2λ · 41/36`. -/
theorem svm_threePoints_one_div_four
    (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = (1 + x * y) ^ 2) :
    IsMaxOn (kernelDual H threePoints) (Icc 0 fun _ ↦ 2 / 3) ![5 / 12, 2 / 3, 5 / 12] ∧
      kernelDual H threePoints ![5 / 12, 2 / 3, 5 / 12] = 41 / 36 ∧
      (∀ z, svm H (1 / 4) threePoints z = 1 / 6 + 5 * z ^ 2 / 6) ∧
      svmObjective H (1 / 4) threePoints (svm H (1 / 4) threePoints) = 41 / 72 := by
  have hexp : ∀ z, kernelExpansion H threePoints ![5 / 12, 2 / 3, 5 / 12] z =
      1 / 6 + 5 * z ^ 2 / 6 := fun z ↦ by
    simp only [kernelExpansion_apply, hK, Fin.sum_univ_three, threePoints]
    simp [labelSign_true, labelSign_false]
    ring
  have hdual : kernelDual H threePoints ![5 / 12, 2 / 3, 5 / 12] = 41 / 36 := by
    simp only [kernelDual_def, hK, Fin.sum_univ_three, threePoints]
    simp [labelSign_true, labelSign_false]
    norm_num
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := H) threePoints (1 / 4) (2 / 3)
    ![5 / 12, 2 / 3, 5 / 12] (by norm_num) (by norm_num)
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩ fun i ↦ by
      rw [hexp]
      fin_cases i <;> norm_num [labelSign_true, labelSign_false]
  exact ⟨hmax, hdual, fun z ↦ by rw [hsvm, hexp], by rw [hval, hdual]; norm_num⟩

/-- For the quadratic kernel `(1 + xy)²` and the sample `threePoints`, at `λ = 1/16` (so
`C = 8/3`) the point `(11/12, 8/3, 11/12)` maximizes the dual objective on the box, with value
`89/36`; the machine is `-5/6 + 11x²/6`, and the least value of the objective is
`89/288 = 2λ · 89/36`. -/
theorem svm_threePoints_one_div_sixteen
    (hK : ∀ x y : ℝ, RKHS.kernel H x y 1 = (1 + x * y) ^ 2) :
    IsMaxOn (kernelDual H threePoints) (Icc 0 fun _ ↦ 8 / 3) ![11 / 12, 8 / 3, 11 / 12] ∧
      kernelDual H threePoints ![11 / 12, 8 / 3, 11 / 12] = 89 / 36 ∧
      (∀ z, svm H (1 / 16) threePoints z = -5 / 6 + 11 * z ^ 2 / 6) ∧
      svmObjective H (1 / 16) threePoints (svm H (1 / 16) threePoints) = 89 / 288 := by
  have hexp : ∀ z, kernelExpansion H threePoints ![11 / 12, 8 / 3, 11 / 12] z =
      -5 / 6 + 11 * z ^ 2 / 6 := fun z ↦ by
    simp only [kernelExpansion_apply, hK, Fin.sum_univ_three, threePoints]
    simp [labelSign_true, labelSign_false]
    ring
  have hdual : kernelDual H threePoints ![11 / 12, 8 / 3, 11 / 12] = 89 / 36 := by
    simp only [kernelDual_def, hK, Fin.sum_univ_three, threePoints]
    simp [labelSign_true, labelSign_false]
    norm_num
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := H) threePoints (1 / 16) (8 / 3)
    ![11 / 12, 8 / 3, 11 / 12] (by norm_num) (by norm_num)
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩ fun i ↦ by
      rw [hexp]
      fin_cases i <;> norm_num [labelSign_true, labelSign_false]
  exact ⟨hmax, hdual, fun z ↦ by rw [hsvm, hexp], by rw [hval, hdual]; norm_num⟩

end Quadratic

/-! ### The examples in the Kolmogorov spaces of the kernels -/

section Kolmogorov

/-- The machine of `svm_fourPoints`, in the Kolmogorov space of the linear kernel on `ℝ²`. -/
example (z : EuclideanSpace ℝ (Fin 2)) :
    svm (posSemidef_polynomialKernel (E := EuclideanSpace ℝ (Fin 2)) le_rfl 1).KolmogorovSpace
      (1 / 4) fourPoints z = inner ℝ !₂[3 / 4, 1 / 4] z :=
  (svm_fourPoints fun x y ↦ by simp [polynomialKernel_def]).2.2.1 z

/-- The machine of `isMaxOn_kernelDual_twoCopies_iff`, in the Kolmogorov space of the linear
kernel on `ℝ`. -/
example : svm (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace (1 / 4)
      ![((1 : ℝ), true), (1, true)] =
    RKHS.kerFun (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace 1 1 :=
  (isMaxOn_kernelDual_twoCopies_iff fun x y ↦ by simp [polynomialKernel_def, mul_comm]).2

/-- The least value of `svm_threePoints_one_div_sixteen`, in the Kolmogorov space of the quadratic
kernel on `ℝ`. -/
example :
    svmObjective (posSemidef_polynomialKernel (E := ℝ) zero_le_one 2).KolmogorovSpace (1 / 16)
      threePoints
      (svm (posSemidef_polynomialKernel (E := ℝ) zero_le_one 2).KolmogorovSpace (1 / 16)
        threePoints) = 89 / 288 :=
  (svm_threePoints_one_div_sixteen fun x y ↦ by simp [polynomialKernel_def, mul_comm]).2.2.2

/-- The machine of `svm_one`, at the point `1` of the Kolmogorov space of the linear kernel on
`ℝ`. -/
example : svm (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace 1 ![(1, true)] =
    (1 / 2 : ℝ) • RKHS.kerFun (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace 1 1 :=
  (svm_one (by simp)).1

/-- The machine of `isMaxOn_kernelDual_iff_of_kernel_eq_zero`, in the Kolmogorov space of the
linear kernel on `ℝ`, which vanishes at the origin, for a sample all of whose points are the
origin. -/
example {ι : Type*} [Fintype ι] [Nonempty ι] (S : ι → ℝ × Bool) (hS : ∀ i, (S i).1 = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    svm (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).KolmogorovSpace lam S = 0 :=
  (isMaxOn_kernelDual_iff_of_kernel_eq_zero hlam S fun i ↦ by
    simp [hS i]).2.2.1

end Kolmogorov

end TauCeti.Examples.KernelSVM
