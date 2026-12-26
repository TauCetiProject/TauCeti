/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.PositiveDefinite.Kernel.Linear
public import TauCeti.Analysis.PositiveDefinite.Kernel.Polynomial
public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic

/-!
# Examples: the kernel support vector machine and its box-constrained dual

Small samples on which the kernel support vector machine `TauCeti.svm` and the maximizers of its
dual `TauCeti.kernelDual` on the box `[0, C]ⁿ` can be computed by hand. Throughout, `n` is the
sample size, `y = labelSign b = ±1` is the sign of a label `b`, and the machine is compared with
its dual on the box with `C = (2λn)⁻¹`. The machine computations at `λ > 0` on nonempty samples
go through the complementary slackness conditions `TauCeti.isMaxOn_kernelDual_iff_of_mem_Icc` and
the box-constrained dual `TauCeti.isMaxOn_kernelDual_iff`; the `λ = 0` checks are direct. The
empty-sample check is `TauCeti.svmObjective_of_isEmpty` and `TauCeti.svm_of_isEmpty` (for
`λ > 0` the machine is `0`).

* For one point `x` with `K(x, x) = 1` and label `b`, the objective at `c y K(·, x)` is
  `max(0, 1 - c) + λ c²`, and for `λ > 0` the machine is `min(1, (2λ)⁻¹) y K(·, x)`. For the
  label `true` (`y = 1`): at `λ = 1/8` the machine is `K(·, x)`, of objective value `1/8`; at
  `λ = 1` it is `K(·, x)/2`, of value `3/4`; at `λ = 0` the multiple `c K(·, x)` minimizes the
  objective exactly when `c ≥ 1`, so the minimizer is not unique.
* If the kernel vanishes on the diagonal at every sample point, every kernel expansion is `0`, a
  point of a box `[0, C]ⁿ` maximizes the dual there exactly when it is the constant vector
  `(C, …, C)` (the upper corner of the box, which is nonempty when `C ≥ 0`), and for `λ > 0` the
  machine is `0`. If moreover `n > 0`, the dual value at the constant vector `(C, …, C)` with
  `C = (2λn)⁻¹` is `(2λ)⁻¹`, and for `λ > 0` the least value of the objective is `1`.
* For two copies of one point `x` with `K(x, x) = 1` and label `b`, and `λ = 1/4` (so `C = 1`),
  a box point maximizes the dual exactly when `α₀ + α₁ = 1`, while the machine is the single
  function `y K(·, x)` (by `TauCeti.svm_const`, the machine of the single point): the dual
  maximizers are not unique, only the machine is.
* With the linear kernel `⟪x, y⟫` on `ℝ²`, the points `(1, 0)` and `(0, 1)` labelled `true`,
  `(-1, 0)` and `(1/2, 1/2)` labelled `false`, and `λ = 1/4` (so `C = 1/2`), the only dual
  maximizer is `(1/2, 1/2, 1/2, 1/2)`, the machine is
  `⟪(3/4, 1/4), ·⟫`, the largest dual value is `27/16` and the least value of the objective is
  `27/32 = 2λ · 27/16`. Uniqueness of the maximizer comes from
  `TauCeti.isMaxOn_kernelDual_iff_eq_of_margin_lt_one`, since every margin is less than `1`.
* With the quadratic kernel `(1 + xy)²` on the points `-1, 0, 1 ∈ ℝ`, labelled
  `true, false, true`, a sample that is not linearly separable: at `λ = 1, 1/4, 1/16` the points
  `(1/6, 1/6, 1/6)`, `(5/12, 2/3, 5/12)` and `(11/12, 8/3, 11/12)` maximize the dual, the machines
  are `1/6 + x²/3`, `1/6 + 5x²/6` and `-5/6 + 11x²/6`, and strong duality reads
  `31/36 = 2 · 31/72`, `41/72 = (1/2) · 41/36` and `89/288 = (1/8) · 89/36`.

Each example is stated for every reproducing-kernel Hilbert space with the stated kernel. The last
section instantiates them in `TauCeti.LinearKernelSpace` and in the Kolmogorov space
`Matrix.PosSemidef.KolmogorovSpace` of `TauCeti.polynomialKernel` (quadratic for offset `1` and
degree `2`), so the kernel hypotheses can be met.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.6), p. 207, for the objective.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, (5.33), p. 91, for the dual.
-/

public section

open Set

namespace TauCeti.Examples.SupportVectorMachine

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-! ### One sample point -/

section Single

variable {x : X}

/-- For one point `x` with `K(x, x) = 1` and label `b` (of sign `y`), the objective at
`c y K(·, x)` is `max(0, 1 - c) + λ c²`. -/
theorem svmObjective_single_smul_kerFun (hx : RKHS.kernel H x x 1 = 1) (lam c : ℝ) (b : Bool) :
    svmObjective H lam (fun _ : Fin 1 ↦ (x, b)) ((c * labelSign b) • RKHS.kerFun H x 1) =
      max 0 (1 - c) + lam * c ^ 2 := by
  have hb := labelSign_mul_self b
  have hn : ‖RKHS.kerFun H x 1‖ ^ 2 = 1 := by
    simpa [hx] using (RKHS.kernel_self_one_eq_norm_sq (H := H) x).symm
  rw [svmObjective_def, norm_smul, mul_pow, hn, Real.norm_eq_abs, sq_abs]
  simp only [RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, hx, smul_eq_mul,
    Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one, div_one]
  congr 2
  · linear_combination -c * hb
  · linear_combination c ^ 2 * hb

/-- For one point `x` with `K(x, x) = 1` and label `b` (of sign `y`), and `λ > 0`, the machine is
`min(1, (2λ)⁻¹) y K(·, x)`. -/
theorem svm_single (hx : RKHS.kernel H x x 1 = 1) {lam : ℝ} (hlam : 0 < lam) (b : Bool) :
    svm H lam (fun _ : Fin 1 ↦ (x, b)) =
      (min 1 (2 * lam)⁻¹ * labelSign b) • RKHS.kerFun H x 1 := by
  have hC : (2 * lam * Fintype.card (Fin 1) : ℝ)⁻¹ = (2 * lam)⁻¹ := by simp
  have hb := labelSign_mul_self b
  have hm : labelSign b * kernelExpansion H (fun _ : Fin 1 ↦ (x, b))
      (fun _ ↦ min 1 (2 * lam)⁻¹) x = min 1 (2 * lam)⁻¹ := by
    simp only [kernelExpansion_apply, hx, Finset.univ_unique, Finset.sum_singleton]
    linear_combination min 1 (2 * lam)⁻¹ * hb
  have h := (svm_eq_kernelExpansion_of_margin hlam (fun _ : Fin 1 ↦ (x, b))
    (α := fun _ ↦ min 1 (2 * lam)⁻¹)
    ⟨fun _ ↦ by simp only [Pi.zero_apply, le_inf_iff]; exact ⟨zero_le_one, by positivity⟩,
      fun _ ↦ hC ▸ min_le_right _ _⟩
    fun _ ↦ ⟨fun _ ↦ hm.trans_le (min_le_left _ _), fun h ↦ ?_⟩).1
  · rw [h, kernelExpansion_def]
    simp
  · rw [hC] at h
    rw [hm, min_eq_left (le_of_not_ge fun h' ↦ h.ne (min_eq_right h'))]

/-- The least value of the objective for one point `x` with `K(x, x) = 1` and `λ > 0`:
`max(0, 1 - a) + λ a²` with `a = min(1, (2λ)⁻¹)`. -/
theorem svmObjective_svm_single (hx : RKHS.kernel H x x 1 = 1) {lam : ℝ} (hlam : 0 < lam)
    (b : Bool) :
    svmObjective H lam (fun _ : Fin 1 ↦ (x, b)) (svm H lam fun _ : Fin 1 ↦ (x, b)) =
      max 0 (1 - min 1 (2 * lam)⁻¹) + lam * min 1 (2 * lam)⁻¹ ^ 2 := by
  rw [svm_single hx hlam, svmObjective_single_smul_kerFun hx]

/-- For one point `x` with `K(x, x) = 1` and label `true`, at `λ = 1/8` the machine is `K(·, x)`
and the least value of the objective is `1/8`. -/
theorem svm_single_one_div_eight (hx : RKHS.kernel H x x 1 = 1) :
    svm H (1 / 8) (fun _ : Fin 1 ↦ (x, true)) = RKHS.kerFun H x 1 ∧
      svmObjective H (1 / 8) (fun _ : Fin 1 ↦ (x, true))
        (svm H (1 / 8) fun _ : Fin 1 ↦ (x, true)) = 1 / 8 := by
  rw [svmObjective_svm_single hx (by norm_num), svm_single hx (by norm_num)]
  norm_num

/-- For one point `x` with `K(x, x) = 1` and label `true`, at `λ = 1` the machine is `K(·, x)/2`
and the least value of the objective is `3/4`. -/
theorem svm_single_one (hx : RKHS.kernel H x x 1 = 1) :
    svm H 1 (fun _ : Fin 1 ↦ (x, true)) = (1 / 2 : ℝ) • RKHS.kerFun H x 1 ∧
      svmObjective H 1 (fun _ : Fin 1 ↦ (x, true)) (svm H 1 fun _ : Fin 1 ↦ (x, true)) =
        3 / 4 := by
  rw [svmObjective_svm_single hx one_pos, svm_single hx one_pos]
  norm_num

/-- For one point `x` with `K(x, x) = 1` and label `true`, at `λ = 0` the multiple `c K(·, x)`
minimizes the objective exactly when `c ≥ 1`. -/
theorem isMinOn_svmObjective_zero_single_iff (hx : RKHS.kernel H x x 1 = 1) {c : ℝ} :
    IsMinOn (svmObjective H 0 fun _ : Fin 1 ↦ (x, true)) univ (c • RKHS.kerFun H x 1) ↔
      1 ≤ c := by
  have e (c : ℝ) := svmObjective_single_smul_kerFun hx 0 c true
  simp only [labelSign_true, mul_one, zero_mul, add_zero] at e
  rw [isMinOn_univ_iff, e]
  refine ⟨fun h ↦ ?_, fun hc h ↦ ?_⟩
  · have h1 := h ((1 : ℝ) • RKHS.kerFun H x 1)
    rw [e, sub_self, max_self] at h1
    linarith [le_max_right 0 (1 - c)]
  · rw [max_eq_left (by linarith), svmObjective_def, zero_mul, add_zero]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Nat.cast_nonneg _)

/-- For one point `x` with `K(x, x) = 1` and label `true`, at `λ = 0` the objective does not have
a unique minimizer. -/
theorem not_existsUnique_isMinOn_svmObjective_zero_single (hx : RKHS.kernel H x x 1 = 1) :
    ¬∃! h : H, IsMinOn (svmObjective H 0 fun _ : Fin 1 ↦ (x, true)) univ h := by
  intro hu
  have e := congrArg (fun f : H ↦ f x) (hu.unique
    ((isMinOn_svmObjective_zero_single_iff hx).2 le_rfl)
    ((isMinOn_svmObjective_zero_single_iff hx).2 one_le_two))
  simp only [RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, hx, smul_eq_mul] at e
  norm_num at e

end Single

/-! ### A kernel vanishing at the sample points -/

section KernelZero

variable {S : ι → X × Bool}

/-- If the kernel vanishes on the diagonal at every sample point, every kernel expansion is `0`. -/
theorem kernelExpansion_eq_zero_of_kernel_eq_zero
    (hK : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) (α : ι → ℝ) : kernelExpansion H S α = 0 := by
  rw [kernelExpansion_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hk : RKHS.kerFun H (S i).1 1 = 0 := by
    simpa [hK i] using (RKHS.kernel_self_one_eq_norm_sq (H := H) (S i).1).symm
  rw [hk, smul_zero]

/-- If the kernel vanishes on the diagonal at every sample point, a point of the box `[0, C]ⁿ`
maximizes the dual there exactly when it is the constant vector `(C, …, C)`, the upper corner of
the box (which is nonempty when `C ≥ 0`). -/
theorem isMaxOn_kernelDual_iff_of_kernel_eq_zero
    (hK : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) {C : ℝ} {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ C) :
    IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α ↔ α = fun _ ↦ C := by
  rw [isMaxOn_kernelDual_iff_of_mem_Icc S hα, kernelExpansion_eq_zero_of_kernel_eq_zero hK]
  simp only [RKHS.coe_zero, Pi.zero_apply, mul_zero]
  refine ⟨fun hs ↦ funext fun i ↦ (hα.2 i).antisymm (not_lt.1 fun h ↦ ?_), ?_⟩
  · linarith [(hs i).2 h]
  · rintro rfl i
    exact ⟨fun _ ↦ zero_le_one, fun h ↦ (lt_irrefl _ h).elim⟩

/-- If the kernel vanishes on the diagonal at every sample point and `λ > 0`, the machine is
`0`. -/
theorem svm_eq_zero_of_kernel_eq_zero (hK : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) {lam : ℝ}
    (hlam : 0 < lam) : svm H lam S = 0 := by
  obtain ⟨α, hα, hmax⟩ := ((isMaxOn_kernelDual_iff (H := H) lam hlam S).1)
  rw [(((isMaxOn_kernelDual_iff lam hlam S).2 α hα).2 hmax).1, ← kernelExpansion_def,
    kernelExpansion_eq_zero_of_kernel_eq_zero hK]

/-- If the kernel vanishes on the diagonal at every sample point of a nonempty sample, the dual
value at the constant vector `((2λn)⁻¹, …, (2λn)⁻¹)` is `(2λ)⁻¹`; for `λ ≥ 0` this vector is the
upper corner of the box `[0, (2λn)⁻¹]ⁿ`. -/
theorem kernelDual_const_of_kernel_eq_zero [Nonempty ι]
    (hK : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) (lam : ℝ) :
    kernelDual H S (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) = (2 * lam)⁻¹ := by
  simp only [kernelDual_eq_sum_sub_norm_sq, kernelExpansion_eq_zero_of_kernel_eq_zero hK,
    norm_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  simp

/-- If the kernel vanishes on the diagonal at every sample point of a nonempty sample and
`λ > 0`, the least value of the objective is `1`. -/
theorem svmObjective_svm_of_kernel_eq_zero [Nonempty ι]
    (hK : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) {lam : ℝ} (hlam : 0 < lam) :
    svmObjective H lam S (svm H lam S) = 1 := by
  have hα : (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∈
      Icc (0 : ι → ℝ) (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :=
    ⟨fun _ ↦ by simp only [Pi.zero_apply]; positivity, le_rfl⟩
  rw [(((isMaxOn_kernelDual_iff lam hlam S).2 _ hα).2
    ((isMaxOn_kernelDual_iff_of_kernel_eq_zero hK hα).2 rfl)).2,
    kernelDual_const_of_kernel_eq_zero hK, mul_inv_cancel₀ (by positivity)]

end KernelZero

/-! ### Two copies of one sample point -/

section Pair

variable {x : X}

/-- The margins of a kernel expansion for two copies of one point `x` with `K(x, x) = 1` are
`α₀ + α₁`. -/
private theorem labelSign_mul_kernelExpansion_pair (hx : RKHS.kernel H x x 1 = 1) (b : Bool)
    (α : Fin 2 → ℝ) :
    labelSign b * kernelExpansion H (fun _ : Fin 2 ↦ (x, b)) α x = α 0 + α 1 := by
  simp only [kernelExpansion_apply, hx, Fin.sum_univ_two]
  linear_combination (α 0 + α 1) * labelSign_mul_self b

/-- For two copies of one point `x` with `K(x, x) = 1`, a point of the box `[0, 1]²` maximizes the
dual there exactly when `α₀ + α₁ = 1`. -/
theorem isMaxOn_kernelDual_pair_iff (hx : RKHS.kernel H x x 1 = 1) (b : Bool) {α : Fin 2 → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ 1) :
    IsMaxOn (kernelDual H fun _ : Fin 2 ↦ (x, b)) (Icc 0 fun _ ↦ 1) α ↔ α 0 + α 1 = 1 := by
  rw [isMaxOn_kernelDual_iff_of_mem_Icc _ hα]
  simp only [labelSign_mul_kernelExpansion_pair hx, Fin.forall_fin_two]
  have h0 : 0 ≤ α 0 := hα.1 0
  have h1 : 0 ≤ α 1 := hα.1 1
  refine ⟨fun ⟨⟨a0, b0⟩, a1, _⟩ ↦ ?_, fun h ↦ ⟨⟨fun _ ↦ h.le, fun _ ↦ h.ge⟩, fun _ ↦ h.le,
    fun _ ↦ h.ge⟩⟩
  rcases lt_trichotomy (α 0 + α 1) 1 with h | h | h
  · linarith [b0 (by linarith)]
  · exact h
  · rcases h0.eq_or_lt with h0' | h0'
    · linarith [a1 (by linarith)]
    · linarith [a0 h0']

/-- For two copies of one point `x` with `K(x, x) = 1` and label `b` (of sign `y`), at `λ = 1/4`
the machine is `y K(·, x)`. -/
theorem svm_pair (hx : RKHS.kernel H x x 1 = 1) (b : Bool) :
    svm H (1 / 4) (fun _ : Fin 2 ↦ (x, b)) = labelSign b • RKHS.kerFun H x 1 := by
  rw [svm_const, svm_single hx (by norm_num)]
  norm_num

/-- For two copies of one point `x` with `K(x, x) = 1`, the dual has several maximizers on the box
`[0, 1]²`, namely `(1, 0)` and `(0, 1)`. -/
theorem not_existsUnique_isMaxOn_kernelDual_pair (hx : RKHS.kernel H x x 1 = 1) (b : Bool) :
    ¬∃! α : Fin 2 → ℝ, α ∈ Icc 0 (fun _ ↦ 1) ∧
      IsMaxOn (kernelDual H fun _ : Fin 2 ↦ (x, b)) (Icc 0 fun _ ↦ 1) α := by
  have hmem (i : Fin 2) : (Pi.single i 1 : Fin 2 → ℝ) ∈ Icc 0 fun _ ↦ 1 :=
    ⟨Pi.single_nonneg.2 zero_le_one, fun j ↦ by
      rcases eq_or_ne j i with rfl | h <;> simp [*]⟩
  intro hu
  have e := hu.unique ⟨hmem 0, (isMaxOn_kernelDual_pair_iff hx b (hmem 0)).2 (by simp)⟩
    ⟨hmem 1, (isMaxOn_kernelDual_pair_iff hx b (hmem 1)).2 (by simp)⟩
  simpa using congrFun e 0

end Pair

/-! ### Four points of the plane with the linear kernel -/

section Linear

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [RKHS ℝ P (EuclideanSpace ℝ (Fin 2)) ℝ]

/-- The sample `((1, 0), true)`, `((0, 1), true)`, `((-1, 0), false)`, `((1/2, 1/2), false)` in
the plane. -/
noncomputable def planeSample : Fin 4 → EuclideanSpace ℝ (Fin 2) × Bool :=
  ![(!₂[1, 0], true), (!₂[0, 1], true), (!₂[-1, 0], false), (!₂[1 / 2, 1 / 2], false)]

/-- Unfolding `planeSample`. -/
theorem planeSample_def : planeSample =
    ![(!₂[1, 0], true), (!₂[0, 1], true), (!₂[-1, 0], false), (!₂[1 / 2, 1 / 2], false)] :=
  (rfl)

/-- The first labelled point of `planeSample`. -/
@[simp] theorem planeSample_zero : planeSample 0 = (!₂[1, 0], true) := (rfl)

/-- The second labelled point of `planeSample`. -/
@[simp] theorem planeSample_one : planeSample 1 = (!₂[0, 1], true) := (rfl)

/-- The third labelled point of `planeSample`. -/
@[simp] theorem planeSample_two : planeSample 2 = (!₂[-1, 0], false) := (rfl)

/-- The fourth labelled point of `planeSample`. -/
@[simp] theorem planeSample_three : planeSample 3 = (!₂[1 / 2, 1 / 2], false) := (rfl)

/-- The kernel expansion of `(1/2, 1/2, 1/2, 1/2)` on `planeSample` is `⟪(3/4, 1/4), ·⟫`. -/
theorem kernelExpansion_planeSample_apply (hK : ∀ x y, RKHS.kernel P x y 1 = inner ℝ x y)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kernelExpansion P planeSample (fun _ ↦ 1 / 2) x = inner ℝ !₂[3 / 4, 1 / 4] x := by
  simp only [kernelExpansion_apply, hK, Fin.sum_univ_four, planeSample, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp
  ring

/-- Every point of `planeSample` has margin less than `1` under `⟪(3/4, 1/4), ·⟫`. -/
theorem labelSign_mul_inner_planeSample_lt_one (i : Fin 4) :
    labelSign (planeSample i).2 * inner ℝ !₂[3 / 4, 1 / 4] (planeSample i).1 < 1 := by
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num

/-- With the linear kernel on `planeSample` and `λ = 1/4`, the machine is `⟪(3/4, 1/4), ·⟫`, and
the least value of the objective is `2λ` times the dual value at `(1/2, 1/2, 1/2, 1/2)`. -/
private theorem svm_planeSample (hK : ∀ x y, RKHS.kernel P x y 1 = inner ℝ x y) :
    svm P (1 / 4) planeSample = kernelExpansion P planeSample (fun _ ↦ 1 / 2) ∧
      svmObjective P (1 / 4) planeSample (svm P (1 / 4) planeSample) =
        2 * (1 / 4) * kernelDual P planeSample (fun _ ↦ 1 / 2) := by
  have hC : (2 * (1 / 4 : ℝ) * Fintype.card (Fin 4))⁻¹ = 1 / 2 := by norm_num
  refine svm_eq_kernelExpansion_of_margin (by norm_num) planeSample
    ⟨fun _ ↦ by norm_num, fun _ ↦ by rw [hC]⟩ fun i ↦ ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [kernelExpansion_planeSample_apply hK]
    exact (labelSign_mul_inner_planeSample_lt_one i).le
  · rw [hC] at h
    exact (lt_irrefl _ h).elim

/-- With the linear kernel on `planeSample` and `λ = 1/4`, the machine is `⟪(3/4, 1/4), ·⟫`. -/
theorem svm_planeSample_apply (hK : ∀ x y, RKHS.kernel P x y 1 = inner ℝ x y)
    (x : EuclideanSpace ℝ (Fin 2)) :
    svm P (1 / 4) planeSample x = inner ℝ !₂[3 / 4, 1 / 4] x := by
  rw [(svm_planeSample hK).1, kernelExpansion_planeSample_apply hK]

/-- With the linear kernel on `planeSample`, the only maximizer of the dual on the box
`[0, 1/2]⁴` is `(1/2, 1/2, 1/2, 1/2)`, on the upper face in every coordinate. -/
theorem isMaxOn_kernelDual_planeSample_iff (hK : ∀ x y, RKHS.kernel P x y 1 = inner ℝ x y)
    {α : Fin 4 → ℝ} (hα : α ∈ Icc 0 fun _ ↦ 1 / 2) :
    IsMaxOn (kernelDual P planeSample) (Icc 0 fun _ ↦ 1 / 2) α ↔ α = fun _ ↦ 1 / 2 := by
  have hC : (2 * (1 / 4 : ℝ) * Fintype.card (Fin 4))⁻¹ = 1 / 2 := by norm_num
  rw [← hC] at hα ⊢
  refine isMaxOn_kernelDual_iff_eq_of_margin_lt_one (by norm_num) planeSample (fun i ↦ ?_) hα
  rw [svm_planeSample_apply hK]
  exact labelSign_mul_inner_planeSample_lt_one i

/-- With the linear kernel on `planeSample`, the dual value at `(1/2, 1/2, 1/2, 1/2)` is
`27/16`. -/
theorem kernelDual_planeSample (hK : ∀ x y, RKHS.kernel P x y 1 = inner ℝ x y) :
    kernelDual P planeSample (fun _ ↦ 1 / 2) = 27 / 16 := by
  simp only [kernelDual_def, hK, Fin.sum_univ_four, planeSample, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp
  norm_num

/-- With the linear kernel on `planeSample` and `λ = 1/4`, the least value of the objective is
`27/32 = 2λ · 27/16`. -/
theorem svmObjective_svm_planeSample (hK : ∀ x y, RKHS.kernel P x y 1 = inner ℝ x y) :
    svmObjective P (1 / 4) planeSample (svm P (1 / 4) planeSample) = 27 / 32 := by
  rw [(svm_planeSample hK).2, kernelDual_planeSample hK]
  norm_num

end Linear

/-! ### Strong duality for the quadratic kernel -/

section Quadratic

/-- For `λ > 0`, a point `α` of the box `[0, C]ⁿ`, `C = (2λn)⁻¹`, whose margins satisfy
complementary slackness maximizes the dual objective on the box; the machine is then its kernel
expansion, and the least value of the objective is `2λ` times its dual value. This packages
`TauCeti.isMaxOn_kernelDual_iff_of_mem_Icc` and `TauCeti.svm_eq_kernelExpansion_of_margin`
for the computations below. -/
private theorem isMaxOn_kernelDual_of_margins (S : ι → X × Bool) (lam C : ℝ) (α : ι → ℝ)
    (hlam : 0 < lam) (hC : (2 * lam * Fintype.card ι)⁻¹ = C) (hα : α ∈ Icc 0 fun _ ↦ C)
    (hs : ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
      (α i < C → 1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1)) :
    IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α ∧ svm H lam S = kernelExpansion H S α ∧
      svmObjective H lam S (svm H lam S) = 2 * lam * kernelDual H S α := by
  subst hC
  exact ⟨(isMaxOn_kernelDual_iff_of_mem_Icc S hα).2 hs,
    svm_eq_kernelExpansion_of_margin hlam S hα hs⟩

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [RKHS ℝ P ℝ ℝ]

/-- The sample of the points `-1, 0, 1 ∈ ℝ` labelled `true, false, true`. -/
abbrev threePoints : Fin 3 → ℝ × Bool := ![(-1, true), (0, false), (1, true)]

/-- For the quadratic kernel `(1 + xy)²`, the kernel expansion of the symmetric coefficients
`(a, b, a)` on `threePoints` is `2a - b + 2az²`. -/
private theorem kernelExpansion_threePoints (hK : ∀ x y : ℝ, RKHS.kernel P x y 1 = (1 + x * y) ^ 2)
    (a b z : ℝ) : kernelExpansion P threePoints ![a, b, a] z = 2 * a - b + 2 * a * z ^ 2 := by
  simp only [kernelExpansion_apply, hK, Fin.sum_univ_three, threePoints]
  simp [labelSign_true, labelSign_false]
  ring

/-- For the quadratic kernel `(1 + xy)²`, the dual objective at the symmetric coefficients
`(a, b, a)` on `threePoints` is `2a + b - ((2a - b)² + 4a²)/2`. -/
private theorem kernelDual_threePoints (hK : ∀ x y : ℝ, RKHS.kernel P x y 1 = (1 + x * y) ^ 2)
    (a b : ℝ) :
    kernelDual P threePoints ![a, b, a] = 2 * a + b - ((2 * a - b) ^ 2 + 4 * a ^ 2) / 2 := by
  rw [kernelDual_eq_sum_sub_norm_sq, ← real_inner_self_eq_norm_sq, inner_kernelExpansion]
  simp [Fin.sum_univ_three, kernelExpansion_threePoints hK, labelSign_true, labelSign_false]
  ring

/-- For the quadratic kernel `(1 + xy)²` and the sample `threePoints`, at `λ = 1` (so `C = 1/6`)
the corner `(1/6, 1/6, 1/6)` maximizes the dual objective on the box, with value `31/72`; the
machine is `1/6 + x²/3`, and the least value of the objective is `31/36 = 2λ · 31/72`. -/
theorem svm_threePoints_one (hK : ∀ x y : ℝ, RKHS.kernel P x y 1 = (1 + x * y) ^ 2) :
    IsMaxOn (kernelDual P threePoints) (Icc 0 fun _ ↦ 1 / 6) (fun _ ↦ 1 / 6) ∧
      kernelDual P threePoints (fun _ ↦ 1 / 6) = 31 / 72 ∧
      (∀ z, svm P 1 threePoints z = 1 / 6 + z ^ 2 / 3) ∧
      svmObjective P 1 threePoints (svm P 1 threePoints) = 31 / 36 := by
  have hα : (fun _ ↦ 1 / 6 : Fin 3 → ℝ) = ![1 / 6, 1 / 6, 1 / 6] := by
    funext i; fin_cases i <;> rfl
  have hexp : ∀ z, kernelExpansion P threePoints (fun _ ↦ 1 / 6) z = 1 / 6 + z ^ 2 / 3 :=
    fun z ↦ by rw [hα, kernelExpansion_threePoints hK]; ring
  have hdual : kernelDual P threePoints (fun _ ↦ 1 / 6) = 31 / 72 := by
    rw [hα, kernelDual_threePoints hK]; norm_num
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := P) threePoints 1 (1 / 6)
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
    (hK : ∀ x y : ℝ, RKHS.kernel P x y 1 = (1 + x * y) ^ 2) :
    IsMaxOn (kernelDual P threePoints) (Icc 0 fun _ ↦ 2 / 3) ![5 / 12, 2 / 3, 5 / 12] ∧
      kernelDual P threePoints ![5 / 12, 2 / 3, 5 / 12] = 41 / 36 ∧
      (∀ z, svm P (1 / 4) threePoints z = 1 / 6 + 5 * z ^ 2 / 6) ∧
      svmObjective P (1 / 4) threePoints (svm P (1 / 4) threePoints) = 41 / 72 := by
  have hexp : ∀ z, kernelExpansion P threePoints ![5 / 12, 2 / 3, 5 / 12] z =
      1 / 6 + 5 * z ^ 2 / 6 := fun z ↦ by rw [kernelExpansion_threePoints hK]; ring
  have hdual : kernelDual P threePoints ![5 / 12, 2 / 3, 5 / 12] = 41 / 36 := by
    rw [kernelDual_threePoints hK]; norm_num
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := P) threePoints (1 / 4) (2 / 3)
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
    (hK : ∀ x y : ℝ, RKHS.kernel P x y 1 = (1 + x * y) ^ 2) :
    IsMaxOn (kernelDual P threePoints) (Icc 0 fun _ ↦ 8 / 3) ![11 / 12, 8 / 3, 11 / 12] ∧
      kernelDual P threePoints ![11 / 12, 8 / 3, 11 / 12] = 89 / 36 ∧
      (∀ z, svm P (1 / 16) threePoints z = -5 / 6 + 11 * z ^ 2 / 6) ∧
      svmObjective P (1 / 16) threePoints (svm P (1 / 16) threePoints) = 89 / 288 := by
  have hexp : ∀ z, kernelExpansion P threePoints ![11 / 12, 8 / 3, 11 / 12] z =
      -5 / 6 + 11 * z ^ 2 / 6 := fun z ↦ by rw [kernelExpansion_threePoints hK]; ring
  have hdual : kernelDual P threePoints ![11 / 12, 8 / 3, 11 / 12] = 89 / 36 := by
    rw [kernelDual_threePoints hK]; norm_num
  obtain ⟨hmax, hsvm, hval⟩ := isMaxOn_kernelDual_of_margins (H := P) threePoints (1 / 16) (8 / 3)
    ![11 / 12, 8 / 3, 11 / 12] (by norm_num) (by norm_num)
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩ fun i ↦ by
      rw [hexp]
      fin_cases i <;> norm_num [labelSign_true, labelSign_false]
  exact ⟨hmax, hdual, fun z ↦ by rw [hsvm, hexp], by rw [hval, hdual]; norm_num⟩

end Quadratic

/-! ### The examples in the spaces of the linear and quadratic kernels -/

section Instances

/-- The machine of `svm_planeSample_apply`, in the space of the linear kernel on `ℝ²`. -/
example (z : EuclideanSpace ℝ (Fin 2)) :
    svm (LinearKernelSpace ℝ (EuclideanSpace ℝ (Fin 2))) (1 / 4) planeSample z =
      inner ℝ !₂[3 / 4, 1 / 4] z :=
  svm_planeSample_apply (kernel_linearKernelSpace ℝ _) z

/-- The machine of `svm_pair` for two copies of `1 ∈ ℝ` labelled `true`, in the space of the
linear kernel on `ℝ`. -/
example : svm (LinearKernelSpace ℝ ℝ) (1 / 4) (fun _ : Fin 2 ↦ ((1 : ℝ), true)) =
    RKHS.kerFun (LinearKernelSpace ℝ ℝ) 1 1 := by
  simpa using svm_pair (H := LinearKernelSpace ℝ ℝ) (x := 1)
    ((kernel_linearKernelSpace ℝ ℝ 1 1).trans (by simp)) true

/-- The machine of `svm_single_one`, trained on the point `1 ∈ ℝ`, in the space of the linear
kernel on `ℝ`. -/
example : svm (LinearKernelSpace ℝ ℝ) 1 (fun _ : Fin 1 ↦ ((1 : ℝ), true)) =
    (1 / 2 : ℝ) • RKHS.kerFun (LinearKernelSpace ℝ ℝ) 1 1 :=
  (svm_single_one ((kernel_linearKernelSpace ℝ ℝ 1 1).trans (by simp))).1

/-- The machine of `svm_eq_zero_of_kernel_eq_zero`, in the space of the linear kernel on `ℝ`,
which vanishes at the origin, for a sample all of whose points are the origin. -/
example (S : ι → ℝ × Bool) (hS : ∀ i, (S i).1 = 0) {lam : ℝ} (hlam : 0 < lam) :
    svm (LinearKernelSpace ℝ ℝ) lam S = 0 :=
  svm_eq_zero_of_kernel_eq_zero (fun i ↦ by
    rw [kernel_linearKernelSpace, hS i, inner_zero_left]) hlam

/-- The least value of `svm_threePoints_one_div_sixteen`, in the Kolmogorov space of the quadratic
kernel on `ℝ`. -/
example :
    svmObjective (posSemidef_polynomialKernel (E := ℝ) zero_le_one 2).KolmogorovSpace (1 / 16)
      threePoints
      (svm (posSemidef_polynomialKernel (E := ℝ) zero_le_one 2).KolmogorovSpace (1 / 16)
        threePoints) = 89 / 288 :=
  (svm_threePoints_one_div_sixteen fun x y ↦ by simp [polynomialKernel_def, mul_comm]).2.2.2

end Instances

end TauCeti.Examples.SupportVectorMachine
