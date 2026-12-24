/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic

/-!
# Examples: the kernel support vector machine and its box-constrained dual

Small samples on which the kernel support vector machine `TauCeti.svm` and the maximizers of its
dual `TauCeti.kernelDual` on the box `[0, C]ⁿ` can be computed by hand. Each computation goes
through the complementary slackness conditions `TauCeti.isMaxOn_kernelDual_iff_of_mem_Icc` and
the box-constrained dual `TauCeti.isMaxOn_kernelDual_iff`.

* For the empty sample the objective is `λ ‖h‖²`, and the machine is `0` for `λ > 0`.
* For one point `x` with `K(x, x) = 1` and label `y`, the objective at `c y K(·, x)` is
  `max(0, 1 - c) + λ c²`, and the machine is `min(1, (2λ)⁻¹) y K(·, x)` for `λ > 0`. At `λ = 1/8`
  it is `K(·, x)`, of objective value `1/8`; at `λ = 1` it is `K(·, x)/2`, of value `3/4`. At
  `λ = 0` every `c K(·, x)` with `c ≥ 1` minimizes the objective, so the minimizer is not unique.
* If the kernel vanishes on the diagonal at every sample point, every kernel expansion is `0`, the
  only maximizer of the dual on a box is the upper corner `(C, …, C)`, the machine is `0`, the
  largest dual value is `(2λ)⁻¹` and the least value of the objective is `1`.
* For two copies of one point `x` with `K(x, x) = 1` and `λ = 1/4` (so `C = 1`), a box point
  maximizes the dual exactly when `α₀ + α₁ = 1`, while the machine is the single function
  `y K(·, x)`: the dual maximizers are not unique, only the machine is.
* If every sample point has margin less than `1` under the machine, the upper corner is the only
  maximizer of the dual on the box (`isMaxOn_kernelDual_iff_eq_of_margin_lt_one`).
* With the linear kernel `⟪x, y⟫` on `ℝ²` (`LinearKernelSpace`), the points `(1, 0)` and
  `(0, 1)` labelled `true`, `(-1, 0)` and `(1/2, 1/2)` labelled `false`, and `λ = 1/4` (so
  `C = 1/2`), the only dual maximizer is `(1/2, 1/2, 1/2, 1/2)`, the machine is
  `⟪(3/4, 1/4), ·⟫`, the largest dual value is `27/16` and the least value of the objective is
  `27/32 = 2λ · 27/16`.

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

/-! ### The empty sample -/

section Empty

variable [RKHS ℝ H X ℝ] [IsEmpty ι]

/-- For the empty sample the objective is `λ ‖h‖²`. -/
theorem svmObjective_of_isEmpty (lam : ℝ) (S : ι → X × Bool) (h : H) :
    svmObjective H lam S h = lam * ‖h‖ ^ 2 := by
  simp [svmObjective_def]

/-- For the empty sample and `λ > 0` the machine is `0`. -/
theorem svm_of_isEmpty [CompleteSpace H] {lam : ℝ} (hlam : 0 < lam) (S : ι → X × Bool) :
    svm H lam S = 0 := by
  refine ((isMinOn_svmObjective_iff hlam S).1 (isMinOn_univ_iff.2 fun h ↦ ?_)).symm
  rw [svmObjective_of_isEmpty, svmObjective_of_isEmpty, norm_zero]
  nlinarith [sq_nonneg ‖h‖]

end Empty

variable [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- A dual point satisfying complementary slackness on the box `[0, (2λn)⁻¹]ⁿ` gives the
machine as its kernel expansion, with least objective value `2λ` times its dual value. -/
private theorem svm_eq_kernelExpansion_of_margin {lam : ℝ} (hlam : 0 < lam)
    (S : ι → X × Bool) {α : ι → ℝ} (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
    (hs : ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
      (α i < (2 * lam * Fintype.card ι)⁻¹ →
        1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1)) :
    svm H lam S = kernelExpansion H S α ∧
      svmObjective H lam S (svm H lam S) = 2 * lam * kernelDual H S α := by
  have h := ((isMaxOn_kernelDual_iff lam hlam S).2 α hα).2
    ((isMaxOn_kernelDual_iff_of_mem_Icc S hα).2 hs)
  rwa [← kernelExpansion_def] at h

/-! ### One sample point -/

section Single

variable {x : X}

/-- For one point `x` with `K(x, x) = 1` and label `y`, the objective at `c y K(·, x)` is
`max(0, 1 - c) + λ c²`. -/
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

/-- For one point `x` with `K(x, x) = 1` and label `y`, and `λ > 0`, the machine is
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

/-- For one point `x` with `K(x, x) = 1` and label `true`, at `λ = 0` every `c K(·, x)` with
`c ≥ 1` minimizes the objective. -/
theorem isMinOn_svmObjective_zero_single (hx : RKHS.kernel H x x 1 = 1) {c : ℝ} (hc : 1 ≤ c) :
    IsMinOn (svmObjective H 0 fun _ : Fin 1 ↦ (x, true)) univ (c • RKHS.kerFun H x 1) := by
  refine isMinOn_univ_iff.2 fun h ↦ ?_
  have e := svmObjective_single_smul_kerFun hx 0 c true
  rw [labelSign_true, mul_one] at e
  rw [e, max_eq_left (by linarith), zero_mul, add_zero, svmObjective_def, zero_mul, add_zero]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Nat.cast_nonneg _)

/-- For one point `x` with `K(x, x) = 1` and label `true`, at `λ = 0` the objective does not have
a unique minimizer. -/
theorem not_existsUnique_isMinOn_svmObjective_zero_single (hx : RKHS.kernel H x x 1 = 1) :
    ¬∃! h : H, IsMinOn (svmObjective H 0 fun _ : Fin 1 ↦ (x, true)) univ h := by
  rintro ⟨h, -, huniq⟩
  have e := congrArg (fun f : H ↦ f x)
    ((huniq _ (isMinOn_svmObjective_zero_single hx le_rfl)).trans
      (huniq _ (isMinOn_svmObjective_zero_single hx one_le_two)).symm)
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

/-- If the kernel vanishes on the diagonal at every sample point, the only maximizer of the dual on
the box `[0, C]ⁿ` is its upper corner `(C, …, C)`. -/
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

/-- If the kernel vanishes on the diagonal at every sample point, the machine is `0`. -/
theorem svm_eq_zero_of_kernel_eq_zero (hK : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) {lam : ℝ}
    (hlam : 0 < lam) : svm H lam S = 0 := by
  obtain ⟨α, hα, hmax⟩ := ((isMaxOn_kernelDual_iff (H := H) lam hlam S).1)
  rw [(((isMaxOn_kernelDual_iff lam hlam S).2 α hα).2 hmax).1, ← kernelExpansion_def,
    kernelExpansion_eq_zero_of_kernel_eq_zero hK]

/-- If the kernel vanishes on the diagonal at every sample point of a nonempty sample, the dual
value at the upper corner of the box `[0, (2λn)⁻¹]ⁿ` is `(2λ)⁻¹`. -/
theorem kernelDual_const_of_kernel_eq_zero [Nonempty ι]
    (hK : ∀ i, RKHS.kernel H (S i).1 (S i).1 1 = 0) (lam : ℝ) :
    kernelDual H S (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) = (2 * lam)⁻¹ := by
  rw [kernelDual_eq_sum_sub_norm_sq, kernelExpansion_eq_zero_of_kernel_eq_zero hK, norm_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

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

/-- For two copies of one point `x` with `K(x, x) = 1` and label `y`, at `λ = 1/4` the machine is
`y K(·, x)`. -/
theorem svm_pair (hx : RKHS.kernel H x x 1 = 1) (b : Bool) :
    svm H (1 / 4) (fun _ : Fin 2 ↦ (x, b)) = labelSign b • RKHS.kerFun H x 1 := by
  have hC : (2 * (1 / 4 : ℝ) * Fintype.card (Fin 2))⁻¹ = 1 := by norm_num
  have h := (svm_eq_kernelExpansion_of_margin (H := H) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun _ : Fin 2 ↦ (x, b)) (α := fun _ ↦ 1 / 2)
    ⟨fun _ ↦ by norm_num, fun _ ↦ by rw [hC]; norm_num⟩ fun i ↦ ?_).1
  · rw [h, kernelExpansion_def, Fin.sum_univ_two, ← add_smul]
    congr 1
    ring
  · rw [hC, labelSign_mul_kernelExpansion_pair hx]
    norm_num

/-- For two copies of one point `x` with `K(x, x) = 1`, the dual has several maximizers on the box
`[0, 1]²`, namely `(1, 0)` and `(0, 1)`. -/
theorem not_existsUnique_isMaxOn_kernelDual_pair (hx : RKHS.kernel H x x 1 = 1) (b : Bool) :
    ¬∃! α : Fin 2 → ℝ, α ∈ Icc 0 (fun _ ↦ 1) ∧
      IsMaxOn (kernelDual H fun _ : Fin 2 ↦ (x, b)) (Icc 0 fun _ ↦ 1) α := by
  have hmem (i : Fin 2) : (Pi.single i 1 : Fin 2 → ℝ) ∈ Icc 0 fun _ ↦ 1 :=
    ⟨Pi.single_nonneg.2 zero_le_one, fun j ↦ by
      rcases eq_or_ne j i with rfl | h <;> simp [*]⟩
  rintro ⟨α, -, huniq⟩
  have e := (huniq _ ⟨hmem 0, (isMaxOn_kernelDual_pair_iff hx b (hmem 0)).2 (by simp)⟩).trans
    (huniq _ ⟨hmem 1, (isMaxOn_kernelDual_pair_iff hx b (hmem 1)).2 (by simp)⟩).symm
  simpa using congrFun e 0

end Pair

/-! ### Margins less than one -/

/-- If every sample point has margin less than `1` under the machine, the upper corner
`(C, …, C)` of the box `[0, C]ⁿ`, `C = (2λn)⁻¹`, is the only maximizer of the dual on the box. -/
theorem isMaxOn_kernelDual_iff_eq_of_margin_lt_one {lam : ℝ} (hlam : 0 < lam)
    (S : ι → X × Bool) (hm : ∀ i, labelSign (S i).2 * svm H lam S (S i).1 < 1) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :
    IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α ↔
      α = fun _ ↦ (2 * lam * Fintype.card ι)⁻¹ := by
  have key {β : ι → ℝ} (hβ : β ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
      (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) β) :
      β = fun _ ↦ (2 * lam * Fintype.card ι)⁻¹ := by
    have hsvm := (((isMaxOn_kernelDual_iff lam hlam S).2 β hβ).2 hmax).1
    rw [← kernelExpansion_def] at hsvm
    have hs := (isMaxOn_kernelDual_iff_of_mem_Icc S hβ).1 hmax
    refine funext fun i ↦ (hβ.2 i).antisymm (not_lt.1 fun h ↦ ?_)
    have := (hs i).2 h
    rw [← hsvm] at this
    linarith [hm i]
  refine ⟨key hα, ?_⟩
  rintro rfl
  obtain ⟨β, hβ, hmax⟩ := (isMaxOn_kernelDual_iff (H := H) lam hlam S).1
  exact key hβ hmax ▸ hmax

/-! ### Four points of the plane with the linear kernel -/

section Linear

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear kernel `⟪x, y⟫`, the Gram matrix of the identity, is positive semidefinite. -/
instance : Fact (positiveDefiniteKernelOperator fun x y : E ↦ inner ℝ x y).PosSemidef :=
  ⟨posSemidef_positiveDefiniteKernelOperator (Matrix.posSemidef_gram ℝ (id : E → E))⟩

/-- The reproducing-kernel Hilbert space of the linear kernel `⟪x, y⟫` on a real inner product
space `E`, built by Mathlib's `RKHS.OfKernel`. -/
noncomputable abbrev LinearKernelSpace :=
  RKHS.OfKernel (positiveDefiniteKernelOperator fun x y : E ↦ inner ℝ x y)

/-- The kernel of `LinearKernelSpace E` is the linear kernel. -/
theorem kernel_linearKernelSpace (x y : E) :
    RKHS.kernel (LinearKernelSpace E) x y 1 = inner ℝ x y := by
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

/-- The sample `((1, 0), true)`, `((0, 1), true)`, `((-1, 0), false)`, `((1/2, 1/2), false)` in
the plane. -/
noncomputable def planeSample : Fin 4 → EuclideanSpace ℝ (Fin 2) × Bool :=
  ![(!₂[1, 0], true), (!₂[0, 1], true), (!₂[-1, 0], false), (!₂[1 / 2, 1 / 2], false)]

/-- The kernel expansion of `(1/2, 1/2, 1/2, 1/2)` on `planeSample` is `⟪(3/4, 1/4), ·⟫`. -/
private theorem kernelExpansion_planeSample_apply (x : EuclideanSpace ℝ (Fin 2)) :
    kernelExpansion (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) planeSample
      (fun _ ↦ 1 / 2) x = inner ℝ !₂[3 / 4, 1 / 4] x := by
  simp only [kernelExpansion_apply, kernel_linearKernelSpace, Fin.sum_univ_four, planeSample,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

/-- With the linear kernel on `planeSample` and `λ = 1/4`, the machine is `⟪(3/4, 1/4), ·⟫`, and
the least value of the objective is `2λ` times the dual value at `(1/2, 1/2, 1/2, 1/2)`. -/
private theorem svm_planeSample :
    svm (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) (1 / 4) planeSample =
        kernelExpansion (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) planeSample
          (fun _ ↦ 1 / 2) ∧
      svmObjective (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) (1 / 4) planeSample
          (svm (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) (1 / 4) planeSample) =
        2 * (1 / 4) * kernelDual (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) planeSample
          (fun _ ↦ 1 / 2) := by
  have hC : (2 * (1 / 4 : ℝ) * Fintype.card (Fin 4))⁻¹ = 1 / 2 := by norm_num
  refine svm_eq_kernelExpansion_of_margin (by norm_num) planeSample
    ⟨fun _ ↦ by norm_num, fun _ ↦ by rw [hC]⟩ fun i ↦ ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [kernelExpansion_planeSample_apply]
    fin_cases i <;> simp [planeSample, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hC] at h
    exact (lt_irrefl _ h).elim

/-- With the linear kernel on `planeSample` and `λ = 1/4`, the machine is `⟪(3/4, 1/4), ·⟫`. -/
theorem svm_planeSample_apply (x : EuclideanSpace ℝ (Fin 2)) :
    svm (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) (1 / 4) planeSample x =
      inner ℝ !₂[3 / 4, 1 / 4] x := by
  rw [svm_planeSample.1, kernelExpansion_planeSample_apply]

/-- With the linear kernel on `planeSample`, the only maximizer of the dual on the box
`[0, 1/2]⁴` is `(1/2, 1/2, 1/2, 1/2)`, on the upper face in every coordinate. -/
theorem isMaxOn_kernelDual_planeSample_iff {α : Fin 4 → ℝ} (hα : α ∈ Icc 0 fun _ ↦ 1 / 2) :
    IsMaxOn (kernelDual (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) planeSample)
      (Icc 0 fun _ ↦ 1 / 2) α ↔ α = fun _ ↦ 1 / 2 := by
  have hC : (2 * (1 / 4 : ℝ) * Fintype.card (Fin 4))⁻¹ = 1 / 2 := by norm_num
  rw [← hC] at hα ⊢
  refine isMaxOn_kernelDual_iff_eq_of_margin_lt_one (by norm_num) planeSample (fun i ↦ ?_) hα
  rw [svm_planeSample_apply]
  fin_cases i <;> simp [planeSample, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num

/-- With the linear kernel on `planeSample`, the dual value at `(1/2, 1/2, 1/2, 1/2)` is
`27/16`. -/
theorem kernelDual_planeSample :
    kernelDual (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) planeSample (fun _ ↦ 1 / 2) =
      27 / 16 := by
  simp only [kernelDual_def, kernel_linearKernelSpace, Fin.sum_univ_four, planeSample,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp
  norm_num

/-- With the linear kernel on `planeSample` and `λ = 1/4`, the least value of the objective is
`27/32 = 2λ · 27/16`. -/
theorem svmObjective_svm_planeSample :
    svmObjective (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) (1 / 4) planeSample
      (svm (LinearKernelSpace (EuclideanSpace ℝ (Fin 2))) (1 / 4) planeSample) = 27 / 32 := by
  rw [svm_planeSample.2, kernelDual_planeSample]
  norm_num

end Linear

end TauCeti.Examples.SupportVectorMachine
