/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.InformationComplexity.Basic
public import TauCeti.NumericalAnalysis.InformationComplexity.Tractability
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.WorstCaseError
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.Moments.Variance

/-!
# Tractability of integration in weighted anchored spaces

Integration over the unit cube `[0, 1]^s` is a linear problem on the unit ball of a reproducing
kernel Hilbert space `H` of real functions on the cube. An algorithm may use `n` function values and
combine them in any way, also nonlinearly. The *complexity of integration* `n(s, ε)` is the least
number of function values with which some algorithm has worst-case error at most `ε`.

If the kernel vectors `x ↦ K(·, x)` are square integrable, then `n` function values suffice for the
error `ε` as soon as `∫ K(x, x) dx ≤ n ε ^ 2`
(`TauCeti.informationComplexity_cubeIntegral_le`). The bound is reached by equal-weight rules: the
error functional of such a rule is the difference of the mean of the kernel vectors over the cube
and their average over the points, so for independent uniform points its squared norm has mean at
most `(∫ K(x, x) dx) / n`, and some points do at least as well as the mean.

For the anchored kernel `∏ⱼ (1 + γⱼ η_c(xⱼ, yⱼ))` this gives
`n(s, ε) ≤ ⌈exp (max |c| |1 - c| * ∑_{j < s} γⱼ) / ε ^ 2⌉`. So the problem is strongly polynomially
tractable if `∑ⱼ γⱼ < ∞`, and polynomially tractable if `∑_{j < s} γⱼ` is bounded by a multiple of
`log (s + 1)`. The weights are then nonnegative without assuming it, because the kernels are
reproducing kernels, and the anchor may be any real number.

## Main definitions

* `TauCeti.cubeIntegral H`: the functional `f ↦ ∫ f` over the unit cube on `H`.
* `TauCeti.standardInformation H`: the class of the point evaluations on `H`.
* `TauCeti.integrationComplexity H s ε`: the number of function values needed for the error `ε` in
  the space `H s` of functions on `[0, 1]^s`.

## Main results

* `TauCeti.exists_worstCaseError_sq_le`: an equal-weight rule with
  `e(P) ^ 2 ≤ (∫ K(x, x) dx) / n`.
* `TauCeti.informationComplexity_cubeIntegral_le_of_worstCaseError_le`: an equal-weight rule with
  `n` points and worst-case error at most `ε` gives `n(ε) ≤ n`.
* `TauCeti.informationComplexity_cubeIntegral_le`: `n(ε) ≤ n` if
  `∫ K(x, x) dx ≤ n ε ^ 2`.
* `TauCeti.anchoredEta_self`, `TauCeti.anchoredEta_eq_max_add_max`,
  `TauCeti.continuous_anchoredEta`, `TauCeti.continuous_anchoredKernel`,
  `TauCeti.anchoredKernel_self_le`: the diagonal and the continuity of the anchored kernels.
* `TauCeti.integrationComplexity_le_of_anchoredKernel`: the bound for the anchored kernel.
* `TauCeti.isStronglyPolynomiallyTractable_anchored_of_summable`,
  `TauCeti.isPolynomiallyTractable_anchored_of_sum_le_log`: the two sufficient conditions.

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Lemma 4.2, p. 184, §4.5, p. 186, and Theorems 4.5 and 4.6,
  p. 187.
* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, (4.49), p. 148.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Integration with function values -/

section Definitions

variable {s : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Cube s) ℝ]

/-- The integration functional `f ↦ ∫ f` over the unit cube, on a space `H` of functions on the
cube. It is `0` at a function that is not integrable. -/
noncomputable def cubeIntegral : H → ℝ :=
  fun f ↦ ∫ x, f x

/-- The defining formula of `cubeIntegral`. -/
@[simp]
theorem cubeIntegral_apply (f : H) : cubeIntegral H f = ∫ x, f x :=
  (rfl)

/-- Standard information on a space `H` of functions on the unit cube: the class of the point
evaluations `f ↦ f x`. -/
noncomputable def standardInformation : Set (StrongDual ℝ H) :=
  Set.range (RKHS.eval H)

variable {H}

/-- A functional belongs to the standard information if it is the evaluation at some point. -/
theorem mem_standardInformation_iff {L : StrongDual ℝ H} :
    L ∈ standardInformation H ↔ ∃ x, RKHS.eval H x = L :=
  Iff.rfl

/-- The point evaluations belong to the standard information. -/
@[simp]
theorem eval_mem_standardInformation (x : Cube s) : RKHS.eval H x ∈ standardInformation H :=
  mem_standardInformation_iff.mpr ⟨x, rfl⟩

variable (H)

/-- The initial error of integration on the unit ball of `H` is `initialIntegrationError H`. -/
@[simp]
theorem initialError_cubeIntegral :
    initialError (cubeIntegral H) (Metric.closedBall 0 1) = initialIntegrationError H := by
  simp [initialError_def, initialIntegrationError_def]

/-- The worst-case error of the equal-weight rule on the points `P i`, as an algorithm that uses the
values at these points, is `worstCaseError H P`. -/
theorem algorithmError_cubeIntegral_eval {n : ℕ} (P : Fin n → Cube s) :
    algorithmError (cubeIntegral H) (Metric.closedBall 0 1) (fun i ↦ RKHS.eval H (P i))
      (fun y ↦ (∑ i, y i) / n) = worstCaseError H P := by
  simp [algorithmError_def, worstCaseError_def, qmcRule_def]

variable {H} in
/-- An equal-weight rule with `n` points and worst-case error at most `ε` shows that `n` function
values suffice for the error `ε`. -/
theorem informationComplexity_cubeIntegral_le_of_worstCaseError_le {n : ℕ} {P : Fin n → Cube s}
    {ε : ℝ≥0∞} (hP : worstCaseError H P ≤ ε) :
    informationComplexity (cubeIntegral H) (Metric.closedBall 0 1) (standardInformation H) ε ≤ n :=
  informationComplexity_le (fun i ↦ eval_mem_standardInformation (P i))
    ((algorithmError_cubeIntegral_eval H P).trans_le hP)

end Definitions

/-! ### Upper bounds from the diagonal of the kernel -/

section Diagonal

variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Cube s) ℝ]

/-- The variance of the kernel vectors over the cube is `∫ K(x, x) dx` minus the squared norm of
their mean. -/
private theorem integral_norm_kerFun_sub_sq
    (hK : MemLp (fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ)) 2) :
    ∫ x : Cube s, ‖RKHS.kerFun H x (1 : ℝ) - ∫ y, RKHS.kerFun H y (1 : ℝ)‖ ^ 2 =
      (∫ x, RKHS.kernel H x x 1) - ‖∫ x : Cube s, RKHS.kerFun H x (1 : ℝ)‖ ^ 2 := by
  rw [hK.integral_norm_sub_integral_sq]
  simp [RKHS.kernel_self_one_eq_norm_sq]

/-- **Equal-weight rules with squared error of order `1 / n`.** In a reproducing kernel Hilbert
space on the unit cube whose kernel vectors are square integrable, for every `n ≥ 1` there are `n`
points, repetitions allowed, with `e(P) ^ 2 ≤ (∫ K(x, x) dx) / n`. -/
theorem exists_worstCaseError_sq_le (hK : MemLp (fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ)) 2)
    {n : ℕ} (hn : 0 < n) :
    ∃ P : Fin n → Cube s,
      worstCaseError H P ^ 2 ≤ ENNReal.ofReal ((∫ x, RKHS.kernel H x x 1) / n) := by
  borelize H
  have : NeZero n := ⟨hn.ne'⟩
  set Z : Cube s → H := fun x ↦ RKHS.kerFun H x (1 : ℝ)
  let μ : Measure (Fin n → Cube s) := Measure.pi fun _ ↦ volume
  -- The mean over random points of the squared error is the variance of `Z` divided by `n`.
  have hmean : ∫ P, ‖finiteMean ℝ (fun i ↦ Z (P i)) - ∫ x, Z x‖ ^ 2 ∂μ ≤
      (∫ x, RKHS.kernel H x x 1) / n := by
    refine (integral_norm_finiteMean_sub_sq_le_of_forall_le
      (X := fun (i : Fin n) (P : Fin n → Cube s) ↦ Z (P i))
      (fun i ↦ hK.comp_measurePreserving (measurePreserving_eval _ i))
      (fun i ↦ integral_comp_eval hK.aestronglyMeasurable)
      (fun i j hij ↦ (iIndepFun_pi fun _ ↦ hK.aestronglyMeasurable.aemeasurable).indepFun hij)
      fun i ↦ ?_).trans_eq (by rw [Fintype.card_fin])
    refine (integral_comp_eval (μ := fun _ : Fin n ↦ (volume : Measure (Cube s)))
      (f := fun x ↦ ‖Z x - ∫ y, Z y‖ ^ 2)
      ((hK.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)).trans_le ?_
    exact (integral_norm_kerFun_sub_sq hK).trans_le (sub_le_self _ (sq_nonneg _))
  have hdev := (hK.finiteMean_pi (ι := Fin n)).sub (memLp_const (∫ x, Z x))
  obtain ⟨P, hP⟩ := exists_le_integral (μ := μ)
    ((memLp_two_iff_integrable_sq_norm hdev.aestronglyMeasurable).1 hdev)
  refine ⟨P, ?_⟩
  rw [worstCaseError_eq_enorm_integral_kerFun_sub H (hK.integrable one_le_two), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), norm_sub_rev]
  simpa [finiteMean_eq_inv_smul_sum] using ENNReal.ofReal_le_ofReal (hP.trans hmean)

/-- **The complexity of integration from the diagonal of the kernel.** In a reproducing kernel
Hilbert space on the unit cube whose kernel vectors are square integrable, `n` function values
suffice for the error `ε` if `∫ K(x, x) dx ≤ n * ε ^ 2`. -/
theorem informationComplexity_cubeIntegral_le
    (hK : MemLp (fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ)) 2) {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : ∫ x, RKHS.kernel H x x 1 ≤ n * ε ^ 2) :
    informationComplexity (cubeIntegral H) (Metric.closedBall 0 1) (standardInformation H)
      (ENNReal.ofReal ε) ≤ n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · -- Then `∫ K(x, x) dx = 0`, so the mean of the kernel vectors vanishes.
    refine informationComplexity_cubeIntegral_le_of_worstCaseError_le (P := Fin.elim0) ?_
    have hvar := integral_norm_kerFun_sub_sq hK
    have hvar₀ : 0 ≤ ∫ x : Cube s, ‖RKHS.kerFun H x (1 : ℝ) - ∫ y, RKHS.kerFun H y (1 : ℝ)‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Nat.cast_zero, zero_mul] at hnε
    have hzero : ‖∫ x : Cube s, RKHS.kerFun H x (1 : ℝ)‖ ^ 2 ≤ 0 := by linarith
    rw [worstCaseError_eq_enorm_integral_kerFun_sub H (hK.integrable one_le_two)]
    simp [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hzero.antisymm (sq_nonneg _)))]
  obtain ⟨P, hP⟩ := exists_worstCaseError_sq_le hK hn
  refine informationComplexity_cubeIntegral_le_of_worstCaseError_le (P := P) ?_
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow hε]
  exact hP.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀' (Nat.cast_pos.2 hn)).2 hnε))

end Diagonal

/-! ### The anchored kernel -/

/-- On the diagonal the anchored kernel in one variable is the distance to the anchor. -/
@[simp]
theorem anchoredEta_self (c x : ℝ) : anchoredEta c x x = |x - c| := by
  rw [anchoredEta_eq_volume_real, Set.inter_self, measureReal_def, Real.volume_uIoc,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The anchored kernel in one variable is
`η_c(x, y) = max(min(x, y) - c, 0) + max(c - max(x, y), 0)` for all `x`, `y` and `c`. -/
theorem anchoredEta_eq_max_add_max (c x y : ℝ) :
    anchoredEta c x y = max (min x y - c) 0 + max (c - max x y) 0 := by
  rw [anchoredEta_def]
  grind

/-- The anchored kernel in one variable is jointly continuous. -/
theorem continuous_anchoredEta (c : ℝ) : Continuous fun p : ℝ × ℝ ↦ anchoredEta c p.1 p.2 := by
  simp only [anchoredEta_eq_max_add_max]
  fun_prop

/-- The anchored kernel on the unit cube is jointly continuous, for all real weights. -/
theorem continuous_anchoredKernel (s : ℕ) (γ : ℕ → ℝ) (c : ℝ) :
    Continuous fun p : Cube s × Cube s ↦ anchoredKernel s γ c p.1 p.2 := by
  simp only [anchoredKernel_def]
  refine continuous_finsetProd _ fun j _ ↦ continuous_const.add (continuous_const.mul ?_)
  exact (continuous_anchoredEta c).comp (f := fun p : Cube s × Cube s ↦ ((p.1 j : ℝ), (p.2 j : ℝ)))
    (by fun_prop)

/-- On the diagonal the anchored kernel with nonnegative weights is at most
`exp (max |c| |1 - c| * ∑_{j < s} γⱼ)`. -/
theorem anchoredKernel_self_le {s : ℕ} {γ : ℕ → ℝ} (hγ : ∀ j < s, 0 ≤ γ j) (c : ℝ) (x : Cube s) :
    anchoredKernel s γ c x x ≤ Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j) := by
  have hdist (j : Fin s) : |(x j : ℝ) - c| ≤ max |c| |1 - c| := by
    have := unitInterval.nonneg (x j)
    have := unitInterval.le_one (x j)
    grind
  simp only [anchoredKernel_def, anchoredEta_self]
  refine (Real.prod_one_add_le_exp_sum _ fun j : Fin s ↦
    mul_nonneg (hγ j j.isLt) (abs_nonneg _)).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ ↦ (mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right (hdist j) (hγ j j.isLt))

section Anchored

variable {γ : ℕ → ℝ} {c : ℝ}

/-- If all anchored kernels with weights `γ` are reproducing kernels, then `γ` is nonnegative. -/
private theorem nonneg_of_kernel_eq_anchoredKernel {H : ℕ → Type*} [∀ s, NormedAddCommGroup (H s)]
    [∀ s, InnerProductSpace ℝ (H s)] [∀ s, CompleteSpace (H s)] [∀ s, RKHS ℝ (H s) (Cube s) ℝ]
    (hK : ∀ s, RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c)) (j : ℕ) :
    0 ≤ γ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  -- Two points that differ by `1` in coordinate `j` have kernel vectors at squared distance
  -- `γ j` times a positive product over the earlier coordinates.
  let P : ℝ := ∏ i : Fin j, (1 + γ i * |0 - c|)
  have hP : 0 < P := prod_pos fun i _ ↦
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (ih i i.isLt) (abs_nonneg _))
  let x (t : unitInterval) : Cube (j + 1) := Fin.snoc (α := fun _ ↦ unitInterval) 0 t
  have hval (t u : unitInterval) : RKHS.kernel (H (j + 1)) (x t) (x u) 1 =
      P * (1 + γ j * anchoredEta c t u) := by
    simp [hK, anchoredKernel_def, Fin.prod_univ_castSucc, x, P]
  have h := real_inner_self_nonneg
    (x := RKHS.kerFun (H (j + 1)) (x 1) (1 : ℝ) - RKHS.kerFun (H (j + 1)) (x 0) (1 : ℝ))
  simp only [inner_sub_left, inner_sub_right, RKHS.inner_kerFun_one_kerFun_one, hval] at h
  have h01 : anchoredEta c 1 1 - anchoredEta c 1 0 -
      (anchoredEta c 0 1 - anchoredEta c 0 0) = 1 := by
    simp only [anchoredEta_def]
    grind
  have hγP : 0 ≤ P * γ j := by
    calc 0 ≤ _ := h
      _ = P * γ j * (anchoredEta c 1 1 - anchoredEta c 1 0 -
          (anchoredEta c 0 1 - anchoredEta c 0 0)) := by
        simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
        ring
      _ = P * γ j := by rw [h01, mul_one]
  exact nonneg_of_mul_nonneg_right hγP hP

variable (H : ℕ → Type*) [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℝ (H s)]
  [∀ s, RKHS ℝ (H s) (Cube s) ℝ]

/-- The complexity `n(s, ε)` of integration over `[0, 1]^s` with function values, for the unit ball
of the space `H s` and the absolute error `ε`. It is `⊤` if no number of function values
suffices. -/
noncomputable def integrationComplexity (s : ℕ) (ε : ℝ) : ℕ∞ :=
  informationComplexity (cubeIntegral (H s)) (Metric.closedBall 0 1) (standardInformation (H s))
    (ENNReal.ofReal ε)

/-- The defining formula of `integrationComplexity`. -/
theorem integrationComplexity_def (s : ℕ) (ε : ℝ) :
    integrationComplexity H s ε = informationComplexity (cubeIntegral (H s))
      (Metric.closedBall 0 1) (standardInformation (H s)) (ENNReal.ofReal ε) :=
  (rfl)

/-- The complexity of integration decreases as the tolerance grows. -/
theorem antitone_integrationComplexity (s : ℕ) : Antitone (integrationComplexity H s) :=
  informationComplexity_antitone.comp_monotone ENNReal.ofReal_mono

variable [∀ s, CompleteSpace (H s)] {H}

/-- **The complexity of integration for the anchored kernel** with nonnegative weights is at most
`exp (max |c| |1 - c| * ∑_{j < s} γⱼ) / ε ^ 2`, rounded up. -/
theorem integrationComplexity_le_of_anchoredKernel {s : ℕ} (hγ : ∀ j < s, 0 ≤ γ j)
    (hK : RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c))
    {ε : ℝ} (hε : 0 < ε) :
    integrationComplexity H s ε ≤
      ⌈Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j) / ε ^ 2⌉₊ := by
  have hcont : Continuous fun p : Cube s × Cube s ↦ RKHS.kernel (H s) p.1 p.2 := by
    have h (p : Cube s × Cube s) : RKHS.kernel (H s) p.1 p.2 =
        ContinuousLinearMap.mul ℝ ℝ (anchoredKernel s γ c p.1 p.2) := by
      ext
      simp [hK]
    simp_rw [h]
    exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp (continuous_anchoredKernel s γ c)
  have hcontF : Continuous fun x : Cube s ↦ RKHS.kerFun (H s) x (1 : ℝ) :=
    ((RKHS.continuous_kernel_iff_continuous_kerFun (H s)).1 hcont).clm_apply continuous_const
  refine informationComplexity_cubeIntegral_le
    (hcontF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hε.le
    (le_trans ?_ ((div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)))
  have hdiag : Continuous fun x : Cube s ↦ RKHS.kernel (H s) x x 1 :=
    (hcont.comp (continuous_id.prodMk continuous_id)).clm_apply continuous_const
  calc ∫ x, RKHS.kernel (H s) x x 1
      ≤ ∫ _ : Cube s, Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j) :=
        integral_mono (hdiag.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun x ↦ by simpa [hK] using anchoredKernel_self_le hγ c x
    _ = _ := by simp

/-- The bound of `integrationComplexity_le_of_anchoredKernel` is at most `A * ε ^ (-2) + 1` if the
exponential is at most `A`. -/
private theorem integrationComplexity_le_ofReal {s : ℕ} (hγ : ∀ j < s, 0 ≤ γ j)
    (hK : RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c))
    {A : ℝ} (hA : Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j) ≤ A) {ε : ℝ} (hε : 0 < ε) :
    (integrationComplexity H s ε : ℝ≥0∞) ≤ ENNReal.ofReal (A * ε ^ (-2 : ℝ) + 1) := by
  refine (ENat.toENNReal_le.2 (integrationComplexity_le_of_anchoredKernel hγ hK hε)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, Real.rpow_neg hε.le, Real.rpow_two,
    ← div_eq_mul_inv]
  refine ENNReal.ofReal_le_ofReal ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  gcongr

/-- **Strong polynomial tractability of integration in anchored spaces.** Let `H s` be the
reproducing kernel Hilbert space with the anchored kernel on `[0, 1]^s`, for the weights `γ` and any
real anchor. If `∑ⱼ γⱼ` converges, then integration with function values is strongly polynomially
tractable. -/
theorem isStronglyPolynomiallyTractable_anchored_of_summable
    (hK : ∀ s, RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c))
    (hγ : Summable γ) : IsStronglyPolynomiallyTractable (integrationComplexity H) := by
  have hγ₀ := nonneg_of_kernel_eq_anchoredKernel hK
  refine isStronglyPolynomiallyTractable_iff.2 ⟨Real.exp (max |c| |1 - c| * ∑' j, γ j) + 1, 2,
    by positivity, zero_le_two, fun s _ ε hε ↦
      (integrationComplexity_le_ofReal (fun j _ ↦ hγ₀ j) (hK s)
        (A := Real.exp (max |c| |1 - c| * ∑' j, γ j)) ?_ hε.1).trans
          (ENNReal.ofReal_le_ofReal ?_)⟩
  · gcongr
    exact hγ.sum_le_tsum _ fun j _ ↦ hγ₀ j
  · rw [add_one_mul]
    gcongr
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)

/-- **Polynomial tractability of integration in anchored spaces.** Let `H s` be the reproducing
kernel Hilbert space with the anchored kernel on `[0, 1]^s`, for the weights `γ` and any real
anchor. If `∑_{j < s} γⱼ ≤ C * log (s + 1)` for all `s ≥ 1`, then integration with function values
is polynomially tractable. -/
theorem isPolynomiallyTractable_anchored_of_sum_le_log
    (hK : ∀ s, RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c)) {C : ℝ}
    (hγ : ∀ s : ℕ, 1 ≤ s → ∑ j ∈ range s, γ j ≤ C * Real.log (s + 1)) :
    IsPolynomiallyTractable (integrationComplexity H) := by
  have hγ₀ := nonneg_of_kernel_eq_anchoredKernel hK
  have hC : 0 ≤ C := by
    have h := (sum_nonneg fun j _ ↦ hγ₀ j).trans (hγ 1 le_rfl)
    exact nonneg_of_mul_nonneg_left h (Real.log_pos (by norm_num))
  set q : ℝ := max |c| |1 - c| * C with hq
  have hq₀ : 0 ≤ q := by positivity
  refine isPolynomiallyTractable_iff.2 ⟨2 ^ q + 1, 2, q, by positivity, zero_le_two, hq₀,
    fun s hs ε hε ↦ ?_⟩
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  -- `exp (q * log (s + 1)) = (s + 1) ^ q ≤ (2 * s) ^ q`
  have hA : Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j) ≤ 2 ^ q * (s : ℝ) ^ q := by
    calc Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j)
        ≤ Real.exp (Real.log (s + 1) * q) := by
          rw [hq, mul_comm (Real.log _), mul_assoc]
          gcongr
          exact hγ s hs
      _ = ((s : ℝ) + 1) ^ q := (Real.rpow_def_of_pos (by positivity) q).symm
      _ ≤ (2 * (s : ℝ)) ^ q := by gcongr; linarith
      _ = 2 ^ q * (s : ℝ) ^ q := Real.mul_rpow zero_le_two (by positivity)
  refine (integrationComplexity_le_ofReal (fun j _ ↦ hγ₀ j) (hK s) hA hε.1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hε₂ : 1 ≤ ε ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)
  rw [add_one_mul (2 ^ q : ℝ), add_mul]
  gcongr
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hs' hq₀) hε₂

end Anchored

end TauCeti
