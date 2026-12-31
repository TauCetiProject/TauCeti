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

/-!
# Tractability of integration in weighted anchored spaces

We integrate real functions in the unit ball of a reproducing kernel Hilbert space `H` on
`[0, 1]^s`. Integration is linear when every function in `H` is integrable, as follows from
square integrability of the kernel vectors below. An algorithm may use `n` function values and
combine them in any way, also nonlinearly. The *complexity of integration* `n(s, ε)` is the least
number of function values with which some algorithm has worst-case error at most `max ε 0`.

If the kernel vectors `x ↦ K(·, x)` are square integrable, then `n` function values suffice for the
error `ε ≥ 0` as soon as `∫ K(x, x) dx ≤ n ε ^ 2`
(`MeasureTheory.MemLp.informationComplexity_cubeIntegral_le`). For `n ≥ 1`, the equal-weight
error functional is represented by the difference of the mean of the kernel vectors over the cube
and their average over the points, so for independent uniform points its squared norm has mean at
most `(∫ K(x, x) dx) / n`, and some points do at least as well as the mean.

For the anchored kernel `∏ⱼ (1 + γⱼ η_c(xⱼ, yⱼ))` with nonnegative weights and `ε > 0`, we get
`n(s, ε) ≤ ⌈exp (max |c| |1 - c| * ∑_{j < s} γⱼ) / ε ^ 2⌉`. So the problem is strongly polynomially
tractable if `∑ⱼ γⱼ < ∞`, and polynomially tractable if `∑_{j < s} γⱼ` is bounded by a multiple of
`log (s + 1)`. The weights are then nonnegative without assuming it, because the kernels are
reproducing kernels, and the anchor may be any real number.

## Main definitions

* `TauCeti.cubeIntegral H`: the functional `f ↦ ∫ f` over the unit cube on `H`.
* `TauCeti.standardInformation H`: the class of the point evaluations on `H`.
* `TauCeti.integrationComplexity H s ε`: the number of values needed for error `max ε 0` in
  the space `H s` of functions on `[0, 1]^s`.

## Main results

* `MeasureTheory.MemLp.exists_worstCaseError_sq_le`: for `n ≥ 1`, an equal-weight rule with
  `e(P) ^ 2 ≤ (∫ K(x, x) dx) / n`.
* `TauCeti.informationComplexity_cubeIntegral_le_of_worstCaseError_le`: an equal-weight rule with
  `n` points and worst-case error at most `ε` gives `n(ε) ≤ n`.
* `MeasureTheory.MemLp.informationComplexity_cubeIntegral_le`: `n(ε) ≤ n` if `ε ≥ 0` and
  `∫ K(x, x) dx ≤ n ε ^ 2`.
* `TauCeti.integrationComplexity_le_iff` characterizes finite budgets by points and a decoder.
* `TauCeti.integrationComplexity_le_of_anchoredKernel`: the ceiling bound for `ε > 0`.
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

open MeasureTheory Finset
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Integration with function values -/

section StandardInformation

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- Standard information on a space `H` of functions on `X`: the class of the point
evaluations `f ↦ f x`. -/
noncomputable def standardInformation : Set (StrongDual ℝ H) :=
  Set.range (RKHS.eval H)

/-- Standard information is the range of the evaluation map. -/
theorem standardInformation_def : standardInformation H = Set.range (RKHS.eval H) :=
  (rfl)

variable {H}

/-- A functional belongs to the standard information if it is the evaluation at some point. -/
theorem mem_standardInformation_iff {L : StrongDual ℝ H} :
    L ∈ standardInformation H ↔ ∃ x, RKHS.eval H x = L :=
  Iff.rfl

/-- The point evaluations belong to the standard information. -/
@[simp]
theorem eval_mem_standardInformation (x : X) : RKHS.eval H x ∈ standardInformation H :=
  mem_standardInformation_iff.mpr ⟨x, rfl⟩

end StandardInformation

section Definitions

variable {s : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Cube s) ℝ]

/-- The integration functional `f ↦ ∫ f` over the unit cube, on a space `H` of functions on the
cube. It is `0` at a function that is not integrable. -/
noncomputable def cubeIntegral : H → ℝ :=
  fun f ↦ ∫ x, f x

/-- The cube integral as a function on the reproducing kernel Hilbert space. -/
theorem cubeIntegral_def : cubeIntegral H = fun f : H ↦ ∫ x, f x :=
  (rfl)

/-- The defining formula of `cubeIntegral`. -/
@[simp]
theorem cubeIntegral_apply (f : H) : cubeIntegral H f = ∫ x, f x :=
  (rfl)

/-- The initial error of integration on the unit ball of `H` is `initialIntegrationError H`. -/
@[simp]
theorem initialError_cubeIntegral :
    initialError (cubeIntegral H) (Metric.closedBall 0 1) = initialIntegrationError H := by
  simp [initialError_def, initialIntegrationError_def]

/-- The worst-case error of the equal-weight rule on the points `P i`, as an algorithm that uses the
values at these points, is `worstCaseError H P`. -/
@[simp]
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

/-- **The complexity of integration from the diagonal of the kernel.** In a reproducing kernel
Hilbert space on the unit cube whose kernel vectors are square integrable, `n` function values
suffice for the error `ε ≥ 0` if `∫ K(x, x) dx ≤ n * ε ^ 2`. -/
theorem _root_.MeasureTheory.MemLp.informationComplexity_cubeIntegral_le
    (hK : MemLp (fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ)) 2) {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hnε : ∫ x, RKHS.kernel H x x 1 ≤ n * ε ^ 2) :
    informationComplexity (cubeIntegral H) (Metric.closedBall 0 1) (standardInformation H)
      (ENNReal.ofReal ε) ≤ n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · -- Then `∫ K(x, x) dx = 0`, so the mean of the kernel vectors vanishes.
    refine informationComplexity_cubeIntegral_le_of_worstCaseError_le (P := Fin.elim0) ?_
    have hvar := hK.integral_norm_kerFun_sub_sq
    have hvar₀ : 0 ≤ ∫ x : Cube s, ‖RKHS.kerFun H x (1 : ℝ) - ∫ y, RKHS.kerFun H y (1 : ℝ)‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Nat.cast_zero, zero_mul] at hnε
    have hzero : ‖∫ x : Cube s, RKHS.kerFun H x (1 : ℝ)‖ ^ 2 ≤ 0 := by linarith
    rw [worstCaseError_eq_enorm_integral_kerFun_sub H (hK.integrable one_le_two)]
    simp [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hzero.antisymm (sq_nonneg _)))]
  obtain ⟨P, hP⟩ := hK.exists_worstCaseError_sq_le hn
  refine informationComplexity_cubeIntegral_le_of_worstCaseError_le (P := P) ?_
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow hε]
  exact hP.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀' (Nat.cast_pos.2 hn)).2 hnε))

end Diagonal

section Anchored

variable {γ : ℕ → ℝ} {c : ℝ}

variable (H : ℕ → Type*) [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℝ (H s)]
  [∀ s, RKHS ℝ (H s) (Cube s) ℝ]

/-- The complexity `n(s, ε)` of integration over `[0, 1]^s` with function values, for the unit ball
of the space `H s` and absolute error tolerance `ε`. Negative tolerances are clipped to zero.
The complexity is `⊤` if no finite number of function values suffices. -/
noncomputable def integrationComplexity (s : ℕ) (ε : ℝ) : ℕ∞ :=
  informationComplexity (cubeIntegral (H s)) (Metric.closedBall 0 1) (standardInformation (H s))
    (ENNReal.ofReal ε)

/-- The defining formula of `integrationComplexity`. -/
theorem integrationComplexity_def (s : ℕ) (ε : ℝ) :
    integrationComplexity H s ε = informationComplexity (cubeIntegral (H s))
      (Metric.closedBall 0 1) (standardInformation (H s)) (ENNReal.ofReal ε) :=
  (rfl)

/-- The complexity of integration decreases as the tolerance grows. -/
theorem integrationComplexity_antitone (s : ℕ) : Antitone (integrationComplexity H s) :=
  informationComplexity_antitone.comp_monotone ENNReal.ofReal_mono

/-- A budget of `n` evaluations suffices exactly when some choice of at most `n` points
and an arbitrary decoder achieve the prescribed error on the unit ball. -/
theorem integrationComplexity_le_iff {s n : ℕ} {ε : ℝ} :
    integrationComplexity H s ε ≤ n ↔
      ∃ m ≤ n, ∃ P : Fin m → Cube s, ∃ φ : (Fin m → ℝ) → ℝ,
        algorithmError (cubeIntegral (H s)) (Metric.closedBall 0 1)
          (fun i ↦ RKHS.eval (H s) (P i)) φ ≤ ENNReal.ofReal ε := by
  rw [integrationComplexity_def, informationComplexity_le_iff]
  constructor
  · rintro ⟨m, hm, L, hL, φ, hφ⟩
    choose P hP using fun i ↦ mem_standardInformation_iff.mp (hL i)
    exact ⟨m, hm, P, φ, by simpa only [hP] using hφ⟩
  · rintro ⟨m, hm, P, φ, hφ⟩
    exact ⟨m, hm, _, fun i ↦ eval_mem_standardInformation (P i), φ, hφ⟩

variable {H}

/-- **The complexity of integration for the anchored kernel** with nonnegative weights is at most
`exp (max |c| |1 - c| * ∑_{j < s} γⱼ) / ε ^ 2`, rounded up, for `ε > 0`. -/
theorem integrationComplexity_le_of_anchoredKernel {s : ℕ} [CompleteSpace (H s)]
    (hγ : ∀ j < s, 0 ≤ γ j)
    (hK : RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c))
    {ε : ℝ} (hε : 0 < ε) :
    integrationComplexity H s ε ≤
      ⌈Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j) / ε ^ 2⌉₊ := by
  have hcont : Continuous fun p : Cube s × Cube s ↦ RKHS.kernel (H s) p.1 p.2 :=
    continuous_clm_apply.2 fun z ↦ by
      simpa only [hK, positiveDefiniteKernelOperator_apply] using
        (continuous_anchoredKernel s γ c).mul_const z
  have hcontF : Continuous fun x : Cube s ↦ RKHS.kerFun (H s) x (1 : ℝ) :=
    ((RKHS.continuous_kernel_iff_continuous_kerFun (H s)).1 hcont).clm_apply continuous_const
  refine MemLp.informationComplexity_cubeIntegral_le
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
private theorem integrationComplexity_le_ofReal {s : ℕ} [CompleteSpace (H s)]
    (hγ : ∀ j < s, 0 ≤ γ j)
    (hK : RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c))
    {A : ℝ} (hA : Real.exp (max |c| |1 - c| * ∑ j ∈ range s, γ j) ≤ A) {ε : ℝ} (hε : 0 < ε) :
    (integrationComplexity H s ε : ℝ≥0∞) ≤ ENNReal.ofReal (A * ε ^ (-2 : ℝ) + 1) := by
  refine (ENat.toENNReal_le.2 (integrationComplexity_le_of_anchoredKernel hγ hK hε)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, Real.rpow_neg hε.le, Real.rpow_two,
    ← div_eq_mul_inv]
  refine ENNReal.ofReal_le_ofReal ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  gcongr

variable [∀ s, CompleteSpace (H s)]

/-- **Strong polynomial tractability of integration in anchored spaces.** For `s ≥ 1`, let `H s`
have the anchored kernel on `[0, 1]^s` with weights `γ` and any real anchor.
If `∑ⱼ γⱼ` converges, then integration with function values is strongly polynomially
tractable. -/
theorem isStronglyPolynomiallyTractable_anchored_of_summable
    (hK : ∀ s, 1 ≤ s → RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c))
    (hγ : Summable γ) : IsStronglyPolynomiallyTractable (integrationComplexity H) := by
  have hγ₀ := nonneg_of_kernel_eq_anchoredKernel hK
  refine isStronglyPolynomiallyTractable_iff.2 ⟨Real.exp (max |c| |1 - c| * ∑' j, γ j) + 1, 2,
    by positivity, zero_le_two, fun s hs ε hε ↦
      (integrationComplexity_le_ofReal (fun j _ ↦ hγ₀ j) (hK s hs)
        (A := Real.exp (max |c| |1 - c| * ∑' j, γ j)) ?_ hε.1).trans
          (ENNReal.ofReal_le_ofReal ?_)⟩
  · gcongr
    exact hγ.sum_le_tsum _ fun j _ ↦ hγ₀ j
  · rw [add_one_mul]
    gcongr
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)

/-- **Polynomial tractability of integration in anchored spaces.** For `s ≥ 1`, let `H s` have
the anchored kernel on `[0, 1]^s` with weights `γ` and any real anchor.
If `∑_{j < s} γⱼ ≤ C * log (s + 1)` for all `s ≥ 1`, then integration with function values
is polynomially tractable. -/
theorem isPolynomiallyTractable_anchored_of_sum_le_log
    (hK : ∀ s, 1 ≤ s → RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c))
    {C : ℝ} (hγ : ∀ s : ℕ, 1 ≤ s → ∑ j ∈ range s, γ j ≤ C * Real.log (s + 1)) :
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
  refine (integrationComplexity_le_ofReal (fun j _ ↦ hγ₀ j) (hK s hs) hA hε.1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hε₂ : 1 ≤ ε ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)
  rw [add_one_mul (2 ^ q : ℝ), add_mul]
  gcongr
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hs' hq₀) hε₂

end Anchored

end TauCeti
