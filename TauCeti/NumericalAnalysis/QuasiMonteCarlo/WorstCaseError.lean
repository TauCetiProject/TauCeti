/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.WeightedKernel
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Probability.Moments.Sample.Mean

/-!
# The worst-case error of a quasi-Monte Carlo rule

For points `t₀, …, t_{n-1}` of the unit cube `[0, 1]^s`, the equal-weight rule
`Qₙ(f) = n⁻¹ ∑ᵢ f(tᵢ)` approximates the integral `I(f) = ∫ f` over the cube. In a reproducing
kernel Hilbert space `H` of real functions on the cube, its worst-case error is
`e(P) = sup_{‖f‖ ≤ 1} |I(f) - Qₙ(f)|` and the initial error is `e₀ = sup_{‖f‖ ≤ 1} |I(f)|`, both
in `ℝ≥0∞`.

If the kernel vectors `x ↦ K(·, x)` are Bochner integrable, for instance if the kernel is
continuous, the error functional `I - Qₙ` is represented by
`g = ∫ K(·, x) dx - n⁻¹ ∑ᵢ K(·, tᵢ)`, so `e(P) = ‖g‖`, and expanding `‖g‖²` with the reproducing
property gives
`e(P)² = ∫∫ K - (2/n) ∑ᵢ ∫ K(tᵢ, y) dy + n⁻² ∑ᵢ ∑ₗ K(tᵢ, tₗ)` and `e₀² = ∫∫ K`.
For `n = 0` the rule is `0` and the first formula reduces to the second.

## Main definitions

* `TauCeti.qmcRule P f`: the equal-weight rule `n⁻¹ ∑ᵢ f(P i)`.
* `TauCeti.worstCaseError H P`: the worst-case error of the rule on `P` in `H`.
* `TauCeti.initialIntegrationError H`: the initial error of integration in `H`.

## Main results

* `TauCeti.worstCaseError_sq_eq_of_integrable`: the squared worst-case error formula, for a
  space whose kernel vectors are Bochner integrable.
* `TauCeti.worstCaseError_sq_eq`: the formulas for `e(P)²` and `e₀²` for a jointly continuous
  scalar kernel `k`.
* `MeasureTheory.MemLp.exists_worstCaseError_sq_le` gives an equal-weight rule for every
  `n ≥ 1` when the kernel vectors are square integrable.

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Definition 3.4 and Theorem 3.5, (3.9)–(3.10), p. 169,
  and Lemma 4.2, p. 184.
-/

public section

open MeasureTheory Finset
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {s n : ℕ}

/-- The equal-weight rule `Qₙ(f) = n⁻¹ ∑ᵢ f(P i)` on the points `P i`; it is `0` for `n = 0`. -/
noncomputable def qmcRule {X : Type*} (P : Fin n → X) (f : X → ℝ) : ℝ :=
  (∑ i, f (P i)) / n

/-- The defining formula of `qmcRule`. -/
theorem qmcRule_def {X : Type*} (P : Fin n → X) (f : X → ℝ) :
    qmcRule P f = (∑ i, f (P i)) / n :=
  (rfl)

/-- The rule on no points is `0`. -/
@[simp]
theorem qmcRule_fin_zero {X : Type*} (P : Fin 0 → X) (f : X → ℝ) : qmcRule P f = 0 := by
  simp [qmcRule_def]

/-- The equal-weight rule commutes with scalar multiplication. -/
@[simp]
theorem qmcRule_smul {X : Type*} (P : Fin n → X) (c : ℝ) (f : X → ℝ) :
    qmcRule P (c • f) = c * qmcRule P f := by
  simp [qmcRule_def, ← Finset.mul_sum, mul_div_assoc]

/-- The equal-weight rule is additive. -/
@[simp]
theorem qmcRule_add {X : Type*} (P : Fin n → X) (f g : X → ℝ) :
    qmcRule P (f + g) = qmcRule P f + qmcRule P g := by
  simp [qmcRule_def, Finset.sum_add_distrib, add_div]

/-- The equal-weight rule commutes with negation. -/
@[simp]
theorem qmcRule_neg {X : Type*} (P : Fin n → X) (f : X → ℝ) :
    qmcRule P (-f) = -qmcRule P f := by
  simp [qmcRule_def, neg_div]

/-- The equal-weight rule commutes with subtraction. -/
@[simp]
theorem qmcRule_sub {X : Type*} (P : Fin n → X) (f g : X → ℝ) :
    qmcRule P (f - g) = qmcRule P f - qmcRule P g := by
  simp [qmcRule_def, Finset.sum_sub_distrib, sub_div]

/-- A rule on a nonempty family of points integrates constants exactly. -/
@[simp]
theorem qmcRule_const {X : Type*} (P : Fin n → X) (c : ℝ) (hn : 0 < n) :
    qmcRule P (fun _ ↦ c) = c := by
  simp [qmcRule_def, Nat.ne_of_gt hn]

/-- The worst-case error `sup_{‖f‖ ≤ 1} |I(f) - Qₙ(f)|` of the equal-weight rule on the points
`P i` of the unit cube, for the functions of the unit ball of a reproducing kernel Hilbert space
`H`, in `ℝ≥0∞`. -/
noncomputable def worstCaseError (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] (P : Fin n → Cube s) : ℝ≥0∞ :=
  ⨆ (f : H) (_ : ‖f‖ ≤ 1), ‖(∫ x, f x) - qmcRule P f‖ₑ

/-- The defining formula of `worstCaseError`. -/
theorem worstCaseError_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] (P : Fin n → Cube s) :
    worstCaseError H P = ⨆ (f : H) (_ : ‖f‖ ≤ 1), ‖(∫ x, f x) - qmcRule P f‖ₑ :=
  (rfl)

/-- The initial error `sup_{‖f‖ ≤ 1} |I(f)|` of integration over the unit cube, for the functions
of the unit ball of a reproducing kernel Hilbert space `H`, in `ℝ≥0∞`. -/
noncomputable def initialIntegrationError (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Cube s) ℝ] : ℝ≥0∞ :=
  ⨆ (f : H) (_ : ‖f‖ ≤ 1), ‖∫ x, f x‖ₑ

/-- The defining formula of `initialIntegrationError`. -/
theorem initialIntegrationError_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] :
    initialIntegrationError H = ⨆ (f : H) (_ : ‖f‖ ≤ 1), ‖∫ x, f x‖ₑ :=
  (rfl)

/-- The worst-case error of the rule on no points is the initial error. -/
@[simp]
theorem worstCaseError_fin_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] (P : Fin 0 → Cube s) :
    worstCaseError H P = initialIntegrationError H := by
  simp [worstCaseError_def, initialIntegrationError_def]

section ErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H (Cube s) ℝ]

/-- The worst-case error bounds the error of each function in the closed unit ball. -/
theorem enorm_integral_sub_qmcRule_le (P : Fin n → Cube s) {f : H} (hf : ‖f‖ ≤ 1) :
    ‖(∫ x, f x) - qmcRule P f‖ₑ ≤ worstCaseError H P := by
  rw [worstCaseError_def]
  exact le_iSup₂_of_le f hf le_rfl

/-- The error of integration is bounded by the worst-case error times the norm of the function,
without an integrability assumption. -/
theorem enorm_integral_sub_qmcRule_le_mul (P : Fin n → Cube s) (f : H) :
    ‖(∫ x, f x) - qmcRule P f‖ₑ ≤ worstCaseError H P * ‖f‖ₑ := by
  by_cases hf : f = 0
  · simp [hf, RKHS.coe_zero, qmcRule_def]
  have hball : ‖‖f‖⁻¹ • f‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall f)
  have hscale : ‖f‖ • (‖f‖⁻¹ • f) = f := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf), one_smul]
  calc
    ‖(∫ x, f x) - qmcRule P f‖ₑ =
        ‖(∫ x, (‖f‖ • (‖f‖⁻¹ • f)) x) - qmcRule P (‖f‖ • (‖f‖⁻¹ • f) : H)‖ₑ := by
      rw [hscale]
    _ = ‖f‖ₑ * ‖(∫ x, (‖f‖⁻¹ • f) x) - qmcRule P (‖f‖⁻¹ • f : H)‖ₑ := by
      simp only [RKHS.coe_smul, qmcRule_smul, Pi.smul_apply, smul_eq_mul,
        integral_const_mul, ← mul_sub, eNorm_mul, eNorm_norm]
    _ ≤ ‖f‖ₑ * worstCaseError H P := by
      gcongr
      exact enorm_integral_sub_qmcRule_le P hball
    _ = worstCaseError H P * ‖f‖ₑ := mul_comm ..

/-- The initial integration error bounds the integral of each function in the closed unit ball. -/
theorem enorm_integral_le_initialIntegrationError {f : H} (hf : ‖f‖ ≤ 1) :
    ‖∫ x, f x‖ₑ ≤ initialIntegrationError H := by
  simpa using enorm_integral_sub_qmcRule_le (Fin.elim0 : Fin 0 → Cube s) hf

/-- The integral is bounded by the initial integration error times the norm of the function. -/
theorem enorm_integral_le_initialIntegrationError_mul (f : H) :
    ‖∫ x, f x‖ₑ ≤ initialIntegrationError H * ‖f‖ₑ := by
  simpa using enorm_integral_sub_qmcRule_le_mul (Fin.elim0 : Fin 0 → Cube s) f

end ErrorBounds

/-- The worst-case error is the norm of the integral of the kernel vectors minus their
equal-weight quadrature sum. -/
theorem worstCaseError_eq_enorm_integral_kerFun_sub (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube s) ℝ]
    (hint : Integrable fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ)) (P : Fin n → Cube s) :
    worstCaseError H P =
      ‖(∫ x, RKHS.kerFun H x 1) - (n : ℝ)⁻¹ • ∑ i, RKHS.kerFun H (P i) 1‖ₑ := by
  rw [worstCaseError_def, enorm_eq_iSup_enorm_real_inner]
  refine iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
  congr 1
  rw [real_inner_comm, inner_sub_left, real_inner_smul_left, sum_inner,
    RKHS.inner_integral_kerFun hint, qmcRule_def, div_eq_inv_mul]
  simp

/-- **The squared worst-case error.** In a reproducing kernel Hilbert space `H` of real functions
on the unit cube whose kernel vectors `x ↦ K(·, x)` are Bochner integrable,
`e(P)² = ∫∫ K - (2/n) ∑ᵢ ∫ K(P i, y) dy + n⁻² ∑ᵢ ∑ₗ K(P i, P l)`. For `n = 0` both sums vanish
and the right side is the squared initial error `∫∫ K`. -/
theorem worstCaseError_sq_eq_of_integrable (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube s) ℝ]
    (hint : Integrable fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ)) (P : Fin n → Cube s) :
    worstCaseError H P ^ 2 = ENNReal.ofReal ((∫ x, ∫ y, RKHS.kernel H x y 1) -
        2 / n * ∑ i, (∫ y, RKHS.kernel H (P i) y 1) +
        1 / (n : ℝ) ^ 2 * ∑ i, ∑ l, RKHS.kernel H (P i) (P l) 1) := by
  set a : H := ∫ x, RKHS.kerFun H x 1
  set b : Fin n → H := fun i ↦ RKHS.kerFun H (P i) 1
  set g : H := a - (n : ℝ)⁻¹ • ∑ i, b i with hg
  have hba (i : Fin n) : ⟪b i, a⟫_ℝ = ∫ y, RKHS.kernel H (P i) y 1 := by
    simp [b, a, RKHS.integral_kerFun_apply hint]
  have hab (i : Fin n) : ⟪a, b i⟫_ℝ = ∫ y, RKHS.kernel H (P i) y 1 := by
    rw [real_inner_comm, hba]
  have haa : ⟪a, a⟫_ℝ = ∫ x, ∫ y, RKHS.kernel H x y 1 := by
    simp_rw [a, RKHS.inner_integral_kerFun hint, RKHS.integral_kerFun_apply hint]
  have hbb (i l : Fin n) : ⟪b i, b l⟫_ℝ = RKHS.kernel H (P i) (P l) 1 := by
    simp only [b, RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply, map_one,
      mul_one]
  have hnorm : ‖g‖ ^ 2 = (∫ x, ∫ y, RKHS.kernel H x y 1) -
      2 / n * ∑ i, (∫ y, RKHS.kernel H (P i) y 1) +
      1 / (n : ℝ) ^ 2 * ∑ i, ∑ l, RKHS.kernel H (P i) (P l) 1 := by
    rw [← real_inner_self_eq_norm_sq, hg]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      sum_inner, inner_sum, haa, hab, hba, hbb, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  rw [worstCaseError_eq_enorm_integral_kerFun_sub H hint P, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]

/-- **The squared worst-case and initial errors** for a jointly continuous scalar kernel `k`: in a
reproducing kernel Hilbert space of real functions on the unit cube with kernel `k`,
`e(P)² = ∫∫ k - (2/n) ∑ᵢ ∫ k(P i, y) dy + n⁻² ∑ᵢ ∑ₗ k(P i, P l)` and `e₀² = ∫∫ k`. -/
theorem worstCaseError_sq_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube s) ℝ] (k : Cube s → Cube s → ℝ)
    (hk : Continuous fun p : Cube s × Cube s ↦ k p.1 p.2)
    (hK : RKHS.kernel H = positiveDefiniteKernelOperator k) (P : Fin n → Cube s) :
    worstCaseError H P ^ 2 = ENNReal.ofReal ((∫ x, ∫ y, k x y) -
        2 / n * ∑ i, (∫ y, k (P i) y) + 1 / (n : ℝ) ^ 2 * ∑ i, ∑ l, k (P i) (P l)) ∧
      initialIntegrationError H ^ 2 = ENNReal.ofReal (∫ x, ∫ y, k x y) := by
  have hKk (x y : Cube s) : RKHS.kernel H x y 1 = k x y := by
    simp [hK]
  have hcont : Continuous fun p : Cube s × Cube s ↦ RKHS.kernel H p.1 p.2 := by
    have h (p : Cube s × Cube s) :
        RKHS.kernel H p.1 p.2 = ContinuousLinearMap.mul ℝ ℝ (k p.1 p.2) := by
      ext
      simp [hK]
    simp_rw [h]
    exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hk
  have hint : Integrable fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ) :=
    (((RKHS.continuous_kernel_iff_continuous_kerFun H).1 hcont).clm_apply
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_⟩
  · simpa only [hKk] using worstCaseError_sq_eq_of_integrable H hint P
  · rw [← worstCaseError_fin_zero H (Fin.elim0 : Fin 0 → Cube s),
      worstCaseError_sq_eq_of_integrable H hint]
    simp [hKk]

open ProbabilityTheory

variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Cube s) ℝ]

/-- **Equal-weight rules with squared error of order `1 / n`.** In a reproducing kernel Hilbert
space on the unit cube whose kernel vectors are square integrable, for every `n ≥ 1` there are `n`
points, repetitions allowed, with `e(P) ^ 2 ≤ (∫ K(x, x) dx) / n`. -/
theorem _root_.MeasureTheory.MemLp.exists_worstCaseError_sq_le
    (hK : MemLp (fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ)) 2)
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
    exact hK.integral_norm_kerFun_sub_sq.trans_le (sub_le_self _ (sq_nonneg _))
  have hdev := (hK.finiteMean_pi (ι := Fin n)).sub (memLp_const (∫ x, Z x))
  obtain ⟨P, hP⟩ := exists_le_integral (μ := μ)
    ((memLp_two_iff_integrable_sq_norm hdev.aestronglyMeasurable).1 hdev)
  refine ⟨P, ?_⟩
  rw [worstCaseError_eq_enorm_integral_kerFun_sub H (hK.integrable one_le_two), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), norm_sub_rev]
  simpa [finiteMean_eq_inv_smul_sum] using ENNReal.ofReal_le_ofReal (hP.trans hmean)

end TauCeti
