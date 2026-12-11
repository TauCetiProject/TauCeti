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

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Definition 3.4 and Theorem 3.5, (3.9)–(3.10), p. 169.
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
  -- `g` represents the error functional `I - Qₙ`
  have hrep (f : H) : ⟪f, g⟫_ℝ = (∫ x, f x) - qmcRule P f := by
    rw [real_inner_comm, hg, inner_sub_left, real_inner_smul_left, sum_inner,
      RKHS.inner_integral_kerFun hint, qmcRule_def, div_eq_inv_mul]
    simp [b]
  have hwce : worstCaseError H P = ‖g‖ₑ := by
    rw [worstCaseError_def, enorm_eq_iSup_enorm_real_inner]
    exact iSup_congr fun f ↦ iSup_congr fun _ ↦ by rw [hrep]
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
  rw [hwce, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]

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

end TauCeti
