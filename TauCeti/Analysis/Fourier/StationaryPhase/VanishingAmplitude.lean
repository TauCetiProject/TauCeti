/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Hadamard.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Oscillatory integrals with amplitudes vanishing at a nondegenerate critical point

Let `Φ p` be a smooth family of real phases on a finite-dimensional real vector space `E`, with a
common nondegenerate critical point `x₀` for all `p` in a compact set `T` of parameters. If an
amplitude `A` supported near `x₀` vanishes to order `2N` at `x₀`, then

`|∫ exp (i λ Φ p x) A(x) dx| ≤ C S λ^{-N}`,  `λ > 0`,

where `S` bounds the derivatives of `A` of order at most `2N`, and `C` depends neither on `A` nor
on `p ∈ T` nor on `λ` (`TauCeti.exists_norm_integral_cexp_mul_le_of_iteratedFDeriv_eq_zero`).

This is the estimate behind the remainder in the method of stationary phase: each order of decay
in `λ` costs two orders of vanishing at the critical point.

## Proof

Hadamard's factorization, applied to the differential of `Φ p` and to `A`, writes
`D(Φ p)(x) = M(p, x)(x - x₀)` with `M(p, x)` smooth and invertible near `T × {x₀}`, and
`A(x) = H(x)(x - x₀)`. Hence `A = ∑ᵢ ∂ᵢ(Φ p) bᵢ` for smooth functions `bᵢ` vanishing at `x₀` to one
order less than `A`, and an integration by parts replaces `A` by `(i/λ) ∑ᵢ ∂ᵢ bᵢ`, which vanishes
to two orders less than `A`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Section 7.7.
* A. Grigis and J. Sjöstrand, *Microlocal Analysis for Differential Operators*, Cambridge
  University Press, 1994, Chapter 2.
-/

public section

open Complex MeasureTheory Metric Module Set
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The oscillating factor -/

private theorem hasFDerivAt_cexp_phase {φ : E → ℝ} (hφ : Differentiable ℝ φ) (lam : ℝ) (x : E) :
    HasFDerivAt (fun y ↦ cexp (((lam * φ y : ℝ) : ℂ) * I))
      (cexp (((lam * φ x : ℝ) : ℂ) * I) •
        (I • (Complex.ofRealCLM.comp (lam • fderiv ℝ φ x)))) x := by
  have h1 : HasFDerivAt (fun y ↦ lam * φ y) (lam • fderiv ℝ φ x) x :=
    (hφ x).hasFDerivAt.const_mul lam
  have h2 : HasFDerivAt (fun y ↦ ((lam * φ y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (lam • fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  exact (h2.mul_const I).cexp

private theorem fderiv_cexp_phase_apply {φ : E → ℝ} (hφ : Differentiable ℝ φ) (lam : ℝ)
    (x w : E) :
    fderiv ℝ (fun y ↦ cexp (((lam * φ y : ℝ) : ℂ) * I)) x w =
      I * lam * (cexp (((lam * φ x : ℝ) : ℂ) * I) * ((fderiv ℝ φ x w : ℝ) : ℂ)) := by
  rw [(hasFDerivAt_cexp_phase hφ lam x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    Complex.ofReal_mul]
  ring

private theorem contDiff_cexp_phase {φ : E → ℝ} {n : ℕ∞ω} (hφ : ContDiff ℝ n φ) (lam : ℝ) :
    ContDiff ℝ n (fun y ↦ cexp (((lam * φ y : ℝ) : ℂ) * I)) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ)).mul contDiff_const).cexp

/-! ### One integration by parts -/

/-- The function `x ↦ H(x)(w x)`, with `H` the Hadamard factor of `A` based at `x₀`. -/
private noncomputable def fieldFactor (A : E → ℂ) (x₀ : E) (w : E → E) (x : E) : ℂ :=
  hadamardFactor A x₀ x (w x)

private theorem contDiff_fieldFactor {A : E → ℂ} (hA : ContDiff ℝ ∞ A) (x₀ : E) {w : E → E}
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (fieldFactor A x₀ w) :=
  (ContDiff.contDiff_hadamardFactor A hA x₀).clm_apply hw

/-- The derivatives of `fieldFactor A x₀ w` are bounded by those of `A` and `w`. -/
private theorem norm_iteratedFDeriv_fieldFactor_le {A : E → ℂ} (hA : ContDiff ℝ ∞ A) (x₀ : E)
    {w : E → E} (hw : ContDiff ℝ ∞ w) {n : ℕ} {S B : ℝ}
    (hS : ∀ j ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ j A x‖ ≤ S)
    (hB : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j w x‖ ≤ B) {j : ℕ} (hj : j ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ j (fieldFactor A x₀ w) x‖ ≤ 2 ^ n * (S * B) := by
  have hn : (n : ℕ∞ω) ≤ ∞ := mod_cast le_top
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _) x₀)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) x₀)
  have h := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℂ)).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
    ContinuousLinearMap.norm_id_le ((ContDiff.contDiff_hadamardFactor A hA x₀).of_le hn)
    (hw.of_le hn) (x := x)
    (fun p hp ↦ hA.norm_iteratedFDeriv_hadamardFactor_le x₀ x p
      fun t _ ↦ hS (p + 1) (Nat.succ_le_succ hp) _)
    (fun p hp ↦ hB p hp x) hj
  -- The bilinear map is evaluation, written as the identity of the space of linear maps.
  refine (show ‖iteratedFDeriv ℝ j (fieldFactor A x₀ w) x‖ ≤ 2 ^ j * (S * B) from h).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (mul_nonneg hS0 hB0)

/-- If `A` vanishes to order `n + 1` at `x₀`, then `fieldFactor A x₀ w` vanishes to order `n`. -/
private theorem iteratedFDeriv_fieldFactor_eq_zero {A : E → ℂ} (hA : ContDiff ℝ ∞ A) {x₀ : E}
    {w : E → E} (hw : ContDiff ℝ ∞ w) {n : ℕ}
    (hA0 : ∀ j < n + 1, iteratedFDeriv ℝ j A x₀ = 0) {j : ℕ} (hj : j < n) :
    iteratedFDeriv ℝ j (fieldFactor A x₀ w) x₀ = 0 :=
  iteratedFDeriv_clm_apply_eq_zero_of_lt_add (m := n) (n := 0)
    (ContDiff.contDiff_hadamardFactor A hA x₀).contDiffAt hw.contDiffAt
    (fun i hi ↦ hA.iteratedFDeriv_hadamardFactor_self_eq_zero (hA0 (i + 1) (Nat.succ_lt_succ hi)))
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by simpa using hj) (mod_cast le_top)

variable {ι : Type*} [Fintype ι]

/-- The amplitude `∑ᵢ ∂_{eᵢ} (H · wᵢ)` produced from `A` by one integration by parts, where `H` is
the Hadamard factor of `A` based at `x₀`. -/
private noncomputable def reducedAmplitude (A : E → ℂ) (x₀ : E) (e : ι → E) (w : ι → E → E)
    (x : E) : ℂ :=
  ∑ i, fderiv ℝ (fieldFactor A x₀ (w i)) x (e i)

private theorem contDiff_fderiv_fieldFactor_apply {A : E → ℂ} (hA : ContDiff ℝ ∞ A) (x₀ : E)
    {w : E → E} (hw : ContDiff ℝ ∞ w) (e : E) :
    ContDiff ℝ ∞ fun x ↦ fderiv ℝ (fieldFactor A x₀ w) x e :=
  ((contDiff_fieldFactor hA x₀ hw).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private theorem norm_iteratedFDeriv_fderiv_fieldFactor_apply_le {A : E → ℂ}
    (hA : ContDiff ℝ ∞ A) (x₀ : E) {w : E → E} (hw : ContDiff ℝ ∞ w) (e : E) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (fieldFactor A x₀ w) y e) x‖ ≤
      ‖e‖ * ‖iteratedFDeriv ℝ (j + 1) (fieldFactor A x₀ w) x‖ := by
  refine (norm_iteratedFDeriv_clm_apply_const (c := e)
    ((contDiff_fieldFactor hA x₀ hw).fderiv_right (m := ∞) le_rfl).contDiffAt
    (mod_cast le_top)).trans_eq ?_
  rw [norm_iteratedFDeriv_fderiv]

private theorem contDiff_reducedAmplitude {A : E → ℂ} (hA : ContDiff ℝ ∞ A) (x₀ : E) (e : ι → E)
    {w : ι → E → E} (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    ContDiff ℝ ∞ (reducedAmplitude A x₀ e w) :=
  ContDiff.sum fun i _ ↦ contDiff_fderiv_fieldFactor_apply hA x₀ (hw i) (e i)

private theorem iteratedFDeriv_reducedAmplitude {A : E → ℂ} (hA : ContDiff ℝ ∞ A) (x₀ : E)
    (e : ι → E) {w : ι → E → E} (hw : ∀ i, ContDiff ℝ ∞ (w i)) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (reducedAmplitude A x₀ e w) x =
      ∑ i, iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (fieldFactor A x₀ (w i)) y (e i)) x := by
  have heq : reducedAmplitude A x₀ e w =
      fun y ↦ ∑ i, fderiv ℝ (fieldFactor A x₀ (w i)) y (e i) := by
    funext y
    rw [reducedAmplitude]
  rw [heq, iteratedFDeriv_fun_sum_apply fun i _ ↦
    ((contDiff_fderiv_fieldFactor_apply hA x₀ (hw i) (e i)).of_le (mod_cast le_top)).contDiffAt]

/-- The reduced amplitude loses two derivatives. -/
private theorem norm_iteratedFDeriv_reducedAmplitude_le {A : E → ℂ} (hA : ContDiff ℝ ∞ A) (x₀ : E)
    (e : ι → E) {w : ι → E → E} (hw : ∀ i, ContDiff ℝ ∞ (w i)) {n : ℕ} {S B : ℝ}
    (hS : ∀ j ≤ n + 2, ∀ x, ‖iteratedFDeriv ℝ j A x‖ ≤ S)
    (hB : ∀ i, ∀ j ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ j (w i) x‖ ≤ B) {j : ℕ} (hj : j ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ j (reducedAmplitude A x₀ e w) x‖ ≤ (∑ i, ‖e i‖) * 2 ^ (n + 1) * B * S := by
  rw [iteratedFDeriv_reducedAmplitude hA x₀ e hw j x]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (fieldFactor A x₀ (w i)) y (e i)) x‖
      ≤ ∑ i, ‖e i‖ * (2 ^ (n + 1) * (S * B)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (norm_iteratedFDeriv_fderiv_fieldFactor_apply_le hA x₀ (hw i) (e i) j x).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_fieldFactor_le hA x₀ (hw i) hS (hB i)
          (Nat.succ_le_succ hj) x) (norm_nonneg _)
    _ = (∑ i, ‖e i‖) * 2 ^ (n + 1) * B * S := by
        rw [← Finset.sum_mul]
        ring

/-- The reduced amplitude vanishes to two orders less than the amplitude. -/
private theorem iteratedFDeriv_reducedAmplitude_eq_zero {A : E → ℂ} (hA : ContDiff ℝ ∞ A) {x₀ : E}
    (e : ι → E) {w : ι → E → E} (hw : ∀ i, ContDiff ℝ ∞ (w i)) {n : ℕ}
    (hA0 : ∀ j < n + 2, iteratedFDeriv ℝ j A x₀ = 0) {j : ℕ} (hj : j < n) :
    iteratedFDeriv ℝ j (reducedAmplitude A x₀ e w) x₀ = 0 := by
  rw [iteratedFDeriv_reducedAmplitude hA x₀ e hw j x₀]
  refine Finset.sum_eq_zero fun i _ ↦ norm_le_zero_iff.1 ?_
  refine (norm_iteratedFDeriv_fderiv_fieldFactor_apply_le hA x₀ (hw i) (e i) j x₀).trans_eq ?_
  rw [iteratedFDeriv_fieldFactor_eq_zero hA (hw i) (n := n + 1) hA0 (Nat.succ_lt_succ hj),
    norm_zero, mul_zero]

/-- The reduced amplitude vanishes off any closed set off which the fields `w i` vanish. -/
private theorem reducedAmplitude_eq_zero {A : E → ℂ} {x₀ : E} {e : ι → E} {w : ι → E → E}
    {K : Set E} (hK : IsClosed K) (hwK : ∀ i, ∀ x ∉ K, w i x = 0) {x : E} (hx : x ∉ K) :
    reducedAmplitude A x₀ e w x = 0 := by
  rw [reducedAmplitude]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : fieldFactor A x₀ (w i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    rw [fieldFactor, hwK i y hy, map_zero]
  rw [h.fderiv_eq, fderiv_const_apply, zero_apply]

/-- If `∑ᵢ ∂_{eᵢ}φ wᵢ = χ (x - x₀)`, with `χ = 1` wherever `A ≠ 0`, and `A` vanishes at `x₀`, then
`A = ∑ᵢ ∂_{eᵢ}φ · (H · wᵢ)`, where `H` is the Hadamard factor of `A`. -/
private theorem sum_fderiv_mul_fieldFactor {φ : E → ℝ} {A : E → ℂ} (hA : ContDiff ℝ ∞ A) {x₀ : E}
    (hA0 : A x₀ = 0) {e : ι → E} {w : ι → E → E} {χ : E → ℝ}
    (hw : ∀ x, ∑ i, fderiv ℝ φ x (e i) • w i x = χ x • (x - x₀))
    (hχ : ∀ x, A x ≠ 0 → χ x = 1) (x : E) :
    ∑ i, ((fderiv ℝ φ x (e i) : ℝ) : ℂ) * fieldFactor A x₀ (w i) x = A x := by
  have hfac : hadamardFactor A x₀ x (x - x₀) = A x := by
    rw [← ContDiff.sub_eq_hadamardFactor_apply A (hA.of_le (mod_cast le_top)) x₀ x, hA0, sub_zero]
  calc ∑ i, ((fderiv ℝ φ x (e i) : ℝ) : ℂ) * fieldFactor A x₀ (w i) x
      = hadamardFactor A x₀ x (∑ i, fderiv ℝ φ x (e i) • w i x) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Complex.real_smul, fieldFactor]
    _ = (χ x : ℂ) * A x := by rw [hw x, map_smul, Complex.real_smul, hfac]
    _ = A x := by
        by_cases hx : A x = 0
        · rw [hx, mul_zero]
        · rw [hχ x hx, Complex.ofReal_one, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **One integration by parts.** Under the factorization of `sum_fderiv_mul_fieldFactor`, the
amplitude `A` may be replaced by the reduced amplitude at the cost of a factor `i / λ`. -/
private theorem integral_cexp_mul_reducedAmplitude {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {A : E → ℂ}
    (hA : ContDiff ℝ ∞ A) {x₀ : E} (hA0 : A x₀ = 0) {e : ι → E} {w : ι → E → E}
    (hwd : ∀ i, ContDiff ℝ ∞ (w i)) (hwc : ∀ i, HasCompactSupport (w i)) {χ : E → ℝ}
    (hw : ∀ x, ∑ i, fderiv ℝ φ x (e i) • w i x = χ x • (x - x₀))
    (hχ : ∀ x, A x ≠ 0 → χ x = 1) (lam : ℝ) :
    I * lam * ∫ x, cexp (((lam * φ x : ℝ) : ℂ) * I) * A x ∂μ =
      -∫ x, cexp (((lam * φ x : ℝ) : ℂ) * I) * reducedAmplitude A x₀ e w x ∂μ := by
  set osc : E → ℂ := fun x ↦ cexp (((lam * φ x : ℝ) : ℂ) * I)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have ho : ContDiff ℝ ∞ osc := contDiff_cexp_phase hφ lam
  have hb (i : ι) : ContDiff ℝ ∞ (fieldFactor A x₀ (w i)) := contDiff_fieldFactor hA x₀ (hwd i)
  have hbc (i : ι) : HasCompactSupport (fieldFactor A x₀ (w i)) := by
    refine HasCompactSupport.intro (hwc i).isCompact fun x hx ↦ ?_
    rw [fieldFactor, image_eq_zero_of_notMem_tsupport hx, map_zero]
  have hdb (i : ι) : Continuous fun x ↦ fderiv ℝ (fieldFactor A x₀ (w i)) x (e i) :=
    (contDiff_fderiv_fieldFactor_apply hA x₀ (hwd i) (e i)).continuous
  have hdo (i : ι) : Continuous fun x ↦ fderiv ℝ osc x (e i) :=
    ((ho.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
  have hint₁ (i : ι) : Integrable (fun x ↦ fderiv ℝ osc x (e i) * fieldFactor A x₀ (w i) x) μ :=
    ((hdo i).mul (hb i).continuous).integrable_of_hasCompactSupport (hbc i).mul_left
  have hint₂ (i : ι) : Integrable
      (fun x ↦ osc x * fderiv ℝ (fieldFactor A x₀ (w i)) x (e i)) μ :=
    (ho.continuous.mul (hdb i)).integrable_of_hasCompactSupport
      ((hbc i).fderiv_apply (𝕜 := ℝ) (e i)).mul_left
  have hint₃ (i : ι) : Integrable (fun x ↦ osc x * fieldFactor A x₀ (w i) x) μ :=
    (ho.continuous.mul (hb i).continuous).integrable_of_hasCompactSupport (hbc i).mul_left
  have hIBP (i : ι) : ∫ x, osc x * fderiv ℝ (fieldFactor A x₀ (w i)) x (e i) ∂μ =
      -∫ x, fderiv ℝ osc x (e i) * fieldFactor A x₀ (w i) x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint₁ i) (hint₂ i) (hint₃ i)
      (fun x _ ↦ ho.differentiable (by simp) x) (fun x _ ↦ (hb i).differentiable (by simp) x)
  -- The derivative of the oscillating factor recovers `A`.
  have hpt (x : E) : I * lam * (osc x * A x) =
      ∑ i, fderiv ℝ osc x (e i) * fieldFactor A x₀ (w i) x := by
    rw [← sum_fderiv_mul_fieldFactor hA hA0 hw hχ x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : fderiv ℝ osc x (e i) = I * lam * (osc x * ((fderiv ℝ φ x (e i) : ℝ) : ℂ)) :=
      fderiv_cexp_phase_apply hφd lam x (e i)
    rw [hd]
    ring
  calc I * lam * ∫ x, osc x * A x ∂μ
      = ∫ x, ∑ i, fderiv ℝ osc x (e i) * fieldFactor A x₀ (w i) x ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ hpt)
    _ = ∑ i, ∫ x, fderiv ℝ osc x (e i) * fieldFactor A x₀ (w i) x ∂μ :=
        integral_finsetSum _ fun i _ ↦ hint₁ i
    _ = -∑ i, ∫ x, osc x * fderiv ℝ (fieldFactor A x₀ (w i)) x (e i) ∂μ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hIBP i, neg_neg]
    _ = -∫ x, osc x * reducedAmplitude A x₀ e w x ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦ hint₂ i]
        simp only [reducedAmplitude, Finset.mul_sum]

/-! ### Dividing by the gradient near the critical point -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A linear functional is the combination of the coordinate functionals of a basis with its
values on the basis as coefficients. -/
private theorem sum_apply_smul_coord (ℓ : E →L[ℝ] ℝ) :
    ∑ i, ℓ (finBasis ℝ E i) • ((finBasis ℝ E).coord i).toContinuousLinearMap = ℓ := by
  ext x
  have h := congrArg ℓ ((finBasis ℝ E).sum_repr x)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  simp only [_root_.sum_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply, smul_eq_mul, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The averaged second derivative `M` of a smooth family of functions with critical point `x₀`,
which satisfies `D(Φ p)(x) = M (p, x) (x - x₀)`. -/
private theorem exists_contDiff_fderiv_eq_apply_sub {Φ : P → E → ℝ}
    (hΦ : ContDiff ℝ ∞ fun q : P × E ↦ Φ q.1 q.2) (x₀ : E) :
    ∃ M : P × E → E →L[ℝ] E →L[ℝ] ℝ, ContDiff ℝ ∞ M ∧
      (∀ p, M (p, x₀) = fderiv ℝ (fderiv ℝ (Φ p)) x₀) ∧
      ∀ p, fderiv ℝ (Φ p) x₀ = 0 → ∀ x, fderiv ℝ (Φ p) x = M (p, x) (x - x₀) := by
  have hdΦ : ContDiff ℝ ∞ fun q : P × E ↦ fderiv ℝ (Φ q.1) q.2 :=
    ContDiff.fderiv (m := ∞) (f := fun q : P × E ↦ Φ q.1)
      (hΦ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd :
        ContDiff ℝ ∞ fun r : (P × E) × E ↦ (r.1.1, r.2)))
      contDiff_snd le_rfl
  refine ⟨fun q ↦ hadamardFactor (fderiv ℝ (Φ q.1)) x₀ q.2, ?_,
    fun p ↦ hadamardFactor_self _ _, fun p hp x ↦ ?_⟩
  · exact (ContDiff.contDiff_hadamardFactor_param (f := fun p ↦ fderiv ℝ (Φ p)) hdΦ).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd) :
        ContDiff ℝ ∞ fun q : P × E ↦ (q.1, x₀, q.2))
  · have hslice : ContDiff ℝ ∞ (fderiv ℝ (Φ p)) := hdΦ.comp (contDiff_prodMk_right p)
    have h := ContDiff.sub_eq_hadamardFactor_apply (fderiv ℝ (Φ p))
      (hslice.of_le (mod_cast le_top)) x₀ x
    rwa [hp, sub_zero] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A family of maps `f p` that is jointly smooth near `T ×ˢ K`, for compact `T` and `K`, and
vanishes off `K` for `p ∈ T` has derivatives bounded uniformly in `p ∈ T` and in the space
variable. -/
private theorem exists_bound_iteratedFDeriv_of_forall_notMem_eq_zero {f : P → E → E}
    {W : Set (P × E)} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) W) {T : Set P}
    (hT : IsCompact T) {K : Set E} (hK : IsCompact K) (hTK : T ×ˢ K ⊆ W)
    (hfK : ∀ p ∈ T, ∀ x ∉ K, f p x = 0) (n : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ T, ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (f p) x‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ :=
    (contDiffOn_infty.1 hf n).exists_nonneg_bound_iteratedFDeriv_uncurry_of_isOpen hW hT hK hTK
  refine ⟨B, hB0, fun p hp j hj x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact (hB p hp x hx).2 j hj
  · have hsupp : tsupport (f p) ⊆ K := closure_minimal
      (fun y hy ↦ by_contra fun h ↦ hy (hfK p hp y h)) hK.isClosed
    rw [image_eq_zero_of_notMem_tsupport fun h ↦
      hx (hsupp (tsupport_iteratedFDeriv_subset j h)), norm_zero]
    exact hB0

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Division by the gradient.** Near a common nondegenerate critical point `x₀` of the phases
`Φ p`, `p ∈ T`, there are smooth compactly supported fields `v i p` with
`∑ᵢ ∂ᵢ(Φ p)(x) v i p x = x - x₀`, whose derivatives are bounded uniformly in `p ∈ T`. The fields
may be cut off arbitrarily close to any smaller ball. -/
private theorem exists_fields_sum_fderiv_smul_eq {Φ : P → E → ℝ}
    (hΦ : ContDiff ℝ ∞ fun q : P × E ↦ Φ q.1 q.2) {T : Set P} (hT : IsCompact T) {x₀ : E}
    (hcrit : ∀ p ∈ T, fderiv ℝ (Φ p) x₀ = 0)
    (hinv : ∀ p ∈ T, (fderiv ℝ (fderiv ℝ (Φ p)) x₀).IsInvertible) :
    ∃ ρ > 0, ∀ r < ρ, ∃ r' < ρ, ∃ (v : Fin (finrank ℝ E) → P → E → E) (ψ : E → ℝ),
      (∀ i, ∀ p ∈ T, ContDiff ℝ ∞ (v i p)) ∧ (∀ i p, ∀ x ∉ closedBall x₀ r', v i p x = 0) ∧
      (∀ i, ∀ n : ℕ, ∃ B, 0 ≤ B ∧ ∀ p ∈ T, ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (v i p) x‖ ≤ B) ∧
      (∀ x ∈ closedBall x₀ r, ψ x = 1) ∧
      ∀ p ∈ T, ∀ x, ∑ i, fderiv ℝ (Φ p) x (finBasis ℝ E i) • v i p x = ψ x • (x - x₀) := by
  obtain ⟨M, hM, hMx₀, hgrad⟩ := exists_contDiff_fderiv_eq_apply_sub hΦ x₀
  -- A tube around `T × {x₀}` on which `M` is invertible.
  let U : Set (P × E) := {q | (M q).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hM.continuous
  have hTU : T ×ˢ {x₀} ⊆ U := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hx' : x = x₀ := hx
    -- Membership in `U` is invertibility of `M`, by definition of `U`.
    change (M (p, x)).IsInvertible
    rw [hx', hMx₀ p]
    exact hinv p hp
  obtain ⟨u, V, hu, hV, hTu, hxV, huV⟩ := generalized_tube_lemma hT isCompact_singleton hU hTU
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV x₀ (hxV rfl)
  refine ⟨ρ, hρ, fun r hr ↦ ?_⟩
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  have hOU : u ×ˢ ball x₀ r' ⊆ U :=
    (Set.prod_mono_right ((ball_subset_ball hr'.le).trans hρV)).trans huV
  obtain ⟨ψ, hψ, -, hψ1, -, hψr'⟩ :=
    (isCompact_closedBall x₀ r).exists_contDiff_cutoff_eventuallyEq_one isOpen_ball
      (closedBall_subset_ball hrr')
  -- The fields are the cut-off inverse of `M` applied to the coordinate functionals.
  let c : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦
    ((finBasis ℝ E).coord i).toContinuousLinearMap
  let v : Fin (finrank ℝ E) → P → E → E := fun i p x ↦ ψ x • (M (p, x)).inverse (c i)
  have hv (i) : ContDiffOn ℝ ∞ (Function.uncurry (v i)) (u ×ˢ univ) := by
    refine contDiffOn_smul_of_tsupport_subset (χ := fun q : P × E ↦ ψ q.2)
      (f := fun q ↦ (M q).inverse (c i)) (U := univ ×ˢ ball x₀ r')
      (hψ.comp contDiff_snd).contDiffOn (fun q hq ↦ ?_) (isOpen_univ.prod isOpen_ball)
      ((tsupport_comp_subset_preimage ψ continuous_snd).trans fun _ h ↦ ⟨mem_univ _, hψr' h⟩)
    have hinvq : ContDiffAt ℝ ∞ (fun q ↦ (M q).inverse) q :=
      (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse
        (hOU ⟨hq.1.1, hq.2.2⟩)).comp q hM.contDiffAt
    exact (hinvq.clm_apply contDiffAt_const).contDiffWithinAt
  have hv0 (i p) (x) (hx : x ∉ closedBall x₀ r') : v i p x = 0 := by
    have hψx : ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (ball_subset_closedBall (hψr' h))
    simp only [v, hψx, zero_smul]
  refine ⟨r', hr', v, ψ, fun i p hp ↦ ?_, hv0, fun i n ↦ ?_, fun x hx ↦ (hψ1 x hx).self_of_nhds,
    fun p hp x ↦ ?_⟩
  · exact contDiffOn_univ.1 ((hv i).curry_right (hTu hp))
  · exact exists_bound_iteratedFDeriv_of_forall_notMem_eq_zero (hu.prod isOpen_univ) (hv i) hT
      (isCompact_closedBall x₀ r') (Set.prod_mono hTu (subset_univ _)) (fun p _ ↦ hv0 i p) n
  · by_cases hx : x ∈ ball x₀ r'
    · have hMinv : (M (p, x)).inverse (fderiv ℝ (Φ p) x) = x - x₀ :=
        (hOU ⟨hTu hp, hx⟩ : (M (p, x)).IsInvertible).inverse_apply_eq.2 (hgrad p (hcrit p hp) x)
      calc ∑ i, fderiv ℝ (Φ p) x (finBasis ℝ E i) • v i p x
          = ψ x • (M (p, x)).inverse (∑ i, fderiv ℝ (Φ p) x (finBasis ℝ E i) • c i) := by
            rw [map_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; exact smul_comm _ _ _
        _ = ψ x • (x - x₀) := by rw [sum_apply_smul_coord, hMinv]
    · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψr' h)
      simp only [v, hψx, zero_smul, smul_zero, Finset.sum_const_zero]

/-! ### The estimate -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The estimate without decay: an oscillatory integral over a compact set is bounded by the
supremum of the amplitude times the volume. -/
private theorem norm_integral_cexp_mul_le_of_forall_notMem_eq_zero (φ : E → ℝ) {K : Set E}
    (hK : IsCompact K) {A : E → ℂ} (hAK : ∀ x ∉ K, A x = 0) {S : ℝ} (hS : ∀ x, ‖A x‖ ≤ S)
    (lam : ℝ) : ‖∫ x, cexp (((lam * φ x : ℝ) : ℂ) * I) * A x ∂μ‖ ≤ μ.real K * S := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    fun x hx ↦ by rw [hAK x hx, mul_zero], mul_comm (μ.real K) S]
  refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x _ ↦ ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact hS x

/-- Dividing an estimate for `iλJ` by `λ` gains one power of `λ⁻¹`. -/
private theorem norm_le_of_norm_I_mul_le {J : ℂ} {lam D : ℝ} (hlam : 0 < lam) {N : ℕ}
    (h : ‖I * lam * J‖ ≤ D * lam⁻¹ ^ N) : ‖J‖ ≤ D * lam⁻¹ ^ (N + 1) := by
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le] at h
  calc ‖J‖ = lam⁻¹ * (lam * ‖J‖) := (inv_mul_cancel_left₀ hlam.ne' _).symm
    _ ≤ lam⁻¹ * (D * lam⁻¹ ^ N) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hlam.le)
    _ = D * lam⁻¹ ^ (N + 1) := by ring

/-- **Oscillatory integrals with amplitudes vanishing at a nondegenerate critical point.** Let
`Φ p`, `p ∈ T`, be a smooth family of real phases with parameters in a compact set `T`, and let
`x₀` be a nondegenerate critical point of every `Φ p`. There is a radius `ρ > 0` such that for all
`N` and `r < ρ`, every smooth amplitude `A` that is supported in the closed ball of radius `r`
about `x₀`, vanishes to order `2N` at `x₀` and has derivatives of order at most `2N` bounded by
`S` satisfies `‖∫ exp (i λ Φ p x) A x dx‖ ≤ C S λ^{-N}` for `λ > 0`, with `C` independent of
`A`, `p` and `λ`. -/
theorem exists_norm_integral_cexp_mul_le_of_iteratedFDeriv_eq_zero {Φ : P → E → ℝ}
    (hΦ : ContDiff ℝ ∞ fun q : P × E ↦ Φ q.1 q.2) {T : Set P} (hT : IsCompact T) {x₀ : E}
    (hcrit : ∀ p ∈ T, fderiv ℝ (Φ p) x₀ = 0)
    (hinv : ∀ p ∈ T, (fderiv ℝ (fderiv ℝ (Φ p)) x₀).IsInvertible) :
    ∃ ρ > 0, ∀ (N : ℕ), ∀ r < ρ, ∃ C, 0 ≤ C ∧ ∀ p ∈ T, ∀ A : E → ℂ, ContDiff ℝ ∞ A →
      (∀ x ∉ closedBall x₀ r, A x = 0) → (∀ j < 2 * N, iteratedFDeriv ℝ j A x₀ = 0) →
      ∀ S : ℝ, (∀ j ≤ 2 * N, ∀ x, ‖iteratedFDeriv ℝ j A x‖ ≤ S) → ∀ lam : ℝ, 0 < lam →
        ‖∫ x, cexp (((lam * Φ p x : ℝ) : ℂ) * I) * A x ∂μ‖ ≤ C * S * lam⁻¹ ^ N := by
  obtain ⟨ρ, hρ, hfields⟩ := exists_fields_sum_fderiv_smul_eq hΦ hT hcrit hinv
  refine ⟨ρ, hρ, fun N ↦ ?_⟩
  induction N with
  | zero =>
    refine fun r _ ↦ ⟨μ.real (closedBall x₀ r), measureReal_nonneg, ?_⟩
    intro p _ A _ hAr _ S hS lam _
    rw [pow_zero, mul_one]
    exact norm_integral_cexp_mul_le_of_forall_notMem_eq_zero (Φ p) (isCompact_closedBall x₀ r)
      hAr (fun x ↦ (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := A) (x := x)).symm.trans_le
        (hS 0 (Nat.zero_le _) x)) lam
  | succ N ih =>
    intro r hr
    obtain ⟨r', hr', v, ψ, hv, hvr', hvB, hψ1, hvψ⟩ := hfields r hr
    obtain ⟨C, hC, hest⟩ := ih r' hr'
    -- Uniform bounds for the derivatives of the fields in the space variable.
    choose B hB0 hB using fun i ↦ hvB i (2 * N + 1)
    have hBsum (i) : B i ≤ ∑ i, B i :=
      Finset.single_le_sum (fun i _ ↦ hB0 i) (Finset.mem_univ i)
    let D : ℝ := (∑ i, ‖finBasis ℝ E i‖) * 2 ^ (2 * N + 1) * ∑ i, B i
    have hD : 0 ≤ D := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (by positivity)) (Finset.sum_nonneg fun i _ ↦ hB0 i)
    refine ⟨C * D, mul_nonneg hC hD, fun p hp A hA hAr hA0 S hS lam hlam ↦ ?_⟩
    have hw (i) : ContDiff ℝ ∞ (v i p) := hv i p hp
    have hwK (i) : ∀ x ∉ closedBall x₀ r', v i p x = 0 := hvr' i p
    have hwc (i) : HasCompactSupport (v i p) :=
      HasCompactSupport.intro (isCompact_closedBall x₀ r') (hwK i)
    have hwB (i) : ∀ j ≤ 2 * N + 1, ∀ x, ‖iteratedFDeriv ℝ j (v i p) x‖ ≤ ∑ i, B i :=
      fun j hj x ↦ (hB i p hp j hj x).trans (hBsum i)
    have hAx₀ : A x₀ = 0 :=
      norm_eq_zero.1 ((norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := A) (x := x₀)).symm.trans
        (by rw [hA0 0 (by omega), norm_zero]))
    have hχ (x : E) (hx : A x ≠ 0) : ψ x = 1 :=
      hψ1 x (by_contra fun h ↦ hx (hAr x h))
    have hΦp : ContDiff ℝ ∞ (Φ p) := hΦ.comp (contDiff_prodMk_right p)
    have hstep := integral_cexp_mul_reducedAmplitude (μ := μ) hΦp hA hAx₀ hw hwc (hvψ p hp) hχ lam
    have hbound := hest p hp (reducedAmplitude A x₀ (finBasis ℝ E) fun i ↦ v i p)
      (contDiff_reducedAmplitude hA x₀ _ hw)
      (fun x hx ↦ reducedAmplitude_eq_zero isClosed_closedBall hwK hx)
      (fun j hj ↦ iteratedFDeriv_reducedAmplitude_eq_zero hA _ hw
        (fun i hi ↦ hA0 i (by omega)) hj) (D * S)
      (fun j hj x ↦ norm_iteratedFDeriv_reducedAmplitude_le hA x₀ _ hw
        (fun i hi y ↦ hS i (by omega) y) hwB hj x) lam hlam
    rw [← norm_neg, ← hstep] at hbound
    exact (norm_le_of_norm_I_mul_le hlam hbound).trans_eq (by ring)

end TauCeti
