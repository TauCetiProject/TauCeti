/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.Hadamard.Bounds
import TauCeti.Analysis.Calculus.Hadamard.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Analysis.Fourier.StationaryPhase.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.Support.Bilinear

/-!
# Oscillatory integrals with amplitudes vanishing at a nondegenerate critical point

Let `Φ p` be a smooth family of real phases on a finite-dimensional real vector space `E`, with a
common nondegenerate critical point `x₀` for all `p` in a compact set `T` of parameters. If a
`C^{2N}` amplitude `A` with values in a complex normed space is supported near `x₀` and vanishes to
order `2N` at `x₀`, then

`‖∫ exp (i λ Φ p x) A(x) dx‖ ≤ C S λ^{-N}`,  `λ > 0`,

where `S` bounds the derivatives of `A` of order at most `2N`, and `C` depends neither on `A` nor
on `p ∈ T` nor on `λ` (`ContDiff.exists_norm_integral_cexp_smul_le_of_iteratedFDeriv_eq_zero`).

This is the estimate behind the remainder in the method of stationary phase: each order of decay
in `λ` costs two orders of vanishing at the critical point.

## Proof

The proof is by induction on `N`. For `N = 0` the integral is at most `S` times the volume of the
support. For `N > 0` the amplitude vanishes at `x₀`, and Hadamard's factorization writes
`A(x) = H(x)(x - x₀)`. Near `x₀` the displacement `x - x₀` is a combination of the partial
derivatives of `Φ p` (`ContDiff.exists_sum_fderiv_smul_eq_smul_sub`). Hence `A = ∑ᵢ ∂ᵢ(Φ p) bᵢ` for
functions `bᵢ` that vanish at `x₀` to one order less than `A` and have one derivative less. An
integration by parts replaces `A` by `(i/λ) ∑ᵢ ∂ᵢ bᵢ`, which vanishes to two orders less than `A`
and has two derivatives less.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Section 7.7.
* A. Grigis and J. Sjöstrand, *Microlocal Analysis for Differential Operators*, Cambridge
  University Press, 1994, Chapter 2.
-/

public section

open Complex MeasureTheory Metric Module Set
open scoped ContDiff

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-! ### One integration by parts -/

/-- The function `x ↦ H(x)(w x)`, with `H` the Hadamard factor of `A` based at `x₀`. -/
private noncomputable def fieldFactor (A : E → V) (x₀ : E) (w : E → E) (x : E) : V :=
  hadamardFactor A x₀ x (w x)

private theorem contDiff_hadamardFactor_nat {A : E → V} {n : ℕ} (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (x₀ : E) : ContDiff ℝ n (hadamardFactor A x₀) :=
  mod_cast ContDiff.contDiff_hadamardFactor_of_succ (n : ℕ∞) A (mod_cast hA) x₀

private theorem contDiff_fieldFactor {A : E → V} {n : ℕ} (hA : ContDiff ℝ (n + 1 : ℕ) A) (x₀ : E)
    {w : E → E} (hw : ContDiff ℝ n w) : ContDiff ℝ n (fieldFactor A x₀ w) :=
  (contDiff_hadamardFactor_nat hA x₀).clm_apply hw

/-- The derivatives of `fieldFactor A x₀ w` are bounded by those of `A` and `w`. -/
private theorem norm_iteratedFDeriv_fieldFactor_le {A : E → V} {n : ℕ}
    (hA : ContDiff ℝ (n + 1 : ℕ) A) (x₀ : E) {w : E → E} (hw : ContDiff ℝ n w) {S B : ℝ}
    (hS : ∀ j ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ j A x‖ ≤ S)
    (hB : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j w x‖ ≤ B) {j : ℕ} (hj : j ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ j (fieldFactor A x₀ w) x‖ ≤ 2 ^ n * (S * B) := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _) x₀)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) x₀)
  have h := (ContinuousLinearMap.id ℝ (E →L[ℝ] V)).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
    ContinuousLinearMap.norm_id_le (contDiff_hadamardFactor_nat hA x₀) hw (x := x)
    (fun p hp ↦ (hA.of_le (mod_cast Nat.succ_le_succ hp)).norm_iteratedFDeriv_hadamardFactor_le
      x₀ x fun t _ ↦ hS (p + 1) (Nat.succ_le_succ hp) _)
    (fun p hp ↦ hB p hp x) hj
  -- The bilinear map is evaluation, written as the identity of the space of linear maps.
  refine (show ‖iteratedFDeriv ℝ j (fieldFactor A x₀ w) x‖ ≤ 2 ^ j * (S * B) from h).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (mul_nonneg hS0 hB0)

/-- If `A` vanishes to order `n + 1` at `x₀`, then `fieldFactor A x₀ w` vanishes to order `n`. -/
private theorem iteratedFDeriv_fieldFactor_eq_zero {A : E → V} {n : ℕ}
    (hA : ContDiff ℝ (n + 1 : ℕ) A) {x₀ : E} {w : E → E} (hw : ContDiff ℝ n w)
    (hA0 : ∀ j < n + 1, iteratedFDeriv ℝ j A x₀ = 0) {j : ℕ} (hj : j < n) :
    iteratedFDeriv ℝ j (fieldFactor A x₀ w) x₀ = 0 :=
  iteratedFDeriv_clm_apply_eq_zero_of_lt_add (m := n) (n := 0)
    (contDiff_hadamardFactor_nat hA x₀).contDiffAt hw.contDiffAt
    (fun i hi ↦ (hA.of_le (mod_cast Nat.succ_le_succ hi.le)
      ).iteratedFDeriv_hadamardFactor_self_eq_zero (hA0 (i + 1) (Nat.succ_lt_succ hi)))
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by simpa using hj) (mod_cast hj.le)

variable {ι : Type*} [Fintype ι]

/-- The amplitude `∑ᵢ ∂_{eᵢ} (H · wᵢ)` produced from `A` by one integration by parts, where `H` is
the Hadamard factor of `A` based at `x₀`. -/
private noncomputable def reducedAmplitude (A : E → V) (x₀ : E) (e : ι → E) (w : ι → E → E)
    (x : E) : V :=
  ∑ i, fderiv ℝ (fieldFactor A x₀ (w i)) x (e i)

private theorem contDiff_reducedAmplitude {A : E → V} {n : ℕ} (hA : ContDiff ℝ (n + 2 : ℕ) A)
    (x₀ : E) (e : ι → E) {w : ι → E → E} (hw : ∀ i, ContDiff ℝ (n + 1 : ℕ) (w i)) :
    ContDiff ℝ n (reducedAmplitude A x₀ e w) :=
  ContDiff.sum fun i _ ↦
    (contDiff_fieldFactor hA x₀ (hw i)).fderiv_apply_const (mod_cast le_rfl) (e i)

private theorem iteratedFDeriv_reducedAmplitude {A : E → V} {n : ℕ}
    (hA : ContDiff ℝ (n + 2 : ℕ) A) (x₀ : E) (e : ι → E) {w : ι → E → E}
    (hw : ∀ i, ContDiff ℝ (n + 1 : ℕ) (w i)) {j : ℕ} (hj : j ≤ n) (x : E) :
    iteratedFDeriv ℝ j (reducedAmplitude A x₀ e w) x =
      ∑ i, iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (fieldFactor A x₀ (w i)) y (e i)) x := by
  have heq : reducedAmplitude A x₀ e w =
      fun y ↦ ∑ i, fderiv ℝ (fieldFactor A x₀ (w i)) y (e i) := by
    funext y
    rw [reducedAmplitude]
  rw [heq, iteratedFDeriv_fun_sum_apply fun i _ ↦
    ((contDiff_fieldFactor hA x₀ (hw i)).fderiv_apply_const
      (mod_cast Nat.succ_le_succ hj) (e i)).contDiffAt]

/-- The reduced amplitude loses two derivatives. -/
private theorem norm_iteratedFDeriv_reducedAmplitude_le {A : E → V} {n : ℕ}
    (hA : ContDiff ℝ (n + 2 : ℕ) A) (x₀ : E) (e : ι → E) {w : ι → E → E}
    (hw : ∀ i, ContDiff ℝ (n + 1 : ℕ) (w i)) {S B : ℝ}
    (hS : ∀ j ≤ n + 2, ∀ x, ‖iteratedFDeriv ℝ j A x‖ ≤ S)
    (hB : ∀ i, ∀ j ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ j (w i) x‖ ≤ B) {j : ℕ} (hj : j ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ j (reducedAmplitude A x₀ e w) x‖ ≤ (∑ i, ‖e i‖) * 2 ^ (n + 1) * B * S := by
  rw [iteratedFDeriv_reducedAmplitude hA x₀ e hw hj x]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (fieldFactor A x₀ (w i)) y (e i)) x‖
      ≤ ∑ i, 2 ^ (n + 1) * (S * B) * ‖e i‖ :=
        Finset.sum_le_sum fun i _ ↦
          (contDiff_fieldFactor hA x₀ (hw i)).norm_iteratedFDeriv_fderiv_apply_le_of_forall_le
            (by simp) (fun _ hk ↦ norm_iteratedFDeriv_fieldFactor_le hA x₀ (hw i) hS (hB i) hk)
            (e i) j hj x
    _ = (∑ i, ‖e i‖) * 2 ^ (n + 1) * B * S := by
        rw [← Finset.mul_sum]
        ring

/-- The reduced amplitude vanishes to two orders less than the amplitude. -/
private theorem iteratedFDeriv_reducedAmplitude_eq_zero {A : E → V} {n : ℕ}
    (hA : ContDiff ℝ (n + 2 : ℕ) A) {x₀ : E} (e : ι → E) {w : ι → E → E}
    (hw : ∀ i, ContDiff ℝ (n + 1 : ℕ) (w i))
    (hA0 : ∀ j < n + 2, iteratedFDeriv ℝ j A x₀ = 0) {j : ℕ} (hj : j < n) :
    iteratedFDeriv ℝ j (reducedAmplitude A x₀ e w) x₀ = 0 := by
  rw [iteratedFDeriv_reducedAmplitude hA x₀ e hw hj.le x₀]
  refine Finset.sum_eq_zero fun i _ ↦ norm_le_zero_iff.1 ?_
  refine ((contDiff_fieldFactor hA x₀ (hw i)).norm_iteratedFDeriv_fderiv_apply_le (i := j)
    (by simpa using mod_cast Nat.succ_le_succ hj.le) (e i) x₀).trans_eq ?_
  rw [iteratedFDeriv_fieldFactor_eq_zero hA (hw i) hA0 (Nat.succ_lt_succ hj), norm_zero, zero_mul]

/-- The reduced amplitude vanishes off any closed set off which the fields `w i` vanish. -/
private theorem reducedAmplitude_eq_zero {A : E → V} {x₀ : E} {e : ι → E} {w : ι → E → E}
    {K : Set E} (hK : IsClosed K) (hwK : ∀ i, ∀ x ∉ K, w i x = 0) {x : E} (hx : x ∉ K) :
    reducedAmplitude A x₀ e w x = 0 := by
  rw [reducedAmplitude]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : EqOn (fieldFactor A x₀ (w i)) (fun _ ↦ 0) Kᶜ := fun y hy ↦ by
    rw [fieldFactor, hwK i y hy, map_zero]
  rw [fderiv_eq_zero_of_eqOn_const ℝ hK.isOpen_compl h hx, zero_apply]

/-- If `∑ᵢ ∂_{eᵢ}φ wᵢ = χ (x - x₀)`, with `χ = 1` wherever `A ≠ 0`, and `A` vanishes at `x₀`, then
`A = ∑ᵢ ∂_{eᵢ}φ · (H · wᵢ)`, where `H` is the Hadamard factor of `A`. -/
private theorem sum_fderiv_smul_fieldFactor [CompleteSpace V] {φ : E → ℝ} {A : E → V}
    (hA : ContDiff ℝ 1 A) {x₀ : E} (hA0 : A x₀ = 0) {e : ι → E} {w : ι → E → E} {χ : E → ℝ}
    (hw : ∀ x, ∑ i, fderiv ℝ φ x (e i) • w i x = χ x • (x - x₀))
    (hχ : ∀ x, A x ≠ 0 → χ x = 1) (x : E) :
    ∑ i, fderiv ℝ φ x (e i) • fieldFactor A x₀ (w i) x = A x := by
  have hfac : hadamardFactor A x₀ x (x - x₀) = A x := by
    rw [← ContDiff.sub_eq_hadamardFactor_apply A hA x₀ x, hA0, sub_zero]
  calc ∑ i, fderiv ℝ φ x (e i) • fieldFactor A x₀ (w i) x
      = hadamardFactor A x₀ x (∑ i, fderiv ℝ φ x (e i) • w i x) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, fieldFactor]
    _ = χ x • A x := by rw [hw x, map_smul, hfac]
    _ = A x := by
        by_cases hx : A x = 0
        · rw [hx, smul_zero]
        · rw [hχ x hx, one_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **One integration by parts.** Under the factorization of `sum_fderiv_smul_fieldFactor`, `iλ`
times the oscillatory integral of `A` is minus that of the reduced amplitude. -/
private theorem integral_cexp_smul_reducedAmplitude [CompleteSpace V] {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) {A : E → V} (hA : ContDiff ℝ 2 A) {x₀ : E} (hA0 : A x₀ = 0) {e : ι → E}
    {w : ι → E → E} (hwd : ∀ i, ContDiff ℝ 1 (w i)) (hwc : ∀ i, HasCompactSupport (w i))
    {χ : E → ℝ} (hw : ∀ x, ∑ i, fderiv ℝ φ x (e i) • w i x = χ x • (x - x₀))
    (hχ : ∀ x, A x ≠ 0 → χ x = 1) (lam : ℝ) :
    (lam * I : ℂ) • ∫ x, cexp (((lam * φ x : ℝ) : ℂ) * I) • A x ∂μ =
      -∫ x, cexp (((lam * φ x : ℝ) : ℂ) * I) • reducedAmplitude A x₀ e w x ∂μ := by
  have hb (i : ι) : ContDiff ℝ 1 (fieldFactor A x₀ (w i)) :=
    mod_cast contDiff_fieldFactor (n := 1) (mod_cast hA) x₀ (mod_cast hwd i)
  have hbc (i : ι) : HasCompactSupport (fieldFactor A x₀ (w i)) :=
    (hwc i).clm_apply_apply_right (ContinuousLinearMap.apply ℝ V) (hadamardFactor A x₀)
  have h := hφ.integral_cexp_smul_sum_fderiv (μ := μ) e hb hbc lam
  simp only [sum_fderiv_smul_fieldFactor (hA.of_le one_le_two) hA0 hw hχ] at h
  simp only [ofReal_mul, reducedAmplitude]
  rw [h, neg_neg]

/-! ### The estimate -/

/-- Dividing an estimate for `iλJ` by `λ` gains one power of `λ⁻¹`. -/
private theorem norm_le_of_norm_mul_I_smul_le {J : V} {lam D : ℝ} (hlam : 0 < lam) {N : ℕ}
    (h : ‖(lam * I : ℂ) • J‖ ≤ D * lam⁻¹ ^ N) : ‖J‖ ≤ D * lam⁻¹ ^ (N + 1) := by
  rw [norm_smul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hlam.le] at h
  calc ‖J‖ = lam⁻¹ * (lam * ‖J‖) := (inv_mul_cancel_left₀ hlam.ne' _).symm
    _ ≤ lam⁻¹ * (D * lam⁻¹ ^ N) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hlam.le)
    _ = D * lam⁻¹ ^ (N + 1) := by ring

/-- **Oscillatory integrals with amplitudes vanishing at a nondegenerate critical point.** Let
`Φ p`, `p ∈ T`, be a smooth family of real phases with parameters in a compact set `T`, and let
`x₀` be a nondegenerate critical point of every `Φ p`. There is a radius `ρ > 0` such that for all
`N` and `r < ρ`, every `C^{2N}` amplitude `A` with values in a complex normed space that is
supported in the closed ball of radius `r` about `x₀`, vanishes to order `2N` at `x₀` and has
derivatives of order at most `2N` bounded by `S` satisfies
`‖∫ exp (i λ Φ p x) • A x dx‖ ≤ C S λ^{-N}` for `λ > 0`, with `C` independent of `A`, `p` and
`λ`. -/
theorem _root_.ContDiff.exists_norm_integral_cexp_smul_le_of_iteratedFDeriv_eq_zero {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Φ : P → E → ℝ}
    (hΦ : ContDiff ℝ ∞ fun q : P × E ↦ Φ q.1 q.2) {T : Set P} (hT : IsCompact T) {x₀ : E}
    (hcrit : ∀ p ∈ T, fderiv ℝ (Φ p) x₀ = 0)
    (hinv : ∀ p ∈ T, (fderiv ℝ (fderiv ℝ (Φ p)) x₀).IsInvertible) :
    ∃ ρ > 0, ∀ (N : ℕ), ∀ r < ρ, ∃ C, 0 ≤ C ∧ ∀ p ∈ T, ∀ (V : Type u) [NormedAddCommGroup V]
      [NormedSpace ℂ V] (A : E → V), ContDiff ℝ (2 * N : ℕ) A →
      (∀ x ∉ closedBall x₀ r, A x = 0) → (∀ j < 2 * N, iteratedFDeriv ℝ j A x₀ = 0) →
      ∀ S : ℝ, (∀ j ≤ 2 * N, ∀ x, ‖iteratedFDeriv ℝ j A x‖ ≤ S) → ∀ lam : ℝ, 0 < lam →
        ‖∫ x, cexp (((lam * Φ p x : ℝ) : ℂ) * I) • A x ∂μ‖ ≤ C * S * lam⁻¹ ^ N := by
  obtain ⟨ρ, hρ, hfields⟩ := ContDiff.exists_sum_fderiv_smul_eq_smul_sub (finBasis ℝ E) (n := ⊤)
    (by simpa using hΦ) hT hcrit hinv
  refine ⟨ρ, hρ, fun N ↦ ?_⟩
  induction N with
  | zero =>
    refine fun r _ ↦ ⟨μ.real (closedBall x₀ r), measureReal_nonneg, ?_⟩
    intro p _ V _ _ A _ hAr _ S hS lam _
    calc ‖∫ x, cexp (((lam * Φ p x : ℝ) : ℂ) * I) • A x ∂μ‖
        ≤ ∫ x, ‖A x‖ ∂μ := (norm_integral_le_integral_norm _).trans_eq
          (by simp only [norm_smul, norm_exp_ofReal_mul_I, one_mul])
      _ ≤ S * μ.real (closedBall x₀ r) := integral_norm_le_of_forall_compl_eq_zero
          (isCompact_closedBall x₀ r).measure_lt_top
          (fun x _ ↦ norm_iteratedFDeriv_zero.symm.trans_le (hS 0 (Nat.zero_le _) x)) hAr
      _ = μ.real (closedBall x₀ r) * S * lam⁻¹ ^ 0 := by rw [pow_zero, mul_one, mul_comm]
  | succ N ih =>
    intro r hr
    obtain ⟨r', hr', v, ψ, hv, hvr', hvB, hψ1, hvψ⟩ := hfields r hr
    obtain ⟨C, hC, hest⟩ := ih r' hr'
    -- Uniform bounds for the derivatives of the fields in the space variable.
    choose B hB0 hB using fun i ↦ hvB i (2 * N + 1) (mod_cast le_top)
    have hBsum (i) : B i ≤ ∑ i, B i :=
      Finset.single_le_sum (fun i _ ↦ hB0 i) (Finset.mem_univ i)
    let D : ℝ := (∑ i, ‖finBasis ℝ E i‖) * 2 ^ (2 * N + 1) * ∑ i, B i
    have hD : 0 ≤ D := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (by positivity)) (Finset.sum_nonneg fun i _ ↦ hB0 i)
    refine ⟨C * D, mul_nonneg hC hD, fun p hp V _ _ A hA hAr hA0 S hS lam hlam ↦ ?_⟩
    by_cases hV : CompleteSpace V
    swap
    · have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _) x₀)
      rw [integral_of_not_completeSpace hV, norm_zero]
      positivity
    have hw (i) {m : ℕ} : ContDiff ℝ m (v i p) := (hv i p hp).of_le (mod_cast le_top)
    have hwK (i) : ∀ x ∉ closedBall x₀ r', v i p x = 0 := hvr' i p
    have hwc (i) : HasCompactSupport (v i p) :=
      HasCompactSupport.intro (isCompact_closedBall x₀ r') (hwK i)
    have hwB (i) : ∀ j ≤ 2 * N + 1, ∀ x, ‖iteratedFDeriv ℝ j (v i p) x‖ ≤ ∑ i, B i :=
      fun j hj x ↦ (hB i p hp j hj x).trans (hBsum i)
    have hAx₀ : A x₀ = 0 := norm_eq_zero.1 (norm_iteratedFDeriv_zero.symm.trans
      (by rw [hA0 0 (by omega), norm_zero]))
    have hΦp : ContDiff ℝ ∞ (Φ p) := hΦ.comp (contDiff_prodMk_right p)
    have hstep := integral_cexp_smul_reducedAmplitude (μ := μ) (hΦp.of_le (mod_cast le_top))
      (hA.of_le (mod_cast (by omega : 2 ≤ 2 * (N + 1)))) hAx₀ (fun i ↦ mod_cast hw i (m := 1)) hwc
      (hvψ p hp) (fun x hx ↦ hψ1 x (by_contra fun h ↦ hx (hAr x h))) lam
    have hbound := hest p hp V (reducedAmplitude A x₀ (finBasis ℝ E) fun i ↦ v i p)
      (contDiff_reducedAmplitude hA x₀ _ fun i ↦ hw i)
      (fun x hx ↦ reducedAmplitude_eq_zero isClosed_closedBall hwK hx)
      (fun j hj ↦ iteratedFDeriv_reducedAmplitude_eq_zero hA _ (fun i ↦ hw i) hA0 hj) (D * S)
      (fun j hj x ↦ norm_iteratedFDeriv_reducedAmplitude_le hA x₀ _ (fun i ↦ hw i) hS hwB hj x)
      lam hlam
    rw [← norm_neg, ← hstep] at hbound
    exact (norm_le_of_norm_mul_I_smul_le hlam hbound).trans_eq (by ring)

end TauCeti
