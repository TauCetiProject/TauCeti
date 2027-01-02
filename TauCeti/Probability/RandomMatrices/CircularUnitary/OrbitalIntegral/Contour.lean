/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.DividedDifference.Contour
import TauCeti.LinearAlgebra.Vandermonde.Minor
import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.HarishChandraItzyksonZuber
import TauCeti.Topology.Perfect

/-!
# Recursion and contour form of the Harish-Chandra–Itzykson–Zuber integral

Let `A` and `B` be `n × n` complex matrices with eigenvalues `aᵢ` and `bⱼ`. The
Harish-Chandra–Itzykson–Zuber formula evaluates the product of the unitary orbital integral
`I(A, B) = ∫ exp (tr (A U B U⋆)) dU` with the Vandermonde determinants of both spectra, and so gives
no information when an eigenvalue of `A` or of `B` is repeated. This file derives two formulas that
apply to repeated eigenvalues.

The first is a recursion in the matrix size, which needs no assumption on the eigenvalues `aᵢ`: for
distinct `b₀, …, bₙ`,

`∏_{i ≥ 1} (a₀ - aᵢ) I(diag a, diag b) = n! ∑ⱼ wⱼ exp(a₀ bⱼ) I(diag a', diag b^(j))`,

where `a'` is `a` without `a₀`, `b^(j)` is `b` without `bⱼ`, and `wⱼ = ∏_{i ≠ j} (bⱼ - bᵢ)⁻¹`.

The second is for a matrix `A` with a simple eigenvalue `a` and all other eigenvalues equal to `c`,
and has no assumption on the eigenvalues of `B`. With `χ_B` the characteristic polynomial of `B`,

`(a - c)^(n-1) I(A, B) = (n-1)! exp(c tr B) (2πi)⁻¹ ∮ exp((a - c) z) / χ_B(z) dz`

over any circle that encloses the spectrum of `B`. The case `c = 0` is that of a matrix of rank one
with trace `a`. For `A = x x⋆` the integral is the Laplace transform of the quadratic form of `B` at
the random vector `U⋆ x`.

## The proof

Expand the determinant in the Harish-Chandra–Itzykson–Zuber formula of size `n + 1` along the row
of `a₀`. Each minor is the determinant in the formula of size `n`, and the Vandermonde determinant
of `a'` is a common factor. Cancel it for distinct `aᵢ`; the result extends to all `aᵢ` by
continuity. For distinct `bⱼ`, the quotients of Vandermonde determinants that remain are the weights
`wⱼ`.

If `a = (θ, 0, …, 0)`, the integrals on the right of the recursion are `1`, and its right side is
`n! ∑ⱼ wⱼ exp(θ bⱼ)`. By Hermite's formula this is a contour integral
(`DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul`), which is continuous in `b`, so
the identity extends to repeated `bⱼ`. Adding `c • 1` to `A` multiplies `I(A, B)` by `exp(c tr B)`.

## Main results

* `Matrix.prod_sub_mul_det_vandermonde_mul_unitaryOrbitalIntegral_diagonal`: the recursion
  multiplied by the Vandermonde determinant of `b`, for all `a` and `b`.
* `Matrix.prod_sub_mul_unitaryOrbitalIntegral_diagonal`: the recursion for distinct `bⱼ`.
* `Matrix.sub_pow_mul_unitaryOrbitalIntegral_eq_circleIntegral`: the contour form.
* `Matrix.pow_mul_unitaryOrbitalIntegral_eq_circleIntegral`: the case `c = 0`.
* `Matrix.integral_exp_mul_trace_eq_circleIntegral`: the integral of `exp (t tr (A U B U⋆))`.
* `Matrix.dotProduct_pow_mul_integral_exp_dotProduct_mulVec_eq_circleIntegral`: the Laplace
  transform of a quadratic form.

## References

* Harish-Chandra, *Differential operators on a semisimple Lie algebra*, Amer. J. Math. 79 (1957),
  87–120.
* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411–421.
* M. Potters and J.-P. Bouchaud, *A First Course in Random Matrix Theory*, Cambridge University
  Press, 2020, Chapter 10.
-/

public section

open Complex Finset MeasureTheory Metric TauCeti
open scoped Nat Real Topology

namespace Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Expansion along an eigenvalue -/

private theorem prod_sub_mul_det_vandermonde_mul_unitaryOrbitalIntegral_diagonal_of_injective
    {a : Fin (n + 1) → ℂ} (b : Fin (n + 1) → ℂ) (ha : Function.Injective a) :
    (∏ i : Fin n, (a i.succ - a 0)) * (vandermonde b).det *
        unitaryOrbitalIntegral (diagonal a) (diagonal b) =
      n ! * ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * exp (a 0 * b j) *
        ((vandermonde (b ∘ j.succAbove)).det *
          unitaryOrbitalIntegral (diagonal (a ∘ Fin.succ)) (diagonal (b ∘ j.succAbove))) := by
  have hV : (vandermonde (a ∘ Fin.succ)).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.2 (ha.comp (Fin.succ_injective n))
  have hΔ : (vandermonde a).det =
      (∏ i : Fin n, (a i.succ - a 0)) * (vandermonde (a ∘ Fin.succ)).det := by
    simpa [Function.comp_def] using neg_one_pow_mul_det_vandermonde a 0
  have h := det_vandermonde_mul_det_vandermonde_mul_unitaryOrbitalIntegral
    (isEigenvalueEnumeration_diagonal a) (isEigenvalueEnumeration_diagonal b)
  have hj (j : Fin (n + 1)) := det_vandermonde_mul_det_vandermonde_mul_unitaryOrbitalIntegral
    (isEigenvalueEnumeration_diagonal (a ∘ Fin.succ))
    (isEigenvalueEnumeration_diagonal (b ∘ j.succAbove))
  -- Cancel `Δ(a₁, …, aₙ)` between the formulas in sizes `n + 1` and `n`.
  rw [hΔ, prod_range_succ, det_succ_row_zero (of fun i j ↦ exp (a i * b j))] at h
  refine mul_left_cancel₀ hV ?_
  refine Eq.trans (by ring) (h.trans ?_)
  simp only [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hs : (of fun i k : Fin (n + 1) ↦ exp (a i * b k)).submatrix Fin.succ j.succAbove =
      of fun i k : Fin n ↦ exp ((a ∘ Fin.succ) i * (b ∘ j.succAbove) k) := rfl
  rw [hs, of_apply]
  linear_combination (-(n ! : ℂ) * (-1) ^ (j : ℕ) * exp (a 0 * b j)) * hj j

/-- **Expansion of the unitary orbital integral along an eigenvalue.** In size `n + 1`, for all
complex `a₀, …, aₙ` and `b₀, …, bₙ`, the product `∏_{i ≥ 1} (aᵢ - a₀) Δ(b) I(diag a, diag b)` equals
`n! ∑ⱼ (-1)ʲ exp(a₀ bⱼ) Δ(b^(j)) I(diag a', diag b^(j))`. Here `a' = (a₁, …, aₙ)`, `b^(j)` is `b`
without `bⱼ`, and `Δ` is the Vandermonde determinant. It is the cofactor expansion of the
determinant in the Harish-Chandra–Itzykson–Zuber formula along its first row, with `Δ(a')`
cancelled, so it remains informative when `a₁, …, aₙ` have repetitions. For distinct `bⱼ` see
`Matrix.prod_sub_mul_unitaryOrbitalIntegral_diagonal`. -/
theorem prod_sub_mul_det_vandermonde_mul_unitaryOrbitalIntegral_diagonal
    (a b : Fin (n + 1) → ℂ) :
    (∏ i : Fin n, (a i.succ - a 0)) * (vandermonde b).det *
        unitaryOrbitalIntegral (diagonal a) (diagonal b) =
      n ! * ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * exp (a 0 * b j) *
        ((vandermonde (b ∘ j.succAbove)).det *
          unitaryOrbitalIntegral (diagonal (a ∘ Fin.succ)) (diagonal (b ∘ j.succAbove))) := by
  have key : (fun a : Fin (n + 1) → ℂ ↦ (∏ i : Fin n, (a i.succ - a 0)) * (vandermonde b).det *
        unitaryOrbitalIntegral (diagonal a) (diagonal b)) =
      fun a ↦ n ! * ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * exp (a 0 * b j) *
        ((vandermonde (b ∘ j.succAbove)).det * unitaryOrbitalIntegral
          (diagonal (a ∘ Fin.succ)) (diagonal (b ∘ j.succAbove))) :=
    Continuous.ext_on dense_setOf_injective (by fun_prop) (by fun_prop) fun _ ha ↦
      prod_sub_mul_det_vandermonde_mul_unitaryOrbitalIntegral_diagonal_of_injective b ha
  exact congrFun key a

/-- **Recursion for the unitary orbital integral in the matrix size.** In size `n + 1`, for all
complex `a₀, …, aₙ` and for distinct `b₀, …, bₙ`,
`∏_{i ≥ 1} (a₀ - aᵢ) I(diag a, diag b) = n! ∑ⱼ wⱼ exp(a₀ bⱼ) I(diag a', diag b^(j))`, where
`a' = (a₁, …, aₙ)`, `b^(j)` is `b` without `bⱼ`, and `wⱼ = ∏_{i ≠ j} (bⱼ - bᵢ)⁻¹`. -/
theorem prod_sub_mul_unitaryOrbitalIntegral_diagonal (a : Fin (n + 1) → ℂ) {b : Fin (n + 1) → ℂ}
    (hb : Function.Injective b) :
    (∏ i : Fin n, (a 0 - a i.succ)) * unitaryOrbitalIntegral (diagonal a) (diagonal b) =
      n ! * ∑ j, Lagrange.nodalWeight univ b j * (exp (a 0 * b j) *
        unitaryOrbitalIntegral (diagonal (a ∘ Fin.succ)) (diagonal (b ∘ j.succAbove))) := by
  have h := prod_sub_mul_det_vandermonde_mul_unitaryOrbitalIntegral_diagonal a b
  have hj (j : Fin (n + 1)) := nodalWeight_mul_det_vandermonde (v := b) (j := j)
    fun i hi ↦ hb.ne hi
  have ha : ∏ i : Fin n, (a 0 - a i.succ) = (-1) ^ n * ∏ i : Fin n, (a i.succ - a 0) := by
    rw [← Fin.prod_const n (-1 : ℂ), ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by ring
  refine mul_left_cancel₀ (det_vandermonde_ne_zero_iff.2 hb) ?_
  calc _ = (-1) ^ n * ((∏ i : Fin n, (a i.succ - a 0)) * (vandermonde b).det *
        unitaryOrbitalIntegral (diagonal a) (diagonal b)) := by rw [ha]; ring
    _ = _ := by
      rw [h]
      simp only [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      linear_combination (-(n ! : ℂ) * exp (a 0 * b j) *
        unitaryOrbitalIntegral (diagonal (a ∘ Fin.succ)) (diagonal (b ∘ j.succAbove))) * hj j

/-! ### The contour integral -/

private theorem pow_mul_unitaryOrbitalIntegral_diagonal_single (θ : ℂ) {b : Fin (n + 1) → ℂ} {w : ℂ}
    {R : ℝ} (hb : Function.Injective b) (hbR : ∀ i, b i ∈ ball w R) :
    θ ^ n * unitaryOrbitalIntegral (diagonal (Pi.single 0 θ)) (diagonal b) =
      n ! * ((2 * π * I)⁻¹ * ∮ z in C(w, R), (∏ i, (z - b i))⁻¹ * exp (θ * z)) := by
  have h := prod_sub_mul_unitaryOrbitalIntegral_diagonal (Pi.single 0 θ) hb
  have h₀ : diagonal ((Pi.single 0 θ : Fin (n + 1) → ℂ) ∘ Fin.succ) = 0 := by
    ext i j
    simp [diagonal_apply]
  have hc := DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul
    (f := fun z ↦ exp (θ * z)) (Differentiable.diffContOnCl (by fun_prop)) hb hbR
  simp only [smul_eq_mul] at hc
  rw [hc]
  simpa [h₀, Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using h

private theorem pow_mul_unitaryOrbitalIntegral_diagonal_single_of_injective (θ : ℂ) (i : ι)
    {b : ι → ℂ} {w : ℂ} {R : ℝ} (hb : Function.Injective b) (hbR : ∀ j, b j ∈ ball w R) :
    θ ^ (Fintype.card ι - 1) * unitaryOrbitalIntegral (diagonal (Pi.single i θ)) (diagonal b) =
      (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), (∏ j, (z - b j))⁻¹ * exp (θ * z)) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  -- Relabel the rows and columns by `0, …, n`, with `i` labelled `0`.
  let e₀ : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let e : Fin (n + 1) ≃ ι := e₀.trans (Equiv.swap (e₀ 0) i)
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hd (d : ι → ℂ) : (diagonal d).reindex e.symm e.symm = diagonal (d ∘ e) := by
    ext j k
    simp [diagonal_apply]
  have hs : (Pi.single i θ : ι → ℂ) ∘ e = Pi.single 0 θ := by
    ext j
    simp [Pi.single_apply, ← he]
  rw [← unitaryOrbitalIntegral_reindex e.symm, hd, hd, hs, hn, Nat.add_sub_cancel,
    pow_mul_unitaryOrbitalIntegral_diagonal_single θ (hb.comp e.injective) fun j ↦ hbR (e j)]
  simp only [← e.prod_comp, Function.comp_apply]

private theorem pow_mul_unitaryOrbitalIntegral_diagonal_eq_circleIntegral (θ : ℂ) (i : ι)
    {b : ι → ℂ} {w : ℂ} {R : ℝ} (hbR : ∀ j, b j ∈ ball w R) :
    θ ^ (Fintype.card ι - 1) * unitaryOrbitalIntegral (diagonal (Pi.single i θ)) (diagonal b) =
      (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), (∏ j, (z - b j))⁻¹ * exp (θ * z)) := by
  have hU : IsOpen {d : ι → ℂ | ∀ j, d j ∈ ball w R} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_ball.preimage (continuous_apply j)
  -- Both sides are continuous in `b`, and agree when the entries of `b` are distinct.
  have key : Set.EqOn (fun d : ι → ℂ ↦ θ ^ (Fintype.card ι - 1) *
        unitaryOrbitalIntegral (diagonal (Pi.single i θ)) (diagonal d))
      (fun d ↦ (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), (∏ j, (z - d j))⁻¹ * exp (θ * z)))
      {d | ∀ j, d j ∈ ball w R} := by
    refine Set.EqOn.of_subset_closure (fun d hd ↦ ?_) (by fun_prop) ?_ Set.inter_subset_left
      (dense_setOf_injective.open_subset_closure_inter hU)
    · exact pow_mul_unitaryOrbitalIntegral_diagonal_single_of_injective θ i hd.2 hd.1
    have hf : AnalyticOnNhd ℂ (fun z ↦ exp (θ * z)) (sphere w |R|) := fun z _ ↦
      (analyticAt_const.mul analyticAt_id).cexp
    exact continuousOn_const.mul
      (continuousOn_const.mul hf.circleIntegral_prod_sub_inv_smul.continuousOn)
  exact key hbR

/-- **Contour form of the Harish-Chandra–Itzykson–Zuber formula for a matrix with a simple and a
repeated eigenvalue.** Let `A` and `B` be `n × n` complex matrices. Suppose that the eigenvalues of
`A` are `a`, once, and `c`, `n - 1` times, and that the spectrum of `B` lies in a disc. Then
`(a - c)^(n-1) I(A, B) = (n-1)! exp(c tr B) (2πi)⁻¹ ∮ exp((a - c) z) / χ_B(z) dz` over the boundary
circle, where `χ_B` is the characteristic polynomial of `B`. The eigenvalues of `B` may be
repeated. -/
theorem sub_pow_mul_unitaryOrbitalIntegral_eq_circleIntegral {A B : Matrix ι ι ℂ} {i : ι}
    {a c w : ℂ} {R : ℝ} (hA : A.IsEigenvalueEnumeration (Function.update (fun _ ↦ c) i a))
    (hB : spectrum ℂ B ⊆ ball w R) :
    (a - c) ^ (Fintype.card ι - 1) * unitaryOrbitalIntegral A B =
      (Fintype.card ι - 1)! * exp (c * B.trace) *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp ((a - c) * z) / B.charpoly.eval z) := by
  obtain ⟨b, hb⟩ := exists_isEigenvalueEnumeration B
  have hbR (j : ι) : b j ∈ ball w R := hB (hb.range_eq_spectrum ▸ Set.mem_range_self j)
  have hd : diagonal (Function.update (fun _ ↦ c) i a) =
      diagonal (Pi.single i (a - c)) + c • (1 : Matrix ι ι ℂ) := by
    ext j k
    obtain rfl | hj := eq_or_ne j i <;> obtain rfl | hk := eq_or_ne j k <;> simp [*]
  have hχ (z : ℂ) : B.charpoly.eval z = ∏ j, (z - b j) := by
    simp [isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hb, Polynomial.eval_prod]
  rw [unitaryOrbitalIntegral_comm, unitaryOrbitalIntegral_eq_diagonal_right B hA, hd,
    unitaryOrbitalIntegral_comm, unitaryOrbitalIntegral_add_smul_one_left,
    unitaryOrbitalIntegral_eq_diagonal_right _ hb]
  simp only [hχ, div_eq_inv_mul]
  linear_combination exp (c * B.trace) *
    pow_mul_unitaryOrbitalIntegral_diagonal_eq_circleIntegral (a - c) i hbR

/-- **Contour form of the rank-one Harish-Chandra–Itzykson–Zuber formula.** Let `A` and `B` be
`n × n` complex matrices. Suppose that the eigenvalues of `A` are `θ`, once, and `0`, `n - 1` times,
as for a matrix of rank one and trace `θ`, and that the spectrum of `B` lies in a disc. Then
`θ^(n-1) I(A, B) = (n-1)! (2πi)⁻¹ ∮ exp(θ z) / χ_B(z) dz` over the boundary circle, where `χ_B` is
the characteristic polynomial of `B`. The eigenvalues of `B` may be repeated. -/
theorem pow_mul_unitaryOrbitalIntegral_eq_circleIntegral {A B : Matrix ι ι ℂ} {i : ι} {θ w : ℂ}
    {R : ℝ} (hA : A.IsEigenvalueEnumeration (Pi.single i θ)) (hB : spectrum ℂ B ⊆ ball w R) :
    θ ^ (Fintype.card ι - 1) * unitaryOrbitalIntegral A B =
      (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp (θ * z) / B.charpoly.eval z) := by
  simpa using sub_pow_mul_unitaryOrbitalIntegral_eq_circleIntegral (c := 0) hA hB

/-- **The Harish-Chandra–Itzykson–Zuber integral as a contour integral.** Let `A` and `B` be `n × n`
complex matrices, where the eigenvalues of `A` are `a`, once, and `c ≠ a`, `n - 1` times, and the
spectrum of `B` lies in a disc. Then, for `t ≠ 0`, `∫ exp(t tr(A U B U⋆)) dU` is
`(n-1)! exp(t c tr B) / (t (a - c))^(n-1)` times `(2πi)⁻¹ ∮ exp(t (a - c) z) / χ_B(z) dz`. -/
theorem integral_exp_mul_trace_eq_circleIntegral {A B : Matrix ι ι ℂ} {i : ι} {a c w : ℂ} {R : ℝ}
    (hA : A.IsEigenvalueEnumeration (Function.update (fun _ ↦ c) i a)) (hac : a ≠ c)
    (hB : spectrum ℂ B ⊆ ball w R) {t : ℂ} (ht : t ≠ 0) :
    ∫ U : unitaryGroup ι ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup ι ℂ) =
      (Fintype.card ι - 1)! * exp (t * c * B.trace) / (t * (a - c)) ^ (Fintype.card ι - 1) *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp (t * (a - c) * z) / B.charpoly.eval z) := by
  have hA' : (t • A).IsEigenvalueEnumeration (Function.update (fun _ ↦ t * c) i (t * a)) := by
    convert hA.smul t using 1
    ext j
    obtain rfl | hj := eq_or_ne j i <;> simp [*]
  have h := sub_pow_mul_unitaryOrbitalIntegral_eq_circleIntegral hA' hB
  rw [← mul_sub, unitaryOrbitalIntegral_smul_left_eq_integral] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (mul_ne_zero ht (sub_ne_zero.2 hac))),
    mul_comm, h]

/-- **The Laplace transform of a quadratic form as a contour integral.** For vectors `x`, `y` with
`n ≥ 1` entries and an `n × n` complex matrix `B` with spectrum in a disc,
`(y ⬝ x)^(n-1) ∫ exp(y ⬝ U B U⋆ x) dU = (n-1)! (2πi)⁻¹ ∮ exp((y ⬝ x) z) / χ_B(z) dz`, with the
bilinear dot product. For `y = conj x`, the exponent is the quadratic form of `B` at the vector
`U⋆ x`. -/
theorem dotProduct_pow_mul_integral_exp_dotProduct_mulVec_eq_circleIntegral [Nonempty ι]
    {B : Matrix ι ι ℂ} {w : ℂ} {R : ℝ} (hB : spectrum ℂ B ⊆ ball w R) (x y : ι → ℂ) :
    (y ⬝ᵥ x) ^ (Fintype.card ι - 1) *
        ∫ U : unitaryGroup ι ℂ, exp (y ⬝ᵥ (U.val * B * star U.val) *ᵥ x)
          ∂haarProb (unitaryGroup ι ℂ) =
      (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp ((y ⬝ᵥ x) * z) / B.charpoly.eval z) := by
  let i := Classical.arbitrary ι
  have hA : (vecMulVec x y).IsEigenvalueEnumeration (Pi.single i (y ⬝ᵥ x)) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
    rw [isEigenvalueEnumeration_iff_charpoly_eq_prod, charpoly_vecMulVec,
      ← mul_prod_erase _ _ (mem_univ i), prod_congr rfl (g := fun _ ↦ Polynomial.X) fun j hj ↦ by
        simp [ne_of_mem_erase hj], prod_const, card_erase_of_mem (mem_univ i), card_univ, hm]
    simp [Polynomial.smul_eq_C_mul, pow_succ', dotProduct_comm x y]
    ring
  rw [← pow_mul_unitaryOrbitalIntegral_eq_circleIntegral hA hB, unitaryOrbitalIntegral_def]
  congr 1
  refine integral_congr_ae (.of_forall fun U ↦ congrArg exp ?_)
  simp only [Matrix.mul_assoc, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm x,
    vecMul_vecMul]

end Matrix
