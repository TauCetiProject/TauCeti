/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.DividedDifference.Contour
import TauCeti.Analysis.Contour.Cauchy.Circle
import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.HarishChandraItzyksonZuber
import TauCeti.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Topology.Perfect

/-!
# Contour form of the Harish-Chandra–Itzykson–Zuber integral

Let `A` and `B` be `n × n` complex matrices, and let `I(A, B) = ∫ exp (tr (A U B U⋆)) dU` be their
unitary orbital integral. The Harish-Chandra–Itzykson–Zuber formula evaluates the product of
`I(A, B)` with the Vandermonde determinants of both spectra, and so gives no information when an
eigenvalue of `A` or of `B` is repeated. This file treats the case that the eigenvalues of `A`,
listed with multiplicity, consist of one distinguished entry `a` and the constant entry `c` at the
other `n - 1` places. The value `a` may be equal to `c`. Nothing is assumed of the eigenvalues of
`B`. With `χ_B` the characteristic polynomial of `B`,

`(a - c)^(n-1) I(A, B) = (n-1)! exp(c tr B) (2πi)⁻¹ ∮ exp((a - c) z) / χ_B(z) dz`

over any circle that encloses the spectrum of `B`. The case `c = 0` includes every matrix `A` of
rank one, with `a` the trace of `A`. For `A = x yᵀ` the integral is that of `exp(y ⬝ U B U⋆ x)`.

These identities are scaled: they determine the integral if the prefactor is not zero, which for
`n ≥ 2` means `a ≠ c`. If `a = c`, then all eigenvalues of `A` are `c`, and the integral is
`exp(c tr B)`. `Matrix.integral_exp_mul_trace_eq_ite` states both cases without a prefactor.

## The proof

Let `a = (θ, 0, …, 0)` and let the `bⱼ` be distinct. In the recursion
`Matrix.prod_sub_mul_unitaryOrbitalIntegral_diagonal` along the entry `θ` the integrals on the right
are `1`, and the right side is `n! ∑ⱼ wⱼ exp(θ bⱼ)` in size `n + 1`, with the nodal weights
`wⱼ = ∏_{i ≠ j} (bⱼ - bᵢ)⁻¹`. By Hermite's formula this is a contour integral
(`DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul`), which is continuous in `b`
(`TauCeti.Contour.analyticOnNhd_circleIntegral_prod_sub_inv_smul`), so the identity extends to
repeated `bⱼ`. Adding `c • 1` to `A` multiplies `I(A, B)` by `exp(c tr B)`.

## Main results

* `Matrix.sub_pow_mul_unitaryOrbitalIntegral_eq_circleIntegral`: the scaled contour form.
* `Matrix.pow_mul_unitaryOrbitalIntegral_eq_circleIntegral`: the case `c = 0`.
* `Matrix.integral_exp_mul_trace_eq_circleIntegral`: the integral of `exp (t tr (A U B U⋆))`, if the
  prefactor `(t (a - c))^(n-1)` is not zero.
* `Matrix.integral_exp_mul_trace_eq_ite`: the same integral for all `a`, `c` and `t`.
* `Matrix.dotProduct_pow_mul_integral_exp_dotProduct_mulVec_eq_circleIntegral`: the scaled contour
  form of the integral of `exp (y ⬝ U B U⋆ x)`.

## References

* Harish-Chandra, *Differential operators on a semisimple Lie algebra*, Amer. J. Math. 79 (1957),
  87–120.
* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411–421.
* M. Potters and J.-P. Bouchaud, *A First Course in Random Matrix Theory*, Cambridge University
  Press, 2020, Chapter 10.
-/

public section

open Complex Finset MeasureTheory Metric TauCeti
open scoped Nat Real

namespace Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem pow_mul_unitaryOrbitalIntegral_diagonal_single (p : Fin (n + 1)) (θ : ℂ)
    {b : Fin (n + 1) → ℂ} {w : ℂ} {R : ℝ} (hb : Function.Injective b) (hbR : ∀ i, b i ∈ ball w R) :
    θ ^ n * unitaryOrbitalIntegral (diagonal (Pi.single p θ)) (diagonal b) =
      n ! * ((2 * π * I)⁻¹ * ∮ z in C(w, R), (∏ i, (z - b i))⁻¹ * exp (θ * z)) := by
  have h := prod_sub_mul_unitaryOrbitalIntegral_diagonal p (Pi.single p θ) hb
  have h₀ : diagonal ((Pi.single p θ : Fin (n + 1) → ℂ) ∘ p.succAbove) = 0 := by
    ext i j
    simp [diagonal_apply, Fin.succAbove_ne]
  have hc := DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul
    (f := fun z ↦ exp (θ * z)) (Differentiable.diffContOnCl (by fun_prop)) univ_nonempty hb.injOn
    fun i _ ↦ hbR i
  simp only [smul_eq_mul] at hc
  rw [hc]
  simpa [h₀, Fin.succAbove_ne] using h

private theorem pow_mul_unitaryOrbitalIntegral_diagonal_single_of_injective (θ : ℂ) (i : ι)
    {b : ι → ℂ} {w : ℂ} {R : ℝ} (hb : Function.Injective b) (hbR : ∀ j, b j ∈ ball w R) :
    θ ^ (Fintype.card ι - 1) * unitaryOrbitalIntegral (diagonal (Pi.single i θ)) (diagonal b) =
      (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), (∏ j, (z - b j))⁻¹ * exp (θ * z)) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  -- Relabel the rows and columns by `0, …, n`.
  let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  have hI : unitaryOrbitalIntegral (diagonal (Pi.single i θ)) (diagonal b) =
      unitaryOrbitalIntegral (diagonal (Pi.single (e i) θ)) (diagonal (b ∘ e.symm)) := by
    rw [← unitaryOrbitalIntegral_reindex e]
    simp only [reindex_apply, submatrix_diagonal_equiv, Pi.single_comp_equiv, Equiv.symm_symm]
  have hprod (z : ℂ) : ∏ j, (z - (b ∘ e.symm) j) = ∏ j, (z - b j) :=
    e.symm.prod_comp fun j ↦ z - b j
  have h := pow_mul_unitaryOrbitalIntegral_diagonal_single (e i) θ (hb.comp e.symm.injective)
    fun j ↦ hbR (e.symm j)
  simp only [hprod] at h
  rw [hI, hn, Nat.add_sub_cancel, h]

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
    have h := (Contour.analyticOnNhd_circleIntegral_prod_sub_inv_smul (ι := ι)
      (fun z ↦ exp (θ * z)) w R).continuousOn
    exact continuousOn_const.mul (continuousOn_const.mul (h.mono fun d hd j ↦
      sphere_abs_disjoint_ball.notMem_of_mem_right (hd j)))
  exact key hbR

/-- **Contour form of the Harish-Chandra–Itzykson–Zuber formula for a matrix with one distinguished
eigenvalue.** Let `A` and `B` be `n × n` complex matrices. Suppose that the eigenvalues of `A`,
listed with multiplicity, are `a` at one index and `c` at the other `n - 1` indices, where `a = c`
is allowed, and that the spectrum of `B` lies in a disc. Then
`(a - c)^(n-1) I(A, B) = (n-1)! exp(c tr B) (2πi)⁻¹ ∮ exp((a - c) z) / χ_B(z) dz` over the boundary
circle, where `χ_B` is the characteristic polynomial of `B`. The eigenvalues of `B` may be repeated.
For `n ≥ 2` the identity determines `I(A, B)` only if `a ≠ c`; see
`Matrix.integral_exp_mul_trace_eq_ite` for all cases. -/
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
  have hI : unitaryOrbitalIntegral A B = exp (c * B.trace) *
      unitaryOrbitalIntegral (diagonal (Pi.single i (a - c))) (diagonal b) := by
    rw [unitaryOrbitalIntegral_eq_diagonal_left hA B, hd, unitaryOrbitalIntegral_add_smul_one_left,
      unitaryOrbitalIntegral_eq_diagonal_right _ hb]
  have hχ (z : ℂ) : B.charpoly.eval z = ∏ j, (z - b j) := by
    simp [isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hb, Polynomial.eval_prod]
  simp only [hI, hχ, div_eq_inv_mul]
  linear_combination exp (c * B.trace) *
    pow_mul_unitaryOrbitalIntegral_diagonal_eq_circleIntegral (a - c) i hbR

/-- **Contour form of the rank-one Harish-Chandra–Itzykson–Zuber formula.** Let `A` and `B` be
`n × n` complex matrices. Suppose that the eigenvalues of `A`, listed with multiplicity, are `θ` at
one index and `0` at the other `n - 1` indices, as for a matrix of rank one and trace `θ`, where
`θ = 0` is allowed, and that the spectrum of `B` lies in a disc. Then
`θ^(n-1) I(A, B) = (n-1)! (2πi)⁻¹ ∮ exp(θ z) / χ_B(z) dz` over the boundary circle, where `χ_B` is
the characteristic polynomial of `B`. The eigenvalues of `B` may be repeated. For `n ≥ 2` the
identity determines `I(A, B)` only if `θ ≠ 0`. -/
theorem pow_mul_unitaryOrbitalIntegral_eq_circleIntegral {A B : Matrix ι ι ℂ} {i : ι} {θ w : ℂ}
    {R : ℝ} (hA : A.IsEigenvalueEnumeration (Pi.single i θ)) (hB : spectrum ℂ B ⊆ ball w R) :
    θ ^ (Fintype.card ι - 1) * unitaryOrbitalIntegral A B =
      (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp (θ * z) / B.charpoly.eval z) := by
  have hθ : (Pi.single i θ : ι → ℂ) = Function.update (fun _ ↦ 0) i θ := by
    ext j
    rw [Pi.single_apply, Function.update_apply]
  rw [hθ] at hA
  simpa using sub_pow_mul_unitaryOrbitalIntegral_eq_circleIntegral hA hB

private theorem isEigenvalueEnumeration_smul_update {A : Matrix ι ι ℂ} {i : ι} {a c : ℂ}
    (hA : A.IsEigenvalueEnumeration (Function.update (fun _ ↦ c) i a)) (t : ℂ) :
    (t • A).IsEigenvalueEnumeration (Function.update (fun _ ↦ t * c) i (t * a)) := by
  have h := hA.smul t
  rw [← Function.update_smul] at h
  simpa only [Pi.smul_def, smul_eq_mul] using h

/-- **The Harish-Chandra–Itzykson–Zuber integral as a contour integral.** Let `A` and `B` be `n × n`
complex matrices, where the eigenvalues of `A`, listed with multiplicity, are `a` at one index and
`c` at the other `n - 1` indices, and the spectrum of `B` lies in a disc. If `(t (a - c))^(n-1)` is
not zero, which for `n ≥ 2` means `t ≠ 0` and `a ≠ c`, then `∫ exp(t tr(A U B U⋆)) dU` is
`(n-1)! exp(t c tr B) / (t (a - c))^(n-1)` times `(2πi)⁻¹ ∮ exp(t (a - c) z) / χ_B(z) dz`. -/
theorem integral_exp_mul_trace_eq_circleIntegral {A B : Matrix ι ι ℂ} {i : ι} {a c w t : ℂ} {R : ℝ}
    (hA : A.IsEigenvalueEnumeration (Function.update (fun _ ↦ c) i a))
    (hB : spectrum ℂ B ⊆ ball w R) (hden : (t * (a - c)) ^ (Fintype.card ι - 1) ≠ 0) :
    ∫ U : unitaryGroup ι ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup ι ℂ) =
      (Fintype.card ι - 1)! * exp (t * c * B.trace) / (t * (a - c)) ^ (Fintype.card ι - 1) *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp (t * (a - c) * z) / B.charpoly.eval z) := by
  have h := sub_pow_mul_unitaryOrbitalIntegral_eq_circleIntegral
    (isEigenvalueEnumeration_smul_update hA t) hB
  rw [← mul_sub, unitaryOrbitalIntegral_smul_left_eq_integral] at h
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm, h]

/-- **The Harish-Chandra–Itzykson–Zuber integral for a matrix with one distinguished eigenvalue.**
Let `A` and `B` be `n × n` complex matrices, where the eigenvalues of `A`, listed with multiplicity,
are `a` at one index and `c` at the other `n - 1` indices, and the spectrum of `B` lies in a disc.
For every `t`, the integral `∫ exp(t tr(A U B U⋆)) dU` is the contour integral of
`Matrix.integral_exp_mul_trace_eq_circleIntegral` if `t (a - c) ≠ 0`, and `exp(t c tr B)` if
`t (a - c) = 0`. With `c = 0` the second value is `1`. In particular this evaluates the integral of
`exp(y ⬝ U B U⋆ x)`, which is the case `t = 1`, `A = x yᵀ`, `a = x ⬝ y`, also when `x ⬝ y = 0`. -/
theorem integral_exp_mul_trace_eq_ite {A B : Matrix ι ι ℂ} {i : ι} {a c w : ℂ} {R : ℝ}
    (hA : A.IsEigenvalueEnumeration (Function.update (fun _ ↦ c) i a))
    (hB : spectrum ℂ B ⊆ ball w R) (t : ℂ) :
    ∫ U : unitaryGroup ι ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup ι ℂ) =
      if t * (a - c) = 0 then exp (t * c * B.trace) else
        (Fintype.card ι - 1)! * exp (t * c * B.trace) / (t * (a - c)) ^ (Fintype.card ι - 1) *
          ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp (t * (a - c) * z) / B.charpoly.eval z) := by
  split_ifs with h
  · -- All the eigenvalues of `t • A` are `t * c`.
    have hta : t * a = t * c := by linear_combination h
    have hc : Function.update (fun _ : ι ↦ t * c) i (t * a) = fun _ ↦ t * c := by
      rw [hta, Function.update_eq_self_iff]
    rw [← unitaryOrbitalIntegral_smul_left_eq_integral, unitaryOrbitalIntegral_eq_diagonal_left
      (isEigenvalueEnumeration_smul_update hA t) B, hc, ← smul_one_eq_diagonal,
      unitaryOrbitalIntegral_smul_one_left]
  · exact integral_exp_mul_trace_eq_circleIntegral hA hB (pow_ne_zero _ h)

/-- **Scaled contour form of the integral of a bilinear form over the unitary group.** For vectors
`x`, `y` with `n ≥ 1` entries and an `n × n` complex matrix `B` with spectrum in a disc,
`(y ⬝ x)^(n-1) ∫ exp(y ⬝ U B U⋆ x) dU = (n-1)! (2πi)⁻¹ ∮ exp((y ⬝ x) z) / χ_B(z) dz`, with the
bilinear dot product. For `n ≥ 2` the identity determines the integral only if `y ⬝ x ≠ 0`. For
`y = conj x`, the exponent is the quadratic form of `B` at the vector `U⋆ x`, and for `x ≠ 0` the
identity gives its Laplace transform. -/
theorem dotProduct_pow_mul_integral_exp_dotProduct_mulVec_eq_circleIntegral [Nonempty ι]
    {B : Matrix ι ι ℂ} {w : ℂ} {R : ℝ} (hB : spectrum ℂ B ⊆ ball w R) (x y : ι → ℂ) :
    (y ⬝ᵥ x) ^ (Fintype.card ι - 1) *
        ∫ U : unitaryGroup ι ℂ, exp (y ⬝ᵥ (U.val * B * star U.val) *ᵥ x)
          ∂haarProb (unitaryGroup ι ℂ) =
      (Fintype.card ι - 1)! *
        ((2 * π * I)⁻¹ * ∮ z in C(w, R), exp ((y ⬝ᵥ x) * z) / B.charpoly.eval z) := by
  rw [dotProduct_comm y x, ← pow_mul_unitaryOrbitalIntegral_eq_circleIntegral
    (isEigenvalueEnumeration_vecMulVec x y (Classical.arbitrary ι)) hB,
    unitaryOrbitalIntegral_vecMulVec_eq_integral]

end Matrix
