/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Convergence of the normalized powers of a primitive matrix

Let `A` be a primitive real matrix with Perron root `r`, right Perron vector `v` and left Perron
vector `u`, both strictly positive. Then `A ^ k / r ^ k` converges to the rank-one projection
`v uᵀ / (u ⬝ᵥ v)` (`Matrix.IsPrimitive.tendsto_inv_pow_smul_pow`).

Write `P = v uᵀ / (u ⬝ᵥ v)` and `R = A - r P`. Then `P` is idempotent, commutes with `A`, and
`P R = R P = 0`, so `A ^ (k + 1) = r ^ (k + 1) P + R ^ (k + 1)`. A nonzero complex eigenvalue of
`R` is an eigenvalue of `A` with an eigenvector killed by `P`. It is not `r`, since every complex
eigenvector of `A` at `r` is a multiple of `v`; so it has modulus less than `r` by strict
dominance (`Matrix.IsPrimitive.norm_lt_of_mulVec_eq_smul`). The spectral radius of `R / r` is
therefore less than one, and its powers tend to zero
(`Matrix.isTopologicallyNilpotent_iff_spectralRadius_map_lt_one`).

## Main results

* `Matrix.IsPrimitive.tendsto_inv_pow_smul_pow`: `A ^ k / r ^ k → v uᵀ / (u ⬝ᵥ v)`.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer (2006), Chapter 1, Theorem 1.2.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Lemma 8.2.7 and Theorem 8.5.1.
-/

public section

open Filter Topology
open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ} {u v : n → ℝ} {r : ℝ}

/-- If `P` is idempotent and `P R = R P = 0`, then
`(c P + R) ^ (k + 1) = c ^ (k + 1) P + R ^ (k + 1)`. -/
private theorem smul_add_pow_succ {P R : Matrix n n ℝ} (c : ℝ) (hPP : P * P = P)
    (hPR : P * R = 0) (hRP : R * P = 0) (k : ℕ) :
    (c • P + R) ^ (k + 1) = c ^ (k + 1) • P + R ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hRkP : R ^ (k + 1) * P = 0 := by rw [pow_succ, mul_assoc, hRP, mul_zero]
    rw [pow_succ _ (k + 1), ih]
    simp only [add_mul, mul_add, hPP, smul_mul_assoc, mul_smul_comm, hPR, hRkP, smul_zero,
      add_zero, zero_add, smul_smul, ← pow_succ, ← pow_succ']

/-- If `A = r P + R` with `P = v uᵀ / (u ⬝ᵥ v)` the Perron projection of a primitive matrix and
`P R = 0`, then every complex eigenvalue of `R` has modulus less than `r`. -/
private theorem IsPrimitive.norm_lt_of_mulVec_eq_smul_of_perron_mul_eq_zero
    (hA : A.IsPrimitive) (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (huv : 0 < u ⬝ᵥ v)
    (hr : 0 < r) {R : Matrix n n ℝ} (hA1 : A = r • ((u ⬝ᵥ v)⁻¹ • vecMulVec v u) + R)
    (hPR : ((u ⬝ᵥ v)⁻¹ • vecMulVec v u) * R = 0) {z : n → ℂ} (hz : z ≠ 0) {ev : ℂ}
    (hRz : R.map ((↑) : ℝ → ℂ) *ᵥ z = ev • z) : ‖ev‖ < r := by
  obtain ⟨i₀⟩ : Nonempty n := by
    by_contra h
    exact hz (funext fun i ↦ (h ⟨i⟩).elim)
  set P : Matrix n n ℝ := (u ⬝ᵥ v)⁻¹ • vecMulVec v u with hP
  by_cases hev0 : ev = 0
  · simpa [hev0] using hr
  -- The eigenvector is killed by `P`.
  have hPz : P.map ((↑) : ℝ → ℂ) *ᵥ z = 0 := by
    have h0 : P.map ((↑) : ℝ → ℂ) *ᵥ (R.map (↑) *ᵥ z) = 0 := by
      rw [mulVec_mulVec, ← map_ofReal_mul, hPR]
      simp
    rw [hRz, mulVec_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left hev0
  have hAz : A.map ((↑) : ℝ → ℂ) *ᵥ z = ev • z := by
    have hAc : A.map ((↑) : ℝ → ℂ) = (r : ℂ) • P.map (↑) + R.map (↑) := by
      conv_lhs => rw [hA1]
      ext i j
      simp
    rw [hAc, add_mulVec, smul_mulVec, hPz, smul_zero, zero_add, hRz]
  by_cases hevr : ev = r
  · -- At the Perron root the eigenvector would be orthogonal to `u`, hence zero.
    refine absurd (IsIrreducible.eq_zero_of_mulVec_eq_smul_of_dotProduct_eq_zero
      hA.isIrreducible hv hAv huv.ne' (hevr ▸ hAz) ?_) hz
    have hi := congrFun hPz i₀
    have hPi : (P.map ((↑) : ℝ → ℂ) *ᵥ z) i₀ =
        (((u ⬝ᵥ v)⁻¹ * v i₀ : ℝ) : ℂ) * ((fun i ↦ (u i : ℂ)) ⬝ᵥ z) := by
      simp only [hP, mulVec, dotProduct, map_apply, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hPi, Pi.zero_apply, mul_eq_zero] at hi
    refine hi.resolve_left ?_
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero (inv_ne_zero huv.ne') (hv i₀).ne')
  · exact hA.norm_lt_of_mulVec_eq_smul hv hAv hz hAz hevr

/-- With `A = r P + R` as in `norm_lt_of_mulVec_eq_smul_of_perron_mul_eq_zero`, the powers of
`R / r` tend to zero: the complex eigenvalues of `R / r` have modulus less than one. -/
private theorem IsPrimitive.isTopologicallyNilpotent_of_perron_mul_eq_zero [Nonempty n]
    (hA : A.IsPrimitive) (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (huv : 0 < u ⬝ᵥ v)
    (hr : 0 < r) {R : Matrix n n ℝ} (hA1 : A = r • ((u ⬝ᵥ v)⁻¹ • vecMulVec v u) + R)
    (hPR : ((u ⬝ᵥ v)⁻¹ • vecMulVec v u) * R = 0) : IsTopologicallyNilpotent (r⁻¹ • R) := by
  refine (isTopologicallyNilpotent_iff_spectralRadius_map_lt_one _).2 ?_
  open scoped Matrix.Norms.Operator in
  refine spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ ?_
  obtain ⟨z, hz, hGz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hRz : R.map ((↑) : ℝ → ℂ) *ᵥ z = ((r : ℂ) * μ) • z := by
    have hGc : (r⁻¹ • R).map ((↑) : ℝ → ℂ) = (r⁻¹ : ℂ) • R.map (↑) := by
      ext i j
      simp
    rw [hGc, smul_mulVec] at hGz
    rw [mul_smul, ← hGz, smul_smul, mul_inv_cancel₀ hr', one_smul]
  have hnorm := hA.norm_lt_of_mulVec_eq_smul_of_perron_mul_eq_zero hv hAv huv hr hA1 hPR hz hRz
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hnorm
  rw [ENNReal.coe_one, ← ofReal_norm]
  exact ENNReal.ofReal_lt_one.2 (by nlinarith [norm_nonneg μ])

/-- **Perron–Frobenius convergence.** Let `A` be a primitive real matrix with `A v = r v` and
`u A = r u` for strictly positive vectors `u` and `v`. Then `A ^ k / r ^ k` converges to the
rank-one projection `v uᵀ / (u ⬝ᵥ v)`. -/
theorem IsPrimitive.tendsto_inv_pow_smul_pow (hA : A.IsPrimitive) (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (hu : ∀ i, 0 < u i) (huA : u ᵥ* A = r • u) :
    Tendsto (fun k : ℕ ↦ (r ^ k)⁻¹ • A ^ k) atTop (𝓝 ((u ⬝ᵥ v)⁻¹ • vecMulVec v u)) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  have hr := hA.isIrreducible.eigenvalue_pos_of_mulVec_eq_smul hv hAv
  have huv : 0 < u ⬝ᵥ v := Finset.sum_pos (fun j _ ↦ mul_pos (hu j) (hv j)) Finset.univ_nonempty
  set P : Matrix n n ℝ := (u ⬝ᵥ v)⁻¹ • vecMulVec v u with hP
  have hAP : A * P = r • P := by
    ext i j
    simp only [hP, mul_smul_comm, mul_vecMulVec, hAv, Matrix.smul_apply, vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hPA : P * A = r • P := by
    ext i j
    simp only [hP, smul_mul_assoc, vecMulVec_mul, huA, Matrix.smul_apply, vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hPP : P * P = P := by
    rw [hP, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
    congr 1
    field_simp
  -- Split `A = r P + R` with `P R = R P = 0`.
  set R : Matrix n n ℝ := A - r • P with hR
  have hA1 : A = r • P + R := by rw [hR]; abel
  have hPR : P * R = 0 := by rw [hR, mul_sub, hPA, mul_smul_comm, hPP, sub_self]
  have hRP : R * P = 0 := by rw [hR, sub_mul, hAP, smul_mul_assoc, hPP, sub_self]
  have hnil := hA.isTopologicallyNilpotent_of_perron_mul_eq_zero hv hAv huv hr hA1 hPR
  have hlim : Tendsto (fun k : ℕ ↦ P + (r⁻¹ • R) ^ (k + 1)) atTop (𝓝 P) := by
    simpa using tendsto_const_nhds.add ((tendsto_add_atTop_iff_nat 1).2 hnil)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hlim.congr fun k ↦ ?_
  rw [hA1, smul_add_pow_succ r hPP hPR hRP, smul_add, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul, smul_pow, inv_pow]

end Matrix
