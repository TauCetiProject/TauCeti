/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Plancherel
import TauCeti.Analysis.Fourier.BooleanCube.Convolution
public import TauCeti.Algebra.BigOperators.Expect

/-!
# The Blum–Luby–Rubinfeld linearity test on the Boolean cube

The test samples a uniform pair of inputs and checks whether their sum is sent to the
product of their images. Its acceptance probability is determined by the sum of the cubes
of the Walsh coefficients. A character at a largest coefficient disagrees with the
tested function at most as often as the test rejects.

## References

* M. Blum, M. Luby and R. Rubinfeld, *Self-testing/correcting with applications to
  numerical problems*, Journal of Computer and System Sciences 47 (1993), 549–595.
* R. O'Donnell, *Analysis of Boolean Functions*, Theorem 1.30 and equation (1.10).
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The correlation of three functions at two independent arguments and their sum
is the sum of the products of their Walsh coefficients. -/
theorem expect_mul_mul_add_eq_sum (f g h : (ι → ZMod 2) → ℝ) :
    𝔼 x, 𝔼 y, f x * g y * h (x + y) =
      ∑ S, walshCoeff f S * walshCoeff g S * walshCoeff h S := by
  have hen := expect_mul_eq_sum_walshCoeff (cubeConvolution f g) h
  simp_rw [walshCoeff_cubeConvolution, cubeConvolution_apply, expect_mul] at hen
  rw [expect_comm] at hen
  rw [← hen]
  refine expect_congr rfl fun x _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
  simp

open scoped Classical in
/-- The linearity test rejection probability is half the deficit of the sum of cubes
of the Walsh coefficients from one. -/
theorem dens_linearityTest_reject {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (({p | f p.1 * f p.2 ≠ f (p.1 + p.2)} :
        Finset ((ι → ZMod 2) × (ι → ZMod 2))).dens : ℝ) =
      (1 - ∑ S, walshCoeff f S ^ 3) / 2 := by
  have h := expect_mul_eq_one_sub_two_mul_dens_ne
    (f := fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ f p.1 * f p.2)
    (g := fun p ↦ f (p.1 + p.2)) (fun p ↦ by
      rcases hf p.1 with a | a <;> rcases hf p.2 with b | b <;> simp [a, b])
    (fun p ↦ hf _)
  rw [expect_prod_type, expect_mul_mul_add_eq_sum] at h
  simp only [← sq, ← pow_succ, Nat.reduceAdd] at h
  linarith

open scoped Classical in
/-- Acceptance probability of the Blum–Luby–Rubinfeld linearity test. -/
theorem dens_linearityTest_accept {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (({p | f p.1 * f p.2 = f (p.1 + p.2)} :
        Finset ((ι → ZMod 2) × (ι → ZMod 2))).dens : ℝ) =
      (1 + ∑ S, walshCoeff f S ^ 3) / 2 := by
  have h := dens_filter_add_dens_filter_not_eq_dens (s := univ)
    (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ f p.1 * f p.2 = f (p.1 + p.2))
  rw [dens_univ] at h
  have he := congrArg (fun d : ℚ≥0 ↦ (d : ℝ)) h
  simp only [NNRat.cast_add, NNRat.cast_one] at he
  linarith [dens_linearityTest_reject hf]

open scoped Classical in
/-- **BLR soundness**. Some Walsh character disagrees with a sign-valued function on
at most the fraction of pairs rejected by the linearity test. -/
theorem exists_walsh_dens_ne_le {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ S : Finset ι, ({x | f x ≠ walsh S x} : Finset (ι → ZMod 2)).dens ≤
      ({p | f p.1 * f p.2 ≠ f (p.1 + p.2)} :
        Finset ((ι → ZMod 2) × (ι → ZMod 2))).dens := by
  obtain ⟨S, _, hS⟩ := exists_max_image univ (walshCoeff f) univ_nonempty
  have bound : ∑ T, walshCoeff f T ^ 3 ≤ walshCoeff f S := calc
    _ ≤ ∑ T, walshCoeff f T ^ 2 * walshCoeff f S := by
      refine sum_le_sum fun T hT ↦ ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (hS T hT) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, sum_sq_walshCoeff_eq_one hf, one_mul]
  have h := expect_mul_eq_one_sub_two_mul_dens_ne hf (walsh_eq_one_or_eq_neg_one S)
  rw [← walshCoeff_def] at h
  refine ⟨S, ?_⟩
  rw [← NNRat.cast_le (K := ℝ), dens_linearityTest_reject hf]
  linarith

end TauCeti
