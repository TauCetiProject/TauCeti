/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Rescaling roots and coefficient norm bounds

Over a normed algebra `R` over a nontrivially normed field `K`, rescaling the roots of a
polynomial by a small nonzero scalar makes every coefficient below the degree have norm at most
one. For a monic polynomial over a ring with a Gauss norm, this makes the rescaled polynomial
distinguished at the unit radius, which is how a root of a monic polynomial is presented by
Weierstrass division in Tate and Monsky–Washnitzer algebras.

Over any seminormed ring `R`, rescaling the roots of two same-degree polynomials by `s` with
`‖s‖ ≤ 1` does not increase the norm of any difference coefficient, and when the norm is
multiplicative and `‖s‖ = 1` it preserves every difference coefficient norm exactly.

## Main results

* `Polynomial.exists_norm_coeff_scaleRoots_le_one`: there is a nonzero `c : K` such that all
  coefficients of `P.scaleRoots (algebraMap K R c)` below the degree have norm at most one.
* `Polynomial.norm_coeff_scaleRoots_sub_scaleRoots_le`: for same-degree polynomials `p, q` and
  `‖s‖ ≤ 1`, `‖(p.scaleRoots s - q.scaleRoots s).coeff i‖ ≤ ‖(p - q).coeff i‖`.
* `Polynomial.norm_coeff_scaleRoots_sub_scaleRoots_eq`: for same-degree polynomials `p, q` over a
  seminormed ring with multiplicative norm and `‖s‖ = 1`,
  `‖(p.scaleRoots s - q.scaleRoots s).coeff i‖ = ‖(p - q).coeff i‖`.
-/

public section

namespace Polynomial

section NormedAlgebra

variable {K R : Type*} [NontriviallyNormedField K] [SeminormedRing R] [NormedAlgebra K R]

/-- Rescaling the roots of a polynomial by a small nonzero scalar makes all of its coefficients
below the degree have norm at most one. -/
theorem exists_norm_coeff_scaleRoots_le_one (P : R[X]) :
    ∃ c : K, c ≠ 0 ∧ ∀ k < P.natDegree,
      ‖(P.scaleRoots (algebraMap K R c)).coeff k‖ ≤ 1 := by
  set M := 1 + ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖
  have hM : 0 < M := by positivity
  obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt K (inv_pos.mpr hM)
  refine ⟨c, norm_pos_iff.mp hc0, fun k hk ↦ ?_⟩
  have hk' : ‖P.coeff k‖ ≤ M := by
    have := Finset.single_le_sum (f := fun k ↦ ‖P.coeff k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hk)
    linarith
  have hc1 : ‖c‖ ≤ 1 := hc.le.trans (inv_le_one_of_one_le₀ (by
    simp only [M, le_add_iff_nonneg_right]; positivity))
  rw [coeff_scaleRoots, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, norm_smul, norm_pow]
  calc ‖c‖ ^ (P.natDegree - k) * ‖P.coeff k‖
      ≤ ‖c‖ * M :=
        mul_le_mul (pow_le_of_le_one (norm_nonneg c) hc1 (by omega)) hk' (norm_nonneg _)
          (norm_nonneg c)
    _ ≤ M⁻¹ * M := by gcongr
    _ = 1 := inv_mul_cancel₀ hM.ne'

end NormedAlgebra

section SeminormedRing

variable {R : Type*} [SeminormedRing R]

/-- For polynomials of the same degree `n` over a seminormed ring, scaling roots by `s` with
`‖s‖ ≤ 1` does not increase the norm of any difference coefficient. -/
theorem norm_coeff_scaleRoots_sub_scaleRoots_le {p q : R[X]} {n : ℕ}
    (hp : p.natDegree = n) (hq : q.natDegree = n) {s : R} (hs : ‖s‖ ≤ 1) (i : ℕ) :
    ‖(p.scaleRoots s - q.scaleRoots s).coeff i‖ ≤ ‖(p - q).coeff i‖ := by
  rw [coeff_scaleRoots_sub_scaleRoots hp hq s i]
  exact TauCeti.norm_mul_pow_le_of_norm_le_one _ hs _

/-- For polynomials of the same degree `n` over a seminormed ring with multiplicative norm, scaling
roots by `s` with `‖s‖ = 1` preserves the norm of every difference coefficient. -/
theorem norm_coeff_scaleRoots_sub_scaleRoots_eq [NormMulClass R] {p q : R[X]} {n : ℕ}
    (hp : p.natDegree = n) (hq : q.natDegree = n) {s : R} (hs : ‖s‖ = 1) (i : ℕ) :
    ‖(p.scaleRoots s - q.scaleRoots s).coeff i‖ = ‖(p - q).coeff i‖ := by
  rw [coeff_scaleRoots_sub_scaleRoots hp hq s i]
  rcases n - i with _ | m
  · simp
  · rw [norm_mul, TauCeti.norm_pow_succ, hs, one_pow, mul_one]

end SeminormedRing

end Polynomial
