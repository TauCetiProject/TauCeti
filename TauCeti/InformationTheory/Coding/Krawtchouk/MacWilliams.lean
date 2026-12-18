/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic
public import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# The Krawtchouk form of the MacWilliams identity

Taking coefficients in the MacWilliams identity for a linear code over a finite field gives

`#C * A_w(C⊥) = ∑ j, A_j(C) * krawtchouk q n w j`.

Thus the weight distribution of the dual can be computed directly from that of the code,
using an explicit finite sum of binomial coefficients. The coefficient identity is integral;
the normalized version has rational coefficients.

## References

F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
North-Holland (1977), Chapter 5, §2; W. C. Huffman and V. Pless,
*Fundamentals of Error-Correcting Codes*, Cambridge University Press (2003), §7.2.
-/

public section

namespace TauCeti

open Finset Polynomial

variable {ι F : Type*} [Fintype ι] [Field F] [Finite F] [DecidableEq F]

/-- The coefficient form of the MacWilliams identity, without division. -/
theorem natCard_mul_weightDistribution_euclideanDual (w : ℕ) (C : Submodule F (ι → F)) :
    (Nat.card C : ℤ) * (Submodule.euclideanDual C : Set (ι → F)).weightDistribution w =
      ∑ j ∈ range (Fintype.card ι + 1), (C : Set (ι → F)).weightDistribution j *
        krawtchouk (Nat.card F) (Fintype.card ι) w j := by
  have h := congrArg (MvPolynomial.aeval ![1, (X : Polynomial ℤ)])
    (Submodule.natCard_mul_weightEnumerator_euclideanDual C)
  rw [map_mul, map_natCast, Set.aeval_weightEnumerator] at h
  have hvars : (fun i ↦ MvPolynomial.aeval ![1, (X : Polynomial ℤ)]
      (![MvPolynomial.X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] i)) =
      ![1 + (Nat.card F - 1 : Polynomial ℤ) * X, 1 - X] := by
    funext i
    fin_cases i <;> simp
  rw [MvPolynomial.comp_aeval_apply, hvars, Set.weightEnumerator_def] at h
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff w) h
  simpa only [coeff_natCast_mul, Set.coeff_weightPolynomial, finsetSum_coeff,
    Polynomial.algebraMap_eq, mul_assoc, coeff_C_mul, coeff_krawtchouk_generating] using hc

/-- The dual weight distribution is the normalized Krawtchouk transform of the original
weight distribution. The denominator is nonzero since every linear code contains zero. -/
theorem weightDistribution_euclideanDual_eq_sum_div (w : ℕ) (C : Submodule F (ι → F)) :
    ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution w : ℚ) =
      (∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : ℚ) *
          (krawtchouk (Nat.card F) (Fintype.card ι) w j : ℚ)) / Nat.card C := by
  have hcard : (Nat.card C : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C)).ne'
  apply (eq_div_iff hcard).mpr
  rw [mul_comm]
  exact_mod_cast natCard_mul_weightDistribution_euclideanDual w C

end TauCeti
