/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Root averaging of integral polynomials

For an integral polynomial `P` and a primitive `p`-th root of unity `ζ`, the sum of the
translated polynomials `P(ζⁱ(1 + X) - 1)` is `p` times Frobenius after the bounded psi
operator applied to `P`. The identity holds after any coefficient homomorphism from `ℤ_p`
to a domain containing `ζ`; no topology on the receiving ring is required.

This is the polynomial form of root averaging for bounded measures. The factor `p` is kept
on the integral side, so the identity does not require division by `p`. Translation is
polynomial evaluation, including the constant term `ζⁱ - 1`, rather than formal substitution
of an infinite series at a series with nonzero constant coefficient.

## Main results

* `IsPrimitiveRoot.sum_eval₂_mul_one_add_X_sub_one`: the polynomial root-average identity.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Sections 3.5.3–3.5.5, equations (3-5), (3-6), and (3-9).
-/

public noncomputable section

open PowerSeries TauCeti

namespace IsPrimitiveRoot

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]

/-- Summing the root translates of an integral polynomial gives `p` times its
Frobenius-after-psi projection, after extending coefficients to any domain containing a
primitive `p`-th root of unity. -/
theorem sum_eval₂_mul_one_add_X_sub_one {ζ : R} (hζ : IsPrimitiveRoot ζ p)
    (j : ℤ_[p] →+* R) (P : Polynomial ℤ_[p]) :
    ∑ i : Fin p, P.eval₂ (C.comp j) (C (ζ ^ (i : ℕ)) * (1 + X) - 1) =
      (p : R⟦X⟧) * map j (frobeniusSubst ℤ_[p] p (psiSeries p (P : ℤ_[p]⟦X⟧))) := by
  set Q : Polynomial ℤ_[p] := P.comp (Polynomial.X - 1)
  have hL (i : Fin p) : P.eval₂ (C.comp j) (C (ζ ^ (i : ℕ)) * (1 + X) - 1) =
      ∑ n ∈ Q.support, C (j (Q.coeff n)) * (C (ζ ^ (i : ℕ)) * (1 + X)) ^ n := by
    have hcomp : Q.eval₂ (C.comp j) (C (ζ ^ (i : ℕ)) * (1 + X)) =
        P.eval₂ (C.comp j) (C (ζ ^ (i : ℕ)) * (1 + X) - 1) := by
      simp [Q, Polynomial.eval₂_comp]
    rw [← hcomp]
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_eval₂RingHom, map_sum]
    simp
  simp_rw [hL]
  rw [Finset.sum_comm, Polynomial.coe_eq_sum_one_add_X_pow P, map_sum, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, psiSeries_one_add_X_pow]
  have hsum : ∑ i : Fin p, (ζ ^ (i : ℕ)) ^ n = if p ∣ n then (p : R) else 0 := by
    simpa only [← pow_mul, Nat.mul_comm] using hζ.sum_pow_pow_eq n
  simp_rw [mul_pow, ← map_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, hsum]
  split_ifs with hn
  · rw [map_smul, frobeniusSubst_one_add_X_pow, Nat.mul_div_cancel' hn]
    simp [Q, Algebra.smul_def, mul_comm, mul_assoc]
  · simp

end IsPrimitiveRoot

namespace TauCeti

-- The dyadic formula keeps both the translated constant term and the factor two.
example (P : Polynomial ℤ_[2]) :
    P.eval₂ C (X : ℤ_[2]⟦X⟧) + P.eval₂ C (-2 - X) =
      2 * frobeniusSubst ℤ_[2] 2 (psiSeries 2 (P : ℤ_[2]⟦X⟧)) := by
  have hζ : IsPrimitiveRoot (-1 : ℤ_[2]) 2 :=
    IsPrimitiveRoot.neg_one_of_two_ne_zero (by norm_num)
  have h := hζ.sum_eval₂_mul_one_add_X_sub_one (RingHom.id ℤ_[2]) P
  have ht : C (-1 : ℤ_[2]) * (1 + X) - 1 = (-2 - X : ℤ_[2]⟦X⟧) := by
    simp only [map_neg, map_one]
    ring
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  rw [ht] at h
  simpa using h

example :
    (Polynomial.X : Polynomial ℤ_[2]).eval₂ C (X : ℤ_[2]⟦X⟧) +
      (Polynomial.X : Polynomial ℤ_[2]).eval₂ C (-2 - X) = -2 := by
  simp

end TauCeti
