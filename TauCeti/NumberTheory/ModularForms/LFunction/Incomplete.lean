/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor

/-!
# Removing Euler factors from a modular L-function

For a normalized full Hecke eigenform, retaining only the Fourier coefficients at indices
coprime to a nonzero modulus `Q` removes the Euler factors at its prime divisors. The product of
`ModularForm.L` with the corresponding local denominators gives the unique entire continuation
of the restricted Dirichlet series. For a prime modulus there is a single denominator, which
is linear if the prime divides the level.

The Euler product and the finite correction use the multiplicativity and prime-power recurrence
of the Fourier coefficients, through the general theorems in
`TauCeti.NumberTheory.LSeries.EulerProduct`.
A newform satisfies the normalization by `HeckeRing.GL2.Newform.toEigenform_qExpansion_coeff_one`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.9.
-/

public section

noncomputable section

open UpperHalfPlane CongruenceSubgroup Filter Topology

namespace HeckeRing.GL2.Eigenform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- The denominator of the Euler factor of a normalized eigenform at `p`, at the argument
`p^(-s)`. The nebentypus is extended by zero at the nonunits modulo the level. -/
@[expose] def eulerFactorDenom (f : Eigenform N k) (p : ℕ) (s : ℂ) : ℂ :=
  1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
    (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
      (p : ℂ) ^ (-2 * s)

/-- At a bad prime the Euler denominator has no quadratic term. -/
theorem eulerFactorDenom_of_not_coprime (f : Eigenform N k) {p : ℕ} (hp : ¬p.Coprime N)
    (s : ℂ) :
    f.eulerFactorDenom p s = 1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) := by
  simp [eulerFactorDenom, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hp)]

/-- The continued L-function with the Euler factors at the prime divisors of `Q` removed. -/
@[expose] def incompleteL (f : Eigenform N k) (hk : 0 < k) (Q : ℕ) (s : ℂ) : ℂ :=
  ModularForm.L hk f.toCuspForm s * ∏ p ∈ Q.primeFactors, f.eulerFactorDenom p s

/-- Removing the Euler factor at one prime multiplies the entire L-function by its denominator. -/
theorem incompleteL_prime (f : Eigenform N k) (hk : 0 < k) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    f.incompleteL hk p s = ModularForm.L hk f.toCuspForm s * f.eulerFactorDenom p s := by
  simp [incompleteL, hp.primeFactors]

/-- Removing finitely many Euler factors preserves holomorphy on the entire complex plane. -/
theorem differentiable_incompleteL (f : Eigenform N k) (hk : 0 < k) (Q : ℕ) :
    Differentiable ℂ (f.incompleteL hk Q) := fun s ↦
  ((CuspForm.differentiable_L hk f.toCuspForm) s).mul
    (Complex.differentiableAt_prod_one_sub_mul_cpow_add_mul_cpow Q.primeFactors
      (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ _ (by fun_prop) (by fun_prop))

/-- A nonzero value of the incomplete continuation gives a nonzero value of the full L-function. -/
theorem L_ne_zero_of_incompleteL_ne_zero (f : Eigenform N k) (hk : 0 < k) {Q : ℕ} {s : ℂ}
    (hs : f.incompleteL hk Q s ≠ 0) : ModularForm.L hk f.toCuspForm s ≠ 0 :=
  left_ne_zero_of_mul hs

/-- The Euler product over the primes away from `Q` converges to the restricted coefficient
series wherever it converges absolutely. The factors at the omitted primes are one. -/
theorem LSeries_coprime_eulerProduct_hasProd (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) {Q : ℕ} {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ if n.Coprime Q then (qExpansion 1 f.toCuspForm).coeff n
      else 0) s) :
    HasProd (fun p : Nat.Primes ↦ if (p : ℕ).Coprime Q then (f.eulerFactorDenom p s)⁻¹ else 1)
      (LSeries (fun n ↦ if n.Coprime Q then (qExpansion 1 f.toCuspForm).coeff n else 0) s) := by
  exact TauCeti.LSeries.LSeries_coprime_eulerProduct_hasProd_of_recurrence
    (a := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (Q := Q) (s := s)
    (c := fun p ↦ (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1))
    h₁ (fun _ _ _ _ hmn ↦ f.qExpansion_coeff_mul h₁ hmn)
    (fun p hp _ r ↦ by simpa only [← mul_assoc] using f.qExpansion_coeff_prime_pow_add_two h₁ hp r)
    hs

/-- Multiplication by the Euler denominators at `p ∣ Q` removes those Euler factors from the
coefficient Dirichlet series throughout its known half-plane of absolute convergence. -/
theorem LSeries_coprime_eq_mul_prod (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) {Q : ℕ} (hQ : Q ≠ 0) {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s) :
    LSeries (fun n ↦ if n.Coprime Q then (qExpansion 1 f.toCuspForm).coeff n else 0) s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s *
        ∏ p ∈ Q.primeFactors, f.eulerFactorDenom p s := by
  exact TauCeti.LSeries.LSeries_coprime_eq_mul_prod_of_recurrence
    (c := fun p ↦ (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1))
    (fun _ _ hmn ↦ f.qExpansion_coeff_mul h₁ hmn)
    (fun p hp r ↦ by simpa only [← mul_assoc] using f.qExpansion_coeff_prime_pow_add_two h₁ hp r)
    hs hQ

/-- The Dirichlet series restricted to indices coprime to `Q` converges absolutely to the
incomplete L-function on the half-plane where the full series represents `ModularForm.L`. -/
theorem hasSum_incompleteL (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (hk : 0 < k) {Q : ℕ} (hQ : Q ≠ 0)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ if n.Coprime Q then (qExpansion 1 f.toCuspForm).coeff n else 0) s)
      (f.incompleteL hk Q s) := by
  have hsum := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm (by linarith : _ < s.re)
  rw [strictWidthInfty_Gamma1] at hsum
  have hL : LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s =
      ModularForm.L hk f.toCuspForm s := by
    simpa using CuspForm.LSeries_qExpansion_coeff_eq hk f.toCuspForm hs
  rw [incompleteL, ← hL, ← f.LSeries_coprime_eq_mul_prod h₁ hQ hsum]
  exact (hsum.ite_zero (fun n ↦ n.Coprime Q)).hasSum

/-- An entire function agreeing with the restricted coefficient series on any right half-plane
is the incomplete L-function everywhere. -/
theorem eq_incompleteL (f : Eigenform N k) (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (hk : 0 < k) {Q : ℕ} (hQ : Q ≠ 0) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℝ} (h : ∀ {s : ℂ}, c < s.re → F s =
      LSeries (fun n ↦ if n.Coprime Q then (qExpansion 1 f.toCuspForm).coeff n else 0) s) :
    F = f.incompleteL hk Q := by
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (f.differentiable_incompleteL hk Q))
    (z₀ := ((max c ((k : ℝ) / 2 + 1) + 1 : ℝ) : ℂ))
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show max c ((k : ℝ) / 2 + 1) < ((max c ((k : ℝ) / 2 + 1) + 1 : ℝ) : ℂ).re by
      simp)] with s hs
  exact (h ((le_max_left ..).trans_lt hs)).trans
    (f.hasSum_incompleteL h₁ hk hQ ((le_max_right ..).trans_lt hs)).tsum_eq

end HeckeRing.GL2.Eigenform
