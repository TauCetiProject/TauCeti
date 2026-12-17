/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.Incomplete
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification

/-!
# Removing bad Euler factors preserves analytic rank

For a newform of level `N` the primes dividing `gcd Q N` are the bad primes dividing `Q`.
At each such prime `p` the local denominator is `1 - aₚ p^(-s)`. If it vanishes, then
`aₚ = p^s`, and Li's classification gives `2 Re(s) = k - 2` or `2 Re(s) = k - 1`.
Neither line contains the central point `k / 2`.

## Main results

* `HeckeRing.GL2.Newform.incompleteL_gcd_eq` writes the incomplete L-function as the full
  L-function times the product of the linear denominators at the selected bad primes.
* `HeckeRing.GL2.Newform.two_mul_re_eq_of_one_sub_mul_cpow_neg_eq_zero` locates the zeros
  of each bad Euler denominator on the two lines above.
* `HeckeRing.GL2.Newform.analyticOrderAt_incompleteL_gcd_eq` gives equality of vanishing
  orders away from the two exceptional lines.
* `HeckeRing.GL2.Newform.analyticRank_eq_analyticOrderNatAt_incompleteL_gcd` computes analytic
  rank after removing any selection of bad Euler factors. Taking `Q = N` removes all of them.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.9.
* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.17.
-/

public section

open UpperHalfPlane

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Removing the bad Euler factors at primes dividing `Q` multiplies the entire L-function
by the product of the corresponding linear denominators. -/
theorem incompleteL_gcd_eq (f : Newform N k) (hk : 0 < k) (Q : ℕ) (s : ℂ) :
    f.toEigenform.incompleteL hk (Q.gcd N) s = ModularForm.L hk f.toCuspForm s *
      ∏ p ∈ (Q.gcd N).primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s)) := by
  rw [Eigenform.incompleteL_def, toEigenform_toCuspForm]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpN := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right Q N)
  have hcop := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.not.mpr (not_not.mpr hpN)
  rw [Eigenform.eulerFactorDenom_of_not_coprime _ hcop, toEigenform_toCuspForm]

/-- A zero of the linear Euler denominator at a prime dividing the level has real part
`(k - 2) / 2` or `(k - 1) / 2`. -/
theorem two_mul_re_eq_of_one_sub_mul_cpow_neg_eq_zero (f : Newform N k) {p : ℕ}
    (hp : p.Prime) (hpN : p ∣ N) {s : ℂ}
    (hz : 1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) = 0) :
    2 * s.re = (k : ℝ) - 2 ∨ 2 * s.re = (k : ℝ) - 1 := by
  have hpow : (p : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  rw [Complex.cpow_neg, sub_eq_zero, eq_comm, mul_inv_eq_one₀ hpow] at hz
  obtain ⟨e, he, ha⟩ := f.exists_sq_norm_qExpansion_coeff_prime_eq_zpow hp hpN
    (hz.symm ▸ hpow)
  rw [hz, Complex.norm_natCast_cpow_of_pos hp.pos, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_intCast] at ha
  have heq := (Real.rpow_right_inj (Nat.cast_pos.mpr hp.pos)
    (by exact_mod_cast hp.ne_one)).mp ha
  push_cast at heq
  rw [mul_comm, heq]
  exact_mod_cast he

/-- Away from the two possible lines of zeros of the local denominators, removing bad Euler
factors preserves the order of vanishing of the L-function. -/
theorem analyticOrderAt_incompleteL_gcd_eq (f : Newform N k) (hk : 0 < k) (Q : ℕ) {s : ℂ}
    (h₂ : 2 * s.re ≠ (k : ℝ) - 2) (h₁ : 2 * s.re ≠ (k : ℝ) - 1) :
    analyticOrderAt (f.toEigenform.incompleteL hk (Q.gcd N)) s =
      analyticOrderAt (ModularForm.L hk f.toCuspForm) s := by
  let P := fun z : ℂ ↦ ∏ p ∈ (Q.gcd N).primeFactors,
    (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-z))
  have hP : Differentiable ℂ P := fun z ↦
    DifferentiableAt.fun_finsetProd fun p hp ↦
      Complex.differentiable_one_sub_mul_cpow_neg
        (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero) _ z
  have hne : P s ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp hz ↦ ?_
    have hpN := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right Q N)
    exact (f.two_mul_re_eq_of_one_sub_mul_cpow_neg_eq_zero
      (Nat.prime_of_mem_primeFactors hp) hpN hz).elim h₂ h₁
  have h : f.toEigenform.incompleteL hk (Q.gcd N) = ModularForm.L hk f.toCuspForm * P :=
    funext (f.incompleteL_gcd_eq hk Q)
  rw [h, analyticOrderAt_mul ((CuspForm.differentiable_L hk f.toCuspForm).analyticAt s)
    (hP.analyticAt s), (hP.analyticAt s).analyticOrderAt_eq_zero.mpr hne, add_zero]

/-- The central order of vanishing after removing the bad Euler factors at the primes
dividing `Q` equals the analytic rank of the newform. -/
theorem analyticRank_eq_analyticOrderNatAt_incompleteL_gcd (f : Newform N k) (hk : 0 < k)
    (Q : ℕ) :
    f.analyticRank hk =
      analyticOrderNatAt (f.toEigenform.incompleteL hk (Q.gcd N)) ((k : ℂ) / 2) := by
  rw [analyticRank_def, analyticOrderNatAt, analyticOrderNatAt,
    f.analyticOrderAt_incompleteL_gcd_eq hk]
  all_goals
    simp
    linarith

/-! ### Checks at levels 11 and 27 -/

/-- At level 11 and weight two the factor at the center is `(11 - a₁₁) / 11`, giving
`10 / 11` for `a₁₁ = 1`. -/
example (f : Newform 11 2) :
    f.toEigenform.incompleteL (by decide) 11 1 =
      ((11 - (qExpansion 1 f.toCuspForm).coeff 11) / 11) *
        ModularForm.L (by decide) f.toCuspForm 1 := by
  have h := f.incompleteL_gcd_eq (by decide) 11 1
  rw [Nat.gcd_self, (show Nat.Prime 11 by decide).primeFactors, Finset.prod_singleton,
    Complex.cpow_neg_one] at h
  rw [h]
  push_cast
  ring

/-- At level 27 with trivial character, the coefficient at 3 vanishes and removing the
Euler factor at 3 leaves the entire L-function unchanged. -/
example (f : Newform 27 2) (hχ : f.χ = 1) :
    (qExpansion 1 f.toCuspForm).coeff 3 = 0 ∧
      f.toEigenform.incompleteL (by decide) 3 = ModularForm.L (by decide) f.toCuspForm := by
  have h₃ := f.qExpansion_coeff_prime_eq_zero_of_sq_dvd Nat.prime_three (by decide) (by
    refine ⟨by decide, 1, ?_⟩
    rw [map_one]
    apply MulChar.mulEquivToUnitHom.injective
    rw [map_one, MulChar.mulEquivToUnitHom_apply, ← MulChar.toUnitHom_eq,
      dirichletLift_toUnitHom, hχ])
  refine ⟨h₃, funext fun s ↦ ?_⟩
  have h := f.incompleteL_gcd_eq (by decide) 3 s
  simpa only [show Nat.gcd 3 27 = 3 by decide, Nat.prime_three.primeFactors,
    Finset.prod_singleton, h₃, zero_mul, sub_zero, mul_one] using h

end HeckeRing.GL2.Newform
