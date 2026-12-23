/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# The duality of the Lamé polynomials of complementary moduli

Let `k` and `k'` be nonzero real numbers with `k² + k'² = 1`. If
`sn^s cn^c dn^d P(sn²)`, with the functions of modulus `k`, is a Lamé polynomial of order `n` with
eigenvalue `h`, then `sn^d cn^c dn^s Q(sn²)`, with the functions of modulus `k'` and

`Q(ξ) = P((1 - k'² ξ)/k²)`,

is a Lamé polynomial of order `n` with eigenvalue `n(n + 1) - h`. So passing to the complementary
modulus exchanges the factors `sn` and `dn` of the type and reflects the eigenvalues of each type
about `n(n + 1)/2`; in particular it reverses their order.

Analytically this is the substitution `z' = i(z - K - iK')` in Lamé's equation, under which `sn`,
`cn`, `dn` of modulus `k` at `z` are constant multiples of `dn`, `cn`, `sn` of modulus `k'` at `z'`,
so that `sn²(z, k) = (1 - k'² sn²(z', k'))/k²`. Here the result is proved algebraically, as an
identity between the operators `TauCeti.lamePolynomialOperator` of the two moduli.

## Main results

* `TauCeti.lamePolynomialOperator_comp_complementary`: if `T(ξ) = (1 - k'² ξ)/k²`, then the operator
  of modulus `k'` and type `(d, c, s)` sends `P ∘ T` to `ν(ν + 1) P ∘ T - (L P) ∘ T`, where `L` is
  the operator of modulus `k` and type `(s, c, d)`.
* `TauCeti.IsLamePolynomial.comp_complementary`,
  `TauCeti.isLamePolynomial_comp_complementary_iff`: `P` gives a Lamé polynomial of modulus `k`,
  type `(s, c, d)` and eigenvalue `h` if and only if `P ∘ T` gives one of modulus `k'`, type
  `(d, c, s)` and eigenvalue `n(n + 1) - h`.
* `TauCeti.image_setOf_isLamePolynomial_complementary`: `h ↦ n(n + 1) - h` maps the eigenvalues of
  type `(s, c, d)` for `k` onto those of type `(d, c, s)` for `k'`.
* `TauCeti.lame_eigenvalue_add_eigenvalue_rev`: if `e₀ < ⋯ < eₘ` and `e'₀ < ⋯ < e'ₘ` are these two
  sets of eigenvalues, then `eᵢ + e'ₘ₋ᵢ = n(n + 1)`.

## References

* NIST *Digital Library of Mathematical Functions*, §29.10, 29.10.1–29.10.4, and 29.3.7–29.3.8,
  <https://dlmf.nist.gov/29.10>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §23.47.
-/

public section

open Polynomial Set

namespace TauCeti

variable {k k' : ℝ} {s c d : Bool}

/-- **The operator of the complementary modulus.** Let `k ≠ 0`, `k² + k'² = 1` and
`T(ξ) = (1 - k'² ξ)/k²`. If `L` is the operator `lamePolynomialOperator ν k s c d`, then
`lamePolynomialOperator ν k' d c s`, with `s` and `d` exchanged, sends `P ∘ T` to
`ν(ν + 1) P ∘ T - (L P) ∘ T`. -/
theorem lamePolynomialOperator_comp_complementary (hk : k ≠ 0) (hkk' : k ^ 2 + k' ^ 2 = 1)
    (ν : ℝ) (s c d : Bool) (P : ℝ[X]) :
    lamePolynomialOperator ν k' d c s (P.comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X))) =
      (ν * (ν + 1)) • P.comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X)) -
        (lamePolynomialOperator ν k s c d P).comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X)) := by
  have hk' : k' ^ 2 = 1 - k ^ 2 := by linear_combination hkk'
  have hT : derivative (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X)) = C (-((k ^ 2)⁻¹ * k' ^ 2)) := by
    rw [derivative_C_mul, derivative_sub, derivative_one, derivative_C_mul_X, zero_sub, ← C_neg,
      ← C_mul, mul_neg]
  have hD (Q : ℝ[X]) : derivative (Q.comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X))) =
      C (-((k ^ 2)⁻¹ * k' ^ 2)) * (derivative Q).comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X)) := by
    rw [derivative_comp, hT]
  refine Polynomial.funext fun x ↦ ?_
  simp only [lamePolynomialOperator_apply, hD, derivative_C_mul, smul_eq_C_mul, eval_sub,
    eval_add, eval_neg, eval_mul, eval_comp, eval_C, eval_X, eval_one, eval_ofNat,
    lameTypeDegree_def, Nat.cast_add]
  generalize (derivative (derivative P)).eval _ = p₂
  generalize (derivative P).eval _ = p₁
  generalize P.eval _ = p₀
  rw [hk']
  cases s <;> cases c <;> cases d <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] <;>
    field_simp <;> ring

/-- The substitutions `ξ ↦ (1 - k'² ξ)/k²` and `ξ ↦ (1 - k² ξ)/k'²` are inverse to each other. -/
private theorem comp_complementary_comp (hk : k ≠ 0) (hk' : k' ≠ 0) (P : ℝ[X]) :
    (P.comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X))).comp (C (k' ^ 2)⁻¹ * (1 - C (k ^ 2) * X)) =
      P := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_comp, eval_mul, eval_sub, eval_one, eval_C, eval_X]
  congr 1
  field_simp
  ring

/-- **The duality of Lamé polynomials** (DLMF 29.10.1–29.10.4 for polynomials): for `k, k' ≠ 0`
with `k² + k'² = 1`, if `sn^s cn^c dn^d P(sn²)` is a Lamé polynomial of modulus `k` and order `n`
with eigenvalue `h`, then `sn^d cn^c dn^s Q(sn²)`, where `Q(ξ) = P((1 - k'² ξ)/k²)`, is a Lamé
polynomial of modulus `k'` and order `n` with eigenvalue `n(n + 1) - h`. -/
theorem IsLamePolynomial.comp_complementary (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hkk' : k ^ 2 + k' ^ 2 = 1) {n : ℕ} {h : ℝ} {P : ℝ[X]} (hP : IsLamePolynomial n k h s c d P) :
    IsLamePolynomial n k' (n * (n + 1) - h) d c s
      (P.comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X))) := by
  have hk₁ : k ^ 2 < 1 := by linarith [pow_two_pos_of_ne_zero hk']
  have hk₁' : k' ^ 2 < 1 := by linarith [pow_two_pos_of_ne_zero hk]
  have hL := Module.End.mem_eigenspace_iff.1 ((isLamePolynomial_iff hk₁).1 hP).2.1
  refine (isLamePolynomial_iff_hasEigenvector hk' hk₁').2 ⟨Module.End.mem_eigenspace_iff.2 ?_,
    fun h0 ↦ hP.ne_zero ?_⟩
  · rw [lamePolynomialOperator_comp_complementary hk hkk', hL, smul_comp, sub_smul]
  · rw [← comp_complementary_comp hk hk' P, h0, zero_comp]

/-- For `k, k' ≠ 0` with `k² + k'² = 1`, the polynomial `P((1 - k'² ξ)/k²)` gives a Lamé polynomial
of modulus `k'`, type `(d, c, s)` and eigenvalue `n(n + 1) - h` if and only if `P` gives one of
modulus `k`, type `(s, c, d)` and eigenvalue `h`. -/
theorem isLamePolynomial_comp_complementary_iff (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hkk' : k ^ 2 + k' ^ 2 = 1) {n : ℕ} {h : ℝ} {P : ℝ[X]} :
    IsLamePolynomial n k' (n * (n + 1) - h) d c s (P.comp (C (k ^ 2)⁻¹ * (1 - C (k' ^ 2) * X))) ↔
      IsLamePolynomial n k h s c d P := by
  refine ⟨fun hQ ↦ ?_, .comp_complementary hk hk' hkk'⟩
  simpa only [comp_complementary_comp hk hk', sub_sub_cancel] using
    hQ.comp_complementary hk' hk ((add_comm _ _).trans hkk')

/-- For `k, k' ≠ 0` with `k² + k'² = 1`, the reflection `h ↦ n(n + 1) - h` maps the set of
eigenvalues of the Lamé polynomials of modulus `k`, order `n` and type `(s, c, d)` onto the set for
modulus `k'`, order `n` and type `(d, c, s)`. -/
theorem image_setOf_isLamePolynomial_complementary (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hkk' : k ^ 2 + k' ^ 2 = 1) (n : ℕ) (s c d : Bool) :
    (fun h : ℝ ↦ n * (n + 1) - h) '' {h | ∃ P, IsLamePolynomial n k h s c d P} =
      {h | ∃ P, IsLamePolynomial n k' h d c s P} := by
  ext h
  constructor
  · rintro ⟨h, ⟨P, hP⟩, rfl⟩
    exact ⟨_, hP.comp_complementary hk hk' hkk'⟩
  · rintro ⟨P, hP⟩
    exact ⟨_, ⟨_, hP.comp_complementary hk' hk ((add_comm _ _).trans hkk')⟩, sub_sub_cancel _ _⟩

/-- **The duality of the eigenvalues of each type** (DLMF 29.3.7–29.3.8, type by type): let
`k, k' ≠ 0` with `k² + k'² = 1`. If `e` enumerates in increasing order the eigenvalues of the Lamé
polynomials of modulus `k`, order `n` and type `(s, c, d)`, and `e'` those of modulus `k'`,
order `n` and type `(d, c, s)`, then the `i`-th smallest value of `e` and the `i`-th largest value
of `e'` have sum `n(n + 1)`. Such enumerations exist by
`TauCeti.exists_strictMono_range_eq_setOf_isLamePolynomial`. -/
theorem lame_eigenvalue_add_eigenvalue_rev (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hkk' : k ^ 2 + k' ^ 2 = 1) {n m : ℕ} {e e' : Fin m → ℝ} (he : StrictMono e)
    (he' : StrictMono e') (hr : range e = {h | ∃ P, IsLamePolynomial n k h s c d P})
    (hr' : range e' = {h | ∃ P, IsLamePolynomial n k' h d c s P}) (i : Fin m) :
    e i + e' i.rev = n * (n + 1) := by
  have hf : StrictMono fun j : Fin m ↦ (n * (n + 1) - e j.rev : ℝ) := fun _ _ h ↦
    sub_lt_sub_left (he (Fin.rev_lt_rev.2 h)) _
  have : (fun j : Fin m ↦ (n * (n + 1) - e j.rev : ℝ)) = e' := by
    refine (hf.range_inj_of_wellFoundedLT he').1 ?_
    rw [hr', ← image_setOf_isLamePolynomial_complementary hk hk' hkk', ← hr, ← range_comp]
    exact Fin.rev_surjective.range_comp ((fun h : ℝ ↦ n * (n + 1) - h) ∘ e)
  simp [← this]

end TauCeti
