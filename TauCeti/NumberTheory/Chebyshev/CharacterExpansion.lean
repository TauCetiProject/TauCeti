/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass

/-!
# Primitive character sums and the Chebyshev function in a progression

For a reduced residue class `a`, character orthogonality expresses `ψ(x; q, a)` as an average
of twisted von Mangoldt sums. Replacing each character by its primitive source incurs an error
only at powers of primes dividing the ambient modulus. A bound on the sum of the primitive errors
suffices; no uniform pointwise bound is needed. This is the orthogonality step of the prime
number theorem in Linnik's range; see Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
The model with a single exceptional term `-x ^ β / β` at a real character follows Gallagher's
relative estimate, P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math.
11 (1970), 329–339.

The same orthogonality step at the ambient level, `Chebyshev.abs_psiAP_sub_div_totient_le`, and the
comparison `Chebyshev.norm_sum_one_mul_vonMangoldt_sub_le` of the principal character with `ψ` hold
uniformly in the modulus. They serve both a fixed modulus and moduli that grow with `x`, as in the
Siegel–Walfisz theorem.
-/

public section

open ArithmeticFunction Finset
open scoped Chebyshev ComplexConjugate

namespace DirichletCharacter

/-- Replacing an induced character by its source in a truncated von Mangoldt sum costs at most
`ω(q) log(max x 1)`, where `q` is the ambient level and `ω` counts distinct prime factors. -/
theorem norm_sum_mul_vonMangoldt_changeLevel_sub_le {m q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ m) (hmq : m ∣ q) (x : ℝ) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, (changeLevel hmq χ) n * (Λ n : ℂ)) -
        ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤ #q.primeFactors * Real.log (max x 1) := by
  classical
  let f (a : ZMod q) : ℂ := χ (ZMod.castHom hmq (ZMod m) a)
  have hχ (a : ZMod q) (ha : IsUnit a) : changeLevel hmq χ a = f a := by
    obtain ⟨u, rfl⟩ := ha
    exact changeLevel_eq_cast_of_dvd χ hmq u
  have hsum : (∑ n ∈ Ioc 0 ⌊x⌋₊, (changeLevel hmq χ) n * (Λ n : ℂ)) =
      ∑ a : ZMod q with IsUnit a, Chebyshev.psiAP q a x • f a := by
    simp_rw [mul_comm _ ((Λ _ : ℝ) : ℂ), ← Complex.real_smul]
    rw [← Chebyshev.sum_psiAP_smul, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : IsUnit a
    · simp [ha, hχ a ha]
    · simp [ha, MulChar.map_nonunit _ ha]
  rcases le_or_gt 1 x with hx | hx
  · rw [max_eq_left hx, hsum, norm_sub_rev]
    simpa only [f, map_natCast, Complex.real_smul, mul_comm ((Λ _ : ℝ) : ℂ)] using
      Chebyshev.norm_sum_vonMangoldt_smul_sub_sum_psiAP_smul_le
        (f := f) (fun a _ ↦ χ.norm_le_one _) hx
  · simp [Nat.floor_eq_zero.mpr hx, max_eq_right hx.le]

end DirichletCharacter

namespace Chebyshev

/-- The Chebyshev function in a reduced class is the character average of the twisted
von Mangoldt sums at the same level, with the upper endpoint included. -/
theorem psiAP_eq_sum_char {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℝ) :
    (psiAP q a x : ℂ) = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      conj (χ a) * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) := by
  have hinv (χ : DirichletCharacter ℂ q) : χ a⁻¹ = conj (χ a) := by
    obtain ⟨u, rfl⟩ := ha
    simpa only [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, starRingEnd_apply] using
      (MulChar.star_apply' χ (u : ZMod q)).symm
  rw [psiAP_eq_sum_residueClass]
  push_cast
  simp_rw [vonMangoldt.residueClass_apply ha, hinv, mul_sum, mul_assoc]
  exact sum_comm

/-- In a reduced residue class, the error relative to any models `M` of the twisted von Mangoldt
sums is at most the mean of the errors of the characters at the same level. -/
theorem norm_psiAP_sub_le_mean_character_error {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (x : ℝ) (M : DirichletCharacter ℂ q → ℂ) :
    ‖(psiAP q a x : ℂ) - (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, conj (χ a) * M χ‖ ≤
      (∑ χ : DirichletCharacter ℂ q,
        ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) - M χ‖) / q.totient := by
  rw [psiAP_eq_sum_char ha x, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
    Complex.norm_natCast, inv_mul_eq_div]
  gcongr
  refine norm_sum_le_of_le _ fun χ _ ↦ ?_
  rw [← mul_sub, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

open Classical in
/-- **Orthogonality bound.** In a reduced residue class modulo `q ≠ 0`, the error
`ψ(x; q, a) - x / φ(q)` is at most the average over the Dirichlet characters `χ` modulo `q` of
the errors `‖∑_{n ≤ x} χ(n) Λ(n) - [χ = 1] x‖` of the twisted von Mangoldt sums. -/
theorem abs_psiAP_sub_div_totient_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℝ) :
    |psiAP q a x - x / q.totient| ≤ (∑ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) - if χ = 1 then (x : ℂ) else 0‖) / q.totient := by
  have h := norm_psiAP_sub_le_mean_character_error ha x fun χ ↦ if χ = 1 then (x : ℂ) else 0
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, MulChar.one_apply ha, map_one,
    one_mul, inv_mul_eq_div] at h
  rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast]

/-- The von Mangoldt sum twisted by the principal character modulo `q ≠ 0` differs from `x` by
at most `|ψ(x) - x| + ω(q) log x` for `x ≥ 1`: it loses from `ψ(x)` only the residue classes
that are not units. -/
theorem norm_sum_one_mul_vonMangoldt_sub_le {q : ℕ} [NeZero q] {x : ℝ} (hx : 1 ≤ x) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) - x‖ ≤
      |ψ x - x| + #q.primeFactors * Real.log x := by
  have h := (1 : DirichletCharacter ℂ 1).norm_sum_mul_vonMangoldt_changeLevel_sub_le
    (one_dvd q) x
  have hψ : ∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ 1) n * (Λ n : ℂ) = (ψ x : ℂ) := by
    simp [psi, MulChar.one_apply (isUnit_of_subsingleton _)]
  rw [DirichletCharacter.changeLevel_one, max_eq_left hx, hψ] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ψ x : ℂ) _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, add_comm]
  gcongr

/-- The error in a progression is at most the mean of the primitive-character errors plus
the contribution of powers of primes dividing the modulus. The primitive models `M` are weighted
by the characters at the ambient level, not their primitive sources. -/
theorem norm_psiAP_sub_le_mean_primitiveCharacter_error_add {q : ℕ} [NeZero q] (a : ZMod q) (x : ℝ)
    (M : DirichletCharacter ℂ q → ℂ) :
    ‖(psiAP q a x : ℂ) - (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, conj (χ a) * M χ‖ ≤
      (∑ χ : DirichletCharacter ℂ q,
        ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) - M χ‖) / q.totient +
        #q.primeFactors * Real.log (max x 1) := by
  classical
  let D : ℝ := #q.primeFactors * Real.log (max x 1)
  let B (χ : DirichletCharacter ℂ q) : ℝ :=
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) - M χ‖
  by_cases ha : IsUnit a
  · have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    refine (norm_psiAP_sub_le_mean_character_error ha x M).trans ?_
    calc
      _ ≤ (∑ χ : DirichletCharacter ℂ q, (B χ + D)) / q.totient := by
        gcongr with χ
        have h := χ.primitiveCharacter.norm_sum_mul_vonMangoldt_changeLevel_sub_le
          χ.conductor_dvd_level x
        rw [χ.changeLevel_primitiveCharacter] at h
        exact (norm_sub_le_norm_sub_add_norm_sub _
          (∑ n ∈ Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) _).trans
            ((add_le_add_left h (B χ)).trans (le_of_eq (add_comm D (B χ))))
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul, add_div,
          mul_div_cancel_left₀ _ hφ]
  · simp only [MulChar.map_nonunit _ ha, _root_.map_zero, zero_mul, sum_const_zero, mul_zero,
      sub_zero, Complex.norm_real, Real.norm_of_nonneg (psiAP_nonneg q a x)]
    calc
      psiAP q a x ≤ psiAP q a (max x 1) := psiAP_mono q a (le_max_left ..)
      _ ≤ ∑ b : ZMod q with ¬ IsUnit b, psiAP q b (max x 1) :=
        single_le_sum (fun b _ ↦ psiAP_nonneg q b _) (mem_filter.2 ⟨mem_univ _, ha⟩)
      _ ≤ D := sum_psiAP_not_isUnit_le_card_mul_log (le_max_right ..)
      _ ≤ _ := le_add_of_nonneg_left <|
        div_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)

open Classical in
/-- The real class error when the primitive-character models consist of the principal term
`x` and one correction `-E` at `χ₁`. For a real exceptional character take
`E = x ^ β / β`; taking `E = 0` gives the model without an exceptional term. -/
theorem abs_psiAP_sub_exceptional_le_mean_primitiveCharacter_error_add {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) (x : ℝ) (χ₁ : DirichletCharacter ℂ q) (E : ℝ) :
    |psiAP q a x - (x - (χ₁ a).re * E) / q.totient| ≤
      (∑ χ : DirichletCharacter ℂ q, ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) -
        ((if χ = 1 then (x : ℂ) else 0) - (if χ = χ₁ then (E : ℂ) else 0))‖) / q.totient +
        #q.primeFactors * Real.log (max x 1) := by
  have h := norm_psiAP_sub_le_mean_primitiveCharacter_error_add a x
    (fun χ ↦ (if χ = 1 then (x : ℂ) else 0) - (if χ = χ₁ then (E : ℂ) else 0))
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    MulChar.one_apply ha, map_one, one_mul] at h
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← sub_div] at h
  refine le_trans ?_ h
  simpa only [Complex.sub_re, Complex.ofReal_re, Complex.div_natCast_re, Complex.mul_re,
    Complex.conj_re, Complex.ofReal_im, mul_zero, sub_zero] using
    (Complex.abs_re_le_norm ((psiAP q a x : ℂ) -
      ((x : ℂ) - conj (χ₁ a) * (E : ℂ)) / (q.totient : ℂ)))

end Chebyshev
