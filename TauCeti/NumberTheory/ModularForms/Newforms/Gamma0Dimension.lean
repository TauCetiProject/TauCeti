/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Gamma0Dimension
public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension
public import TauCeti.NumberTheory.ModularForms.Newforms.MartinValue
import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi

/-!
# The dimension of the trivial-nebentypus newspace in closed form

By the Möbius inversion of the old/new decomposition
(`TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors`), the dimension of
the trivial-nebentypus newspace `S_k(N, 1)ⁿᵉʷ` is `∑_{M ∣ N} (μ * μ)(N / M) · dim S_k(Γ₀(M))`. With
the closed form `CongruenceSubgroup.gamma0CuspDim` of `dim S_k(Γ₀(M))`
(`CongruenceSubgroup.finrank_cuspForm_eq_gamma0CuspDim`), this is an explicit function of the level
`N`. In weight two, `g⁺(N) = newDimension N` is the signed sum
`∑_{M ∣ N} (μ * μ)(N / M) · gamma0Genus M` of the genera of the curves `X₀(M)`.

This sum is Martin's expression `TauCeti.martinValue N`. The genus
`1 + ψ(M) / 12 - ε₂(M) / 4 - ε₃(M) / 3 - ε∞(M) / 2` has five terms, each multiplicative in `M`:
the constant `1`, the index `ψ(M)` of `Γ₀(M)` and the counts `ε₂`, `ε₃`, `ε∞` of elliptic points
and cusps. So each sum against `μ * μ` is multiplicative in `N`. As `μ * μ` takes the values
`1, -2, 1, 0, …` at `1, p, p², p³, …`, its value at `p ^ e` is the second difference of the term
at `p ^ e`, `p ^ (e - 1)` and `p ^ (e - 2)`, and these second differences are the entries of
Martin's table `TauCeti.martinLocalTerms`. Martin's bound for the expression then bounds `g⁺(N)` by
the level alone.

## Main results

* `TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_gamma0CuspDim`: the
  dimension of the trivial-nebentypus newspace in closed form, in every integral weight.
* `TauCeti.newDimension_eq_sum_gamma0Genus`: `g⁺(N) = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0Genus M`.
* `TauCeti.martinValue_eq_newDimension`: Martin's formula `g⁺(N) = martinValue N`.
* `TauCeti.twelve_mul_newDimension_le`, `TauCeti.twelve_mul_newDimension_eq_add_one_iff`: Martin's
  bound `12 g⁺(N) ≤ N + 1`, with equality exactly when `N = 35` or `N` is a prime congruent to `11`
  modulo `12`.
* `TauCeti.newDimension_thirty`, `TauCeti.newDimension_thirtyFive`: `g⁺(30) = 1` and `g⁺(35) = 3`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 5.8.3.
* Greg Martin, *Dimensions of the spaces of cusp forms and newforms on `Γ₀(N)` and `Γ₁(N)`*,
  J. Number Theory 112 (2005), 298–331, Theorems 1 and 2.
-/

public section

namespace TauCeti

open ArithmeticFunction CongruenceSubgroup
open scoped ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

/-- **The dimension of the trivial-nebentypus newspace in closed form**, in every integral weight
`k`: `dim S_k(N, 1)ⁿᵉʷ = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0CuspDim k M`. -/
theorem natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_gamma0CuspDim (k : ℤ) :
    (Module.finrank ℂ ↥(cuspFormsNew N k ⊓ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) : ℚ) =
      ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0CuspDim k M := by
  have h := congrArg (Int.cast : ℤ → ℚ)
    (natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors (N := N) k)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have : NeZero M := ⟨(Nat.pos_of_mem_divisors hM).ne'⟩
  rw [finrank_cuspForm_eq_gamma0CuspDim]

variable (N) in
/-- **The weight-two newspace dimension in closed form**:
`g⁺(N) = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0Genus M`, a sum of genera of the curves `X₀(M)`. -/
theorem newDimension_eq_sum_gamma0Genus :
    (newDimension N : ℚ) = ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0Genus M := by
  simp [newDimension_def,
    natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_gamma0CuspDim]

section Martin

/-- The sums `∑_{M ∣ N} (μ * μ)(N / M) f(M)` for a multiplicative `f` with `f 0 = 0`. They are
multiplicative in `N`, and since `μ * μ` takes the values `1, -2, 1, 0, 0, …` at
`1, p, p², p³, …`, their value at `p ^ e` is the second difference
`f(p ^ e) - 2 f(p ^ (e - 1)) + f(p ^ (e - 2))` (without the last term at `e = 1`). So the sum is
the product over the primes `p ∣ N` of `c p (v_p(N))` for any `c` with these local values. -/
private theorem sum_divisors_moebius_mul_moebius_mul_eq_prod {f : ℕ → ℚ} (h0 : f 0 = 0)
    (h1 : f 1 = 1) (hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    {c : ℕ → ℕ → ℚ} (hc₁ : ∀ p, p.Prime → f p - 2 = c p 1)
    (hc₂ : ∀ p e, p.Prime → f (p ^ (e + 2)) - 2 * f (p ^ (e + 1)) + f (p ^ e) = c p (e + 2)) :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * f M =
      ∏ p ∈ N.primeFactors, c p (N.factorization p) := by
  let F : ArithmeticFunction ℚ := ⟨f, h0⟩
  have hF := (isMultiplicative_moebius.mul isMultiplicative_moebius).intCast.mul
    (show F.IsMultiplicative from ⟨h1, hmul⟩)
  have hsum : ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * f M =
      (((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) * F) N := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
      (fun a b ↦ ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) a * F b)]
    simp [F, intCoe_apply]
  rw [hsum, hF.multiplicative_factorization _ (NeZero.ne N), Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero
    (hp'.factorization_pos_of_dvd (NeZero.ne N) (Nat.dvd_of_mem_primeFactors hp)).ne'
  rw [he, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b ↦ ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) a * F b),
    Nat.sum_divisors_prime_pow hp']
  have hdiv : ∀ i ∈ Finset.range (e + 1 + 1),
      ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) (p ^ i) * F (p ^ (e + 1) / p ^ i) =
        ((μ * μ) (p ^ i) : ℚ) * f (p ^ (e + 1 - i)) := fun i hi ↦ by
    simp [F, intCoe_apply, Nat.pow_div (Finset.mem_range_succ_iff.1 hi) hp'.pos]
  rw [Finset.sum_congr rfl hdiv]
  rcases e with _ | e
  · rw [← hc₁ p hp']
    simp [Finset.sum_range_succ, moebius_mul_moebius_apply_prime_pow hp', h1]
    ring
  · rw [← hc₂ p e hp']
    simp [Finset.sum_range_succ', moebius_mul_moebius_apply_prime_pow hp']
    ring

/-- The `ψ`-term: `∑_{M ∣ N} (μ * μ)(N / M) ψ(M) = N S`, with `S` the first coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_dedekindPsi :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * dedekindPsi M = N * martinTerms N 0 := by
  rw [sum_divisors_moebius_mul_moebius_mul_eq_prod (f := fun n ↦ (dedekindPsi n : ℚ))
    (c := fun p e ↦ (p : ℚ) ^ e * martinLocalTerms p e 0) (by simp) (by simp)
    (fun h ↦ by exact_mod_cast isMultiplicative_dedekindPsi.map_mul_of_coprime h) ?_ ?_,
    Finset.prod_mul_distrib, martinTerms_apply]
  · congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization (NeZero.ne N)).symm
  · intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [dedekindPsi_apply_prime hp, martinLocalTerms_prime_one hp]
    field_simp
    ring
  · intro p e hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [martinLocalTerms_of_prime hp (by omega)]
    rcases e with _ | e
    · simp [dedekindPsi_apply_prime_pow hp, dedekindPsi_apply_prime hp]
      field_simp
      ring
    · simp [dedekindPsi_apply_prime_pow hp]
      field_simp
      ring

/-- The cusp term: `∑_{M ∣ N} (μ * μ)(N / M) ε∞(M) = I`, the second coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_gamma0Cusps :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0Cusps M = martinTerms N 1 := by
  rw [sum_divisors_moebius_mul_moebius_mul_eq_prod (c := fun p e ↦ martinLocalTerms p e 1)
    (by simp [gamma0Cusps_def]) gamma0Cusps_one gamma0Cusps_mul ?_ ?_, martinTerms_apply]
  · intro p hp
    have h := gamma0Cusps_prime_pow hp one_ne_zero
    norm_num at h
    simp [h, martinLocalTerms_prime_one hp]
  · intro p e hp
    have hodd (t : ℕ) : gamma0Cusps (p ^ (2 * t + 1)) = 2 * p ^ t := by
      rw [gamma0Cusps_prime_pow hp (by omega), show (2 * t + 1) / 2 = t by omega,
        show (2 * t + 1 - 1) / 2 = t by omega]
      ring
    have heven (t : ℕ) : gamma0Cusps (p ^ (2 * t + 2)) = (p + 1) * p ^ t := by
      rw [gamma0Cusps_prime_pow hp (by omega), show (2 * t + 2) / 2 = t + 1 by omega,
        show (2 * t + 2 - 1) / 2 = t by omega]
      ring
    rw [martinLocalTerms_of_prime hp (by omega)]
    simp only [Matrix.cons_val]
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' e
    · rcases t with _ | t
      · have h1 := hodd 0
        have h2 := heven 0
        norm_num at h1 h2
        norm_num [h1, h2]
        ring
      · rw [heven (t + 1), hodd (t + 1), show 2 * (t + 1) = 2 * t + 2 by ring, heven t,
          ite_eq_right (by omega), ite_eq_right (by omega),
          show (2 * t + 2 + 2) / 2 - 2 = t by omega]
        ring
    · rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by ring, hodd (t + 1),
        show 2 * t + 1 + 1 = 2 * t + 2 by ring, heven t, hodd t, ite_eq_left (by omega)]
      ring

/-- The order-two elliptic term: `∑_{M ∣ N} (μ * μ)(N / M) ε₂(M) = A`, the third coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_gamma0EllipticTwo :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0EllipticTwo M = martinTerms N 2 := by
  rw [sum_divisors_moebius_mul_moebius_mul_eq_prod (c := fun p e ↦ martinLocalTerms p e 2)
    (by simp [gamma0EllipticTwo_def]) gamma0EllipticTwo_one gamma0EllipticTwo_mul ?_ ?_,
    martinTerms_apply]
  · intro p hp
    rcases eq_or_ne p 2 with rfl | hp2
    · have h := gamma0EllipticTwo_two_pow 1
      norm_num at h
      norm_num [h, martinLocalTerms_prime_one Nat.prime_two]
    · have h := gamma0EllipticTwo_prime_pow_of_ne_two hp hp2 one_ne_zero
      rw [pow_one] at h
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega
      rcases h4 with h4 | h4
      · norm_num [h, martinLocalTerms_prime_one hp, hp2, h4, ZMod.χ₄_nat_one_mod_four h4]
      · norm_num [h, martinLocalTerms_prime_one hp, hp2, h4, ZMod.χ₄_nat_three_mod_four h4]
  · intro p e hp
    rw [martinLocalTerms_of_prime hp (by omega)]
    simp only [Matrix.cons_val]
    rcases eq_or_ne p 2 with rfl | hp2
    · simp only [gamma0EllipticTwo_two_pow]
      rcases e with _ | _ | e <;> norm_num
    · have h (k : ℕ) (hk : k ≠ 0) := gamma0EllipticTwo_prime_pow_of_ne_two hp hp2 hk
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega
      rcases e with _ | e
      · rw [h _ (by omega), h _ (by omega)]
        rcases h4 with h4 | h4
        · norm_num [hp2, h4, ZMod.χ₄_nat_one_mod_four h4]
        · norm_num [hp2, h4, ZMod.χ₄_nat_three_mod_four h4]
      · rw [h _ (by omega), h _ (by omega), h _ (by omega), ite_eq_right hp2]
        split_ifs <;> first | omega | ring

/-- The order-three elliptic term: `∑_{M ∣ N} (μ * μ)(N / M) ε₃(M) = B`, the fourth coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_gamma0EllipticThree :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0EllipticThree M = martinTerms N 3 := by
  have hleg {p : ℕ} (hp3 : p % 3 = 1 ∨ p % 3 = 2) :
      legendreSym 3 p = if p % 3 = 1 then 1 else -1 := by
    rw [legendreSym.mod, ← Int.natCast_emod]
    rcases hp3 with h | h
    · simp [h]
    · rw [h]
      decide
  rw [sum_divisors_moebius_mul_moebius_mul_eq_prod (c := fun p e ↦ martinLocalTerms p e 3)
    (by simp [gamma0EllipticThree_def]) gamma0EllipticThree_one gamma0EllipticThree_mul ?_ ?_,
    martinTerms_apply]
  · intro p hp
    rcases eq_or_ne p 3 with rfl | hp3
    · have h := gamma0EllipticThree_three_pow 1
      norm_num at h
      norm_num [h, martinLocalTerms_prime_one Nat.prime_three]
    · have h := gamma0EllipticThree_prime_pow_of_ne_three hp hp3 one_ne_zero
      rw [pow_one] at h
      have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
        have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1
          ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3))
        omega
      rw [h, hleg h3]
      rcases h3 with h3 | h3 <;> norm_num [martinLocalTerms_prime_one hp, hp3, h3]
  · intro p e hp
    rw [martinLocalTerms_of_prime hp (by omega)]
    simp only [Matrix.cons_val]
    rcases eq_or_ne p 3 with rfl | hp3
    · simp only [gamma0EllipticThree_three_pow]
      rcases e with _ | _ | e <;> norm_num
    · have h (k : ℕ) (hk : k ≠ 0) := gamma0EllipticThree_prime_pow_of_ne_three hp hp3 hk
      have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
        have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1
          ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3))
        omega
      rcases e with _ | e
      · rw [h _ (by omega), h _ (by omega), hleg h3]
        rcases h3 with h3 | h3 <;> norm_num [hp3, h3]
      · rw [h _ (by omega), h _ (by omega), h _ (by omega), ite_eq_right hp3]
        split_ifs <;> first | omega | ring

/-- The Möbius term: `∑_{M ∣ N} (μ * μ)(N / M) = μ(N)`, the last coordinate of
`martinTerms N`, since `μ * μ * ζ = μ`. -/
private theorem sum_divisors_moebius_mul_moebius :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) = martinTerms N 4 := by
  rw [martinTerms_apply_four (NeZero.ne N), Nat.sum_div_divisors N (fun d ↦ ((μ * μ) d : ℚ)),
    ← Int.cast_sum, ← coe_mul_zeta_apply, mul_assoc, moebius_mul_coe_zeta, mul_one]

variable (N) in
/-- **Martin's dimension formula** (Martin, Theorem 1 at weight two): the dimension `g⁺(N)` of the
weight-two newspace on `Γ₀(N)` is `N S / 12 - I / 2 - A / 4 - B / 3 + M`, Martin's expression
`martinValue N`. This is `dimension_comparison` of the EllipticCurveModularityPartII roadmap
(§1.3). -/
theorem martinValue_eq_newDimension : martinValue N = newDimension N := by
  have hG (M : ℕ) (hM : M ∈ N.divisors) : ((μ * μ) (N / M) : ℚ) * gamma0Genus M =
      ((μ * μ) (N / M) : ℚ) + ((μ * μ) (N / M) : ℚ) * dedekindPsi M / 12 -
        ((μ * μ) (N / M) : ℚ) * gamma0Cusps M / 2 -
        ((μ * μ) (N / M) : ℚ) * gamma0EllipticTwo M / 4 -
        ((μ * μ) (N / M) : ℚ) * gamma0EllipticThree M / 3 := by
    rw [gamma0Genus_def, dedekindPsi_eq_prod (Nat.pos_of_mem_divisors hM).ne']
    ring
  rw [newDimension_eq_sum_gamma0Genus, Finset.sum_congr rfl hG,
    martinValue_of_ne_zero (NeZero.ne N)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_divisors_moebius_mul_moebius, sum_divisors_moebius_mul_moebius_mul_dedekindPsi,
    sum_divisors_moebius_mul_moebius_mul_gamma0Cusps,
    sum_divisors_moebius_mul_moebius_mul_gamma0EllipticTwo,
    sum_divisors_moebius_mul_moebius_mul_gamma0EllipticThree]
  ring

variable (N) in
/-- **Martin's bound** (Martin, Theorem 2): `12 g⁺(N) ≤ N + 1` for every level `N`. With
`twelve_mul_newDimension_eq_add_one_iff`, this is `martin_bound` of the
EllipticCurveModularityPartII roadmap (§1.4). -/
theorem twelve_mul_newDimension_le : 12 * newDimension N ≤ N + 1 := by
  have h := twelve_mul_martinValue_le N
  rw [martinValue_eq_newDimension] at h
  exact_mod_cast h

/-- **The equality case of Martin's bound** (Martin, Theorem 2): `12 g⁺(N) = N + 1` exactly when
`N = 35` or `N` is a prime congruent to `11` modulo `12`. -/
theorem twelve_mul_newDimension_eq_add_one_iff :
    12 * newDimension N = N + 1 ↔ N = 35 ∨ (N.Prime ∧ N % 12 = 11) := by
  rw [← twelve_mul_martinValue_eq_add_one_iff, martinValue_eq_newDimension]
  norm_cast

/-- There are three weight-two newforms of level `35` with trivial character: `12 g⁺(35) = 36`. -/
theorem newDimension_thirtyFive : newDimension 35 = 3 := by
  have h := martinValue_eq_newDimension 35
  rw [martinValue_thirtyFive] at h
  exact_mod_cast h.symm

/-- There is one weight-two newform of level `30` with trivial character. -/
theorem newDimension_thirty : newDimension 30 = 1 := by
  have h := martinValue_eq_newDimension 30
  rw [martinValue_thirty] at h
  exact_mod_cast h.symm

end Martin

end TauCeti
