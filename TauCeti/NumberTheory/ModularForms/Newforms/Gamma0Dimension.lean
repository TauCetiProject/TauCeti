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
at `p ^ e`, `p ^ (e - 1)` and `p ^ (e - 2)`
(`ArithmeticFunction.IsMultiplicative.sum_divisors_moebius_mul_moebius_mul_eq_prod_primeFactors`),
and these second differences are Martin's table `TauCeti.martinLocalTerms p e`: for `ψ`, `p ^ e`
times its first entry, and for `ε∞`, `ε₂`, `ε₃` and the constant `1`, its other four entries.
Martin's bound for the expression then bounds `g⁺(N)` by the level alone.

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

omit [NeZero N] in
/-- The `ψ`-term: `∑_{M ∣ N} (μ * μ)(N / M) ψ(M) = N S`, with `S` the first coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_dedekindPsi :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * dedekindPsi M = N * martinTerms N 0 := by
  obtain rfl | hN := eq_or_ne N 0
  · simp
  refine (IsMultiplicative.sum_divisors_moebius_mul_moebius_mul_eq_prod_primeFactors
    isMultiplicative_dedekindPsi.intCast hN
    (c := fun p e ↦ (p : ℚ) ^ e * martinLocalTerms p e 0) (fun p hp ↦ ?_)
    (fun p e hp ↦ ?_)).trans ?_
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [dedekindPsi_apply_prime hp, martinLocalTerms_prime_one hp]
    field_simp
    ring
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [martinLocalTerms_of_prime hp (by omega)]
    rcases e with _ | e
    · simp [dedekindPsi_apply_prime_pow hp, dedekindPsi_apply_prime hp]
      field_simp
      ring
    · simp [dedekindPsi_apply_prime_pow hp]
      field_simp
      ring
  · rw [Finset.prod_mul_distrib, martinTerms_apply]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hN).symm

/-- The cusp term: `∑_{M ∣ N} (μ * μ)(N / M) ε∞(M) = I`, the second coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_gamma0Cusps :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0Cusps M = martinTerms N 1 := by
  rw [martinTerms_apply]
  refine IsMultiplicative.sum_divisors_moebius_mul_moebius_mul_eq_prod_primeFactors
    (f := ⟨gamma0Cusps, by simp [gamma0Cusps_def]⟩) ⟨gamma0Cusps_one, gamma0Cusps_mul⟩
    (NeZero.ne N) (c := fun p e ↦ martinLocalTerms p e 1) (fun p hp ↦ ?_) (fun p e hp ↦ ?_)
  · have h := gamma0Cusps_prime_pow hp one_ne_zero
    norm_num at h
    simp [h, martinLocalTerms_prime_one hp]
  · -- `gamma0Cusps_prime_pow` at odd and even exponents, with the halved exponents evaluated.
    have hodd (t : ℕ) : gamma0Cusps (p ^ (2 * t + 1)) = 2 * p ^ t := by
      have h₁ : (2 * t + 1) / 2 = t := by omega
      have h₂ : (2 * t + 1 - 1) / 2 = t := by omega
      rw [gamma0Cusps_prime_pow hp (by omega), h₁, h₂]
      ring
    have heven (t : ℕ) : gamma0Cusps (p ^ (2 * t + 2)) = (p + 1) * p ^ t := by
      have h₁ : (2 * t + 2) / 2 = t + 1 := by omega
      have h₂ : (2 * t + 2 - 1) / 2 = t := by omega
      rw [gamma0Cusps_prime_pow hp (by omega), h₁, h₂]
      ring
    rw [martinLocalTerms_of_prime hp (by omega)]
    simp only [Matrix.cons_val, coe_mk]
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' e
    · rcases t with _ | t
      · have h1 := hodd 0
        have h2 := heven 0
        norm_num at h1 h2
        norm_num [h1, h2]
        ring
      · -- Bring the three exponents `2 (t + 1) + 2`, `2 (t + 1) + 1`, `2 (t + 1)` to the forms
        -- of `heven` and `hodd`, and evaluate Martin's exponent `e / 2 - 2` at `e = 2 t + 4`.
        have he : 2 * (t + 1) = 2 * t + 2 := by ring
        have hm : (2 * t + 2 + 2) / 2 - 2 = t := by omega
        rw [heven (t + 1), hodd (t + 1), he, heven t, ite_eq_right (by omega),
          ite_eq_right (by omega), hm]
        ring
    · -- The same for the exponents `2 t + 3`, `2 t + 2`, `2 t + 1` of an odd `e = 2 t + 1`.
      have he₂ : 2 * t + 1 + 2 = 2 * (t + 1) + 1 := by ring
      have he₁ : 2 * t + 1 + 1 = 2 * t + 2 := by ring
      rw [he₂, hodd (t + 1), he₁, heven t, hodd t, ite_eq_left (by omega)]
      ring

/-- The order-two elliptic term: `∑_{M ∣ N} (μ * μ)(N / M) ε₂(M) = A`, the third coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_gamma0EllipticTwo :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0EllipticTwo M = martinTerms N 2 := by
  have hpow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≠ 0) :
      gamma0EllipticTwo (p ^ k) = if p % 4 = 1 then 2 else 0 := by
    rw [gamma0EllipticTwo_prime_pow_of_ne_two hp hp2 hk, ZMod.χ₄_nat_eq_if_mod_four,
      hp.eq_two_or_odd.resolve_left hp2]
    by_cases h4 : p % 4 = 1 <;> norm_num [h4]
  have hprime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
      gamma0EllipticTwo p = if p % 4 = 1 then 2 else 0 := by
    simpa using hpow hp hp2 one_ne_zero
  rw [martinTerms_apply]
  refine IsMultiplicative.sum_divisors_moebius_mul_moebius_mul_eq_prod_primeFactors
    (f := ⟨gamma0EllipticTwo, by simp [gamma0EllipticTwo_def]⟩)
    ⟨gamma0EllipticTwo_one, gamma0EllipticTwo_mul⟩ (NeZero.ne N)
    (c := fun p e ↦ martinLocalTerms p e 2) (fun p hp ↦ ?_) (fun p e hp ↦ ?_)
  · rcases eq_or_ne p 2 with rfl | hp2
    · have h := gamma0EllipticTwo_two_pow 1
      norm_num at h
      norm_num [h, martinLocalTerms_prime_one Nat.prime_two]
    · by_cases h4 : p % 4 = 1 <;> norm_num [martinLocalTerms_prime_one hp, hprime hp hp2, hp2, h4]
  · rw [martinLocalTerms_of_prime hp (by omega)]
    simp only [Matrix.cons_val, coe_mk]
    rcases eq_or_ne p 2 with rfl | hp2
    · simp only [gamma0EllipticTwo_two_pow]
      rcases e with _ | _ | e <;> norm_num
    · rcases e with _ | e <;> by_cases h4 : p % 4 = 1 <;>
        norm_num [hpow hp hp2, hprime hp hp2, hp2, h4]

/-- The order-three elliptic term: `∑_{M ∣ N} (μ * μ)(N / M) ε₃(M) = B`, the fourth coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_mul_gamma0EllipticThree :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0EllipticThree M = martinTerms N 3 := by
  have hpow {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hk : k ≠ 0) :
      gamma0EllipticThree (p ^ k) = if p % 3 = 1 then 2 else 0 := by
    have h3 : ¬3 ∣ p := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
    rw [gamma0EllipticThree_prime_pow_of_ne_three hp hp3 hk, legendreSym.mod, ← Int.natCast_emod]
    obtain h | h : p % 3 = 1 ∨ p % 3 = 2 := by omega
    · norm_num [h]
    · rw [h, Nat.cast_ofNat, legendreSym.at_two (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
  have hprime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
      gamma0EllipticThree p = if p % 3 = 1 then 2 else 0 := by
    simpa using hpow hp hp3 one_ne_zero
  rw [martinTerms_apply]
  refine IsMultiplicative.sum_divisors_moebius_mul_moebius_mul_eq_prod_primeFactors
    (f := ⟨gamma0EllipticThree, by simp [gamma0EllipticThree_def]⟩)
    ⟨gamma0EllipticThree_one, gamma0EllipticThree_mul⟩ (NeZero.ne N)
    (c := fun p e ↦ martinLocalTerms p e 3) (fun p hp ↦ ?_) (fun p e hp ↦ ?_)
  · rcases eq_or_ne p 3 with rfl | hp3
    · have h := gamma0EllipticThree_three_pow 1
      norm_num at h
      norm_num [h, martinLocalTerms_prime_one Nat.prime_three]
    · by_cases h3 : p % 3 = 1 <;> norm_num [martinLocalTerms_prime_one hp, hprime hp hp3, hp3, h3]
  · rw [martinLocalTerms_of_prime hp (by omega)]
    simp only [Matrix.cons_val, coe_mk]
    rcases eq_or_ne p 3 with rfl | hp3
    · simp only [gamma0EllipticThree_three_pow]
      rcases e with _ | _ | e <;> norm_num
    · rcases e with _ | e <;> by_cases h3 : p % 3 = 1 <;>
        norm_num [hpow hp hp3, hprime hp hp3, hp3, h3]

/-- The Möbius term: `∑_{M ∣ N} (μ * μ)(N / M) = μ(N)`, the last coordinate of
`martinTerms N`. -/
private theorem sum_divisors_moebius_mul_moebius_div :
    ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) = martinTerms N 4 := by
  rw [martinTerms_apply_four (NeZero.ne N), Nat.sum_div_divisors N (fun d ↦ ((μ * μ) d : ℚ)),
    ← Int.cast_sum, sum_divisors_moebius_mul_moebius]

variable (N) in
/-- **Martin's dimension formula** (Martin, Theorem 1 at weight two): the dimension `g⁺(N)` of the
weight-two newspace on `Γ₀(N)` is `N S / 12 - I / 2 - A / 4 - B / 3 + M`, Martin's expression
`martinValue N`. -/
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
    sum_divisors_moebius_mul_moebius_div, sum_divisors_moebius_mul_moebius_mul_dedekindPsi,
    sum_divisors_moebius_mul_moebius_mul_gamma0Cusps,
    sum_divisors_moebius_mul_moebius_mul_gamma0EllipticTwo,
    sum_divisors_moebius_mul_moebius_mul_gamma0EllipticThree]
  ring

variable (N) in
/-- **Martin's bound** (Martin, Theorem 2): `12 g⁺(N) ≤ N + 1` for every level `N`. With
`twelve_mul_newDimension_eq_add_one_iff`, this is Martin's sharp bound. -/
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
