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

The genus of `X₀(M)` is `1 + ψ(M) / 12 - ε₂(M) / 4 - ε₃(M) / 3 - ε∞(M) / 2`, where `ψ` is the
Dedekind function (the index of `Γ₀(M)`) and `ε₂`, `ε₃`, `ε∞` count the elliptic points and the
cusps. Each of the five terms is a multiplicative function of `M`, so its convolution with `μ * μ`
is multiplicative and is determined by its second differences along prime powers. These are
Martin's local factors: `1 ↦ μ`, `ψ ↦ N s`, `ε₂ ↦ v₂`, `ε₃ ↦ v₃` and `ε∞ ↦ v∞`
(`TauCeti.martinLocalTerms`). This gives Martin's formula `g⁺(N) = martinValue N`, and with it
Martin's bound `12 g⁺(N) ≤ N + 1` together with its equality case.

## Main results

* `TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_gamma0CuspDim`: the
  dimension of the trivial-nebentypus newspace in closed form, in every integral weight.
* `TauCeti.newDimension_eq_sum_gamma0Genus`: `g⁺(N) = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0Genus M`.
* `TauCeti.newDimension_eq_martinValue`: Martin's formula `g⁺(N) = martinValue N`.
* `TauCeti.twelve_mul_newDimension_le`, `TauCeti.twelve_mul_newDimension_eq_add_one_iff`:
  Martin's bound `12 g⁺(N) ≤ N + 1`, with equality exactly when `N = 35` or `N` is a prime
  congruent to `11` modulo `12`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 5.8.3.
* Greg Martin, *Dimensions of the spaces of cusp forms and newforms on `Γ₀(N)` and `Γ₁(N)`*,
  J. Number Theory 112 (2005), 298–331, Theorems 1 and 2.
-/

public section

namespace TauCeti

open ArithmeticFunction CongruenceSubgroup Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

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

/-! ### The terms of the genus formula as multiplicative functions -/

/-- Martin's coordinate `j` as an arithmetic function: `N ↦ martinTerms N j` for `N ≠ 0`. -/
private def martinCoord (j : Fin 5) : ArithmeticFunction ℚ :=
  ⟨fun N ↦ if N = 0 then 0 else martinTerms N j, by simp⟩

private theorem martinCoord_apply (j : Fin 5) {N : ℕ} (hN : N ≠ 0) :
    martinCoord j N = martinTerms N j := by
  simp [martinCoord, hN]

private theorem isMultiplicative_martinCoord (j : Fin 5) : (martinCoord j).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [martinCoord_apply], fun {m n} hm hn hmn ↦ ?_⟩
  rw [martinCoord_apply j (mul_ne_zero hm hn), martinCoord_apply j hm, martinCoord_apply j hn,
    martinTerms_mul hmn, Pi.mul_apply]

private theorem martinCoord_prime_pow (j : Fin 5) {p k : ℕ} (hp : p.Prime) :
    martinCoord j (p ^ k) = martinLocalTerms p k j := by
  rw [martinCoord_apply j (pow_ne_zero k hp.ne_zero), martinTerms_prime_pow hp]

/-- The closed form of `ε₂` as an arithmetic function. -/
private def ellipticTwoFun : ArithmeticFunction ℚ := ⟨gamma0EllipticTwo, gamma0EllipticTwo_zero⟩

/-- The closed form of `ε₃` as an arithmetic function. -/
private def ellipticThreeFun : ArithmeticFunction ℚ :=
  ⟨gamma0EllipticThree, gamma0EllipticThree_zero⟩

/-- The closed form of `ε∞` as an arithmetic function. -/
private def cuspsFun : ArithmeticFunction ℚ := ⟨gamma0Cusps, gamma0Cusps_zero⟩

private theorem ellipticTwoFun_apply (n : ℕ) : ellipticTwoFun n = gamma0EllipticTwo n := (rfl)

private theorem ellipticThreeFun_apply (n : ℕ) : ellipticThreeFun n = gamma0EllipticThree n :=
  (rfl)

private theorem cuspsFun_apply (n : ℕ) : cuspsFun n = gamma0Cusps n := (rfl)

private theorem isMultiplicative_ellipticTwoFun : ellipticTwoFun.IsMultiplicative :=
  ⟨gamma0EllipticTwo_one, fun h ↦ gamma0EllipticTwo_mul h⟩

private theorem isMultiplicative_ellipticThreeFun : ellipticThreeFun.IsMultiplicative :=
  ⟨gamma0EllipticThree_one, fun h ↦ gamma0EllipticThree_mul h⟩

private theorem isMultiplicative_cuspsFun : cuspsFun.IsMultiplicative :=
  ⟨gamma0Cusps_one, fun h ↦ gamma0Cusps_mul h⟩

/-! ### The five convolutions with `μ * μ` -/

/-- The index term: `(μ * μ) * ψ` is `N ↦ N s(N)`, for `ψ` the Dedekind function. -/
private theorem moebius_mul_moebius_mul_dedekindPsi :
    ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) *
        (dedekindPsi : ArithmeticFunction ℚ) =
      ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℚ).pmul
        (martinCoord 0) := by
  have hv {p : ℕ} (hp : p.Prime) (j : ℕ) :
      (dedekindPsi : ArithmeticFunction ℚ) (p ^ (j + 1)) = (p : ℚ) ^ j * (p + 1) := by
    rw [intCoe_apply, dedekindPsi_apply_prime_pow hp j.succ_ne_zero, Nat.succ_sub_one]
    simp
  have hg {p : ℕ} (hp : p.Prime) (k : ℕ) :
      (((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℚ).pmul
        (martinCoord 0)) (p ^ k) = (p : ℚ) ^ k * martinLocalTerms p k 0 := by
    rw [pmul_apply, natCoe_apply, id_apply, martinCoord_prime_pow 0 hp, Nat.cast_pow]
  have hp0 {p : ℕ} (hp : p.Prime) : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine isMultiplicative_dedekindPsi.intCast.intCoe_moebius_mul_moebius_mul_eq
    (isMultiplicative_id.natCast.pmul (isMultiplicative_martinCoord 0)) (fun p hp ↦ ?_)
    fun p k hp ↦ ?_
  · have h := hv hp 0
    rw [zero_add, pow_one, pow_zero, one_mul] at h
    rw [h, ← pow_one p, hg hp, martinLocalTerms_of_prime hp one_ne_zero]
    simp only [Matrix.cons_val_zero, ↓reduceIte, pow_one]
    field_simp [hp0 hp]
    ring
  · rw [hv hp, hv hp, hg hp, martinLocalTerms_of_prime hp (by omega)]
    rcases k with _ | k
    · simp only [Matrix.cons_val_zero, pow_zero, isMultiplicative_dedekindPsi.intCast.map_one]
      norm_num
      field_simp [hp0 hp]
      ring
    · rw [hv hp]
      have h1 : k + 1 + 2 ≠ 1 := by omega
      have h2 : k + 1 + 2 ≠ 2 := by omega
      simp only [Matrix.cons_val_zero, h1, h2, ↓reduceIte]
      field_simp [hp0 hp]
      ring

/-- The cusp term: `(μ * μ) * ε∞` is Martin's coordinate `v∞`. -/
private theorem moebius_mul_moebius_mul_cuspsFun :
    ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) * cuspsFun = martinCoord 1 := by
  have hodd {p : ℕ} (hp : p.Prime) (m : ℕ) : cuspsFun (p ^ (2 * m + 1)) = 2 * (p : ℚ) ^ m :=
    gamma0Cusps_prime_pow_two_mul_add_one hp m
  have heven {p : ℕ} (hp : p.Prime) (m : ℕ) : cuspsFun (p ^ (2 * m + 2)) = (p : ℚ) ^ m * (p + 1) :=
    gamma0Cusps_prime_pow_two_mul_add_two hp m
  refine isMultiplicative_cuspsFun.intCoe_moebius_mul_moebius_mul_eq
    (isMultiplicative_martinCoord 1) (fun p hp ↦ ?_) fun p k hp ↦ ?_
  · have h := hodd hp 0
    rw [mul_zero, zero_add, pow_one, pow_zero, mul_one] at h
    rw [h, ← pow_one p, martinCoord_prime_pow 1 hp, martinLocalTerms_of_prime hp one_ne_zero]
    simp
  rw [martinCoord_prime_pow 1 hp, martinLocalTerms_of_prime hp (by omega)]
  simp only [Matrix.cons_val]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [heven hp, hodd hp]
    rcases m with _ | m
    · simp only [mul_zero, zero_add, pow_zero, isMultiplicative_cuspsFun.map_one]
      norm_num
      ring
    · rw [show 2 * (m + 1) = 2 * m + 2 by ring, heven hp]
      have h1 : (2 * m + 2 + 2) % 2 ≠ 1 := by omega
      have h2 : 2 * m + 2 + 2 ≠ 2 := by omega
      have h3 : (2 * m + 2 + 2) / 2 - 2 = m := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      ring
  · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      hodd hp, heven hp, hodd hp]
    have h1 : (2 * (m + 1) + 1) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte]
    ring

/-- The second-difference computation shared by the two elliptic terms. For a prime `q` and a
modulus `r`, let `f` be multiplicative with `f(p ^ k) = 1 + c(p)` for `k ≠ 0`, except that
`f(q ^ k) = 0` for `k ≥ 2`, where `c(q) = 0` and otherwise `c(p)` is `1` or `-1` according as
`p % r = 1` or not. Then `(μ * μ) * f` is the multiplicative `g` whose prime-power values have the
shape of Martin's `v₂` (`q = 2`, `r = 4`) and `v₃` (`q = 3`, `r = 3`). -/
private theorem moebius_mul_moebius_mul_eq_of_elliptic {f g : ArithmeticFunction ℚ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) (q r : ℕ)
    (hfv : ∀ p k, p.Prime → k ≠ 0 → f (p ^ k) = if p = q ∧ 2 ≤ k then 0 else
      1 + if p = q then 0 else if p % r = 1 then 1 else -1)
    (hgv : ∀ p k, p.Prime → k ≠ 0 → g (p ^ k) = if p = q then
      (if k = 1 ∨ k = 2 then -1 else if k = 3 then 1 else 0)
      else if p % r = 1 then (if k = 2 then -1 else 0)
      else (if k = 1 then -2 else if k = 2 then 1 else 0)) :
    ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) * f = g := by
  refine hf.intCoe_moebius_mul_moebius_mul_eq hg (fun p hp ↦ ?_) fun p k hp ↦ ?_
  · have h1 := hfv p 1 hp one_ne_zero
    have h2 := hgv p 1 hp one_ne_zero
    rw [pow_one] at h1 h2
    rw [h1, h2]
    split_ifs <;> first | omega | norm_num
  · rw [hfv p (k + 2) hp (by omega), hfv p (k + 1) hp (by omega), hgv p (k + 2) hp (by omega)]
    rcases k with _ | k
    · rw [pow_zero, hf.map_one]
      split_ifs <;> first | contradiction | omega | norm_num
    · rw [hfv p (k + 1) hp (by omega)]
      split_ifs <;> first | omega | norm_num

/-- The order-two elliptic term: `(μ * μ) * ε₂` is Martin's coordinate `v₂`. -/
private theorem moebius_mul_moebius_mul_ellipticTwoFun :
    ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) * ellipticTwoFun = martinCoord 2 := by
  refine moebius_mul_moebius_mul_eq_of_elliptic isMultiplicative_ellipticTwoFun
    (isMultiplicative_martinCoord 2) 2 4 (fun p k hp hk ↦ ?_) fun p k hp hk ↦ ?_
  · rw [ellipticTwoFun_apply, gamma0EllipticTwo_prime_pow hp hk, ZMod.χ₄_nat_eq_if_mod_four]
    simp only [← Nat.even_iff, hp.even_iff, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg]
  · rw [martinCoord_prime_pow 2 hp, martinLocalTerms_of_prime hp hk]
    rfl

/-- The order-three elliptic term: `(μ * μ) * ε₃` is Martin's coordinate `v₃`. -/
private theorem moebius_mul_moebius_mul_ellipticThreeFun :
    ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) * ellipticThreeFun =
      martinCoord 3 := by
  -- the Legendre symbol `(p | 3)` at a prime `p`
  have hleg {p : ℕ} (hp : p.Prime) :
      (legendreSym 3 p : ℚ) = if p = 3 then 0 else if p % 3 = 1 then 1 else -1 := by
    rw [legendreSym.mod, show (p : ℤ) % ((3 : ℕ) : ℤ) = ((p % 3 : ℕ) : ℤ) by push_cast; rfl]
    by_cases h3 : p = 3
    · subst h3
      simp
    have h0 : p % 3 ≠ 0 := fun h ↦ h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.dvd_of_mod_eq_zero h)).symm
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · simp [h, h3]
    · have h2 : legendreSym 3 2 = -1 := by decide
      simp [h, h3, h2]
  refine moebius_mul_moebius_mul_eq_of_elliptic isMultiplicative_ellipticThreeFun
    (isMultiplicative_martinCoord 3) 3 3 (fun p k hp hk ↦ ?_) fun p k hp hk ↦ ?_
  · rw [ellipticThreeFun_apply, gamma0EllipticThree_prime_pow hp hk, hleg hp]
  · rw [martinCoord_prime_pow 3 hp, martinLocalTerms_of_prime hp hk]
    rfl

/-! ### Martin's formula and Martin's bound -/

variable (N)

/-- **Martin's formula for the weight-two newspace dimension**: for `N ≠ 0`, the dimension
`g⁺(N)` of the trivial-nebentypus weight-two newspace on `Γ₀(N)` is Martin's arithmetic
expression `N S / 12 - I / 2 - A / 4 - B / 3 + M` (Martin, Theorem 1 at `k = 2`). -/
theorem newDimension_eq_martinValue : (newDimension N : ℚ) = martinValue N := by
  have hN : N ≠ 0 := NeZero.ne N
  have hconv (f : ArithmeticFunction ℚ) :
      (((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) * f) N =
        ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * f M := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
      (fun a b ↦ ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) a * f b)]
    simp only [intCoe_apply]
  -- the genus of `X₀(M)` as a combination of the five multiplicative functions
  have hgenus : ∀ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0Genus M =
      ((μ * μ) (N / M) : ℚ) * (ζ : ArithmeticFunction ℚ) M +
        ((μ * μ) (N / M) : ℚ) * (dedekindPsi : ArithmeticFunction ℚ) M / 12 -
        ((μ * μ) (N / M) : ℚ) * ellipticTwoFun M / 4 -
        ((μ * μ) (N / M) : ℚ) * ellipticThreeFun M / 3 -
        ((μ * μ) (N / M) : ℚ) * cuspsFun M / 2 := fun M hM ↦ by
    have hM0 : M ≠ 0 := (Nat.pos_of_mem_divisors hM).ne'
    rw [gamma0Genus_def, natCoe_apply, zeta_apply_ne hM0, intCoe_apply, dedekindPsi_eq_prod hM0,
      ellipticTwoFun_apply, ellipticThreeFun_apply, cuspsFun_apply]
    push_cast
    ring
  have e1 : ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * (ζ : ArithmeticFunction ℚ) M =
      martinTerms N 4 := by
    rw [← hconv, intCoe_mul, mul_assoc, coe_moebius_mul_coe_zeta, mul_one, intCoe_apply,
      martinTerms_apply_four hN]
  have e2 : ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * (dedekindPsi : ArithmeticFunction ℚ) M =
      N * martinTerms N 0 := by
    rw [← hconv, moebius_mul_moebius_mul_dedekindPsi, pmul_apply, natCoe_apply, id_apply,
      martinCoord_apply _ hN]
  have e3 : ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * ellipticTwoFun M = martinTerms N 2 := by
    rw [← hconv, moebius_mul_moebius_mul_ellipticTwoFun, martinCoord_apply _ hN]
  have e4 : ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * ellipticThreeFun M = martinTerms N 3 := by
    rw [← hconv, moebius_mul_moebius_mul_ellipticThreeFun, martinCoord_apply _ hN]
  have e5 : ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * cuspsFun M = martinTerms N 1 := by
    rw [← hconv, moebius_mul_moebius_mul_cuspsFun, martinCoord_apply _ hN]
  rw [newDimension_eq_sum_gamma0Genus, sum_congr rfl hgenus, sum_sub_distrib, sum_sub_distrib,
    sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, ← sum_div, e1, e2, e3, e4,
    e5, martinValue_of_ne_zero hN]
  ring

/-- **Martin's bound on the weight-two newspace**: `12 g⁺(N) ≤ N + 1` (Martin, Theorem 2). -/
theorem twelve_mul_newDimension_le : 12 * newDimension N ≤ N + 1 := by
  have h := twelve_mul_martinValue_le N
  rw [← newDimension_eq_martinValue] at h
  exact_mod_cast h

/-- **The equality case of Martin's bound**: `12 g⁺(N) = N + 1` exactly when `N = 35` or `N` is
a prime congruent to `11` modulo `12` (Martin, Theorem 2). -/
theorem twelve_mul_newDimension_eq_add_one_iff :
    12 * newDimension N = N + 1 ↔ N = 35 ∨ (N.Prime ∧ N % 12 = 11) := by
  rw [← twelve_mul_martinValue_eq_add_one_iff, ← newDimension_eq_martinValue]
  exact_mod_cast Iff.rfl

/-! At level `35` the bound is attained, with `g⁺(35) = 3`, and at level `30` it is not, with
`g⁺(30) = 1`. -/

example : newDimension 35 = 3 := by
  exact_mod_cast (newDimension_eq_martinValue 35).trans martinValue_thirtyFive

example : newDimension 30 = 1 := by
  exact_mod_cast (newDimension_eq_martinValue 30).trans martinValue_thirty

end TauCeti
