/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Exact

/-!
# Digits and exactness of completed polynomial modules: checks

Over `ℤ` and for the single order `1`, the powers of `Φ₁ = q - 1` form a monic cofinal chain of
cyclotomic indices, with one digit in every block. The digits of a vector are the coefficients of
its expansion in powers of `q - 1`:

* the constant vector `7` has the digits `7, 0, 0, …`;
* the degree-one vector `q = 1 + (q - 1)` has the digits `1, 1, 0, 0, …`;
* the degree-two vector `q² = 1 + 2(q - 1) + (q - 1)²` has the digits `1, 2, 1, 0, 0, …`.

For every set `S` of orders, the exact sequence `ℤ → ℤ → ℤ/2ℤ`, whose first map is multiplication by
`2`, stays exact after completion: reduction modulo `2` is surjective on completions, and its kernel
consists of the multiples of `2`. The inclusion `ℤ → ℚ` stays injective.
-/

public section

open Polynomial PolynomialModule TauCeti.PolyFamilyLimitModule

namespace TauCeti.Examples

/-- The powers of `q - 1` are a monic cofinal chain of cyclotomic indices for the order `1`. -/
theorem isMonicCofinalChain_X_sub_one_pow :
    IsMonicCofinalChain (fun f : cycloIndex ℤ {1} ↦ (f : ℤ[X])) fun n ↦ (X - 1) ^ n := by
  rw [← cyclotomic_one]
  exact isMonicCofinalChain_of_mem_cycloIndex
    (fun n ↦ cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) n) (pow_zero _)
    (fun n ↦ pow_dvd_pow _ n.le_succ)
    fun f hf ↦ by simpa using exists_dvd_prod_cyclotomic_pow (s := {1}) (by simpa using hf)

/-- Every block along the powers of `q - 1` has one digit. -/
private theorem natDegree_X_sub_one_pow_sub (n : ℕ) :
    ((X - 1 : ℤ[X]) ^ (n + 1)).natDegree - ((X - 1 : ℤ[X]) ^ n).natDegree = 1 := by
  rw [← C_1, (monic_X_sub_C (1 : ℤ)).natDegree_pow, (monic_X_sub_C (1 : ℤ)).natDegree_pow,
    natDegree_X_sub_C, mul_one, mul_one, Nat.add_sub_cancel_left]

private theorem sum_fin_eq_of_eq_one {d : ℕ} (hd : d = 1) (a : ℤ) :
    ∑ k : Fin d, single ℤ (k : ℕ) a = single ℤ 0 a := by
  subst hd
  simp

/-- If `v = a 0 + a 1 (q - 1) + a 2 (q - 1)²`, then the digits of `v` are `a 0, a 1, a 2, 0, …`. -/
private theorem digits_eq {v : PolynomialModule ℤ ℤ} {a : ℕ → ℤ} (ha : ∀ n, 3 ≤ n → a n = 0)
    (hv : equivPolynomialSelf v = C (a 0) + C (a 1) * (X - 1) + C (a 2) * (X - 1) ^ 2) :
    digitsEquiv ℤ isMonicCofinalChain_X_sub_one_pow (of _ _ v) = fun n _ ↦ a n := by
  rw [← LinearEquiv.eq_symm_apply, digitsEquiv_symm_of_forall_eq_zero _ (n := 3)
    fun n hn ↦ funext fun _ ↦ ha n hn]
  refine congrArg _ (equivPolynomialSelf.injective ?_)
  simp only [sum_fin_eq_of_eq_one (natDegree_X_sub_one_pow_sub _), hv, Finset.sum_range_succ,
    Finset.sum_range_zero, map_add, _root_.map_smul, map_zero, equivPolynomialSelf_apply_eq,
    equivPolynomial_single, monomial_zero_left, smul_eq_mul]
  ring

/-- The constant vector `7` has the digits `7, 0, 0, …`. -/
example : digitsEquiv ℤ isMonicCofinalChain_X_sub_one_pow (of _ _ (single ℤ 0 7)) =
    fun n _ ↦ if n = 0 then 7 else 0 :=
  digits_eq (a := fun n ↦ if n = 0 then 7 else 0) (fun n hn ↦ ite_eq_right (by lia)) (by simp)

/-- The degree-one vector `q` has the digits `1, 1, 0, 0, …`. -/
example : digitsEquiv ℤ isMonicCofinalChain_X_sub_one_pow (of _ _ (single ℤ 1 1)) =
    fun n _ ↦ if n < 2 then 1 else 0 :=
  digits_eq (a := fun n ↦ if n < 2 then 1 else 0) (fun n hn ↦ ite_eq_right (by lia))
    (by simp [monomial_one_one_eq_X])

/-- The degree-two vector `q²` has the binomial digits `1, 2, 1, 0, 0, …`. -/
example : digitsEquiv ℤ isMonicCofinalChain_X_sub_one_pow (of _ _ (single ℤ 2 1)) =
    fun n _ ↦ ((2).choose n : ℤ) :=
  digits_eq (a := fun n ↦ ((2).choose n : ℤ))
    (fun n hn ↦ by simp [Nat.choose_eq_zero_of_lt hn])
    (by
      simp only [equivPolynomialSelf_apply_eq, equivPolynomial_single, monomial_one_right_eq_X_pow,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
        map_one, map_ofNat]
      ring)

/-- Reduction modulo `2` is surjective on completions. -/
example (S : Set ℕ) : Function.Surjective
    (CycloCompletionModule.map (S := S) (Algebra.linearMap ℤ (ZMod 2))) :=
  CycloCompletionModule.map_surjective (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 2)))

/-- The kernel of reduction modulo `2` on completions consists of the multiples of `2`. -/
example (S : Set ℕ) (x : CycloCompletionModule ℤ S ℤ) :
    CycloCompletionModule.map (Algebra.linearMap ℤ (ZMod 2)) x = 0 ↔ ∃ y, (2 : ℤ) • y = x := by
  have hex : Function.Exact ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)
      (Algebra.linearMap ℤ (ZMod 2)) := fun a ↦ by
    simpa [Dvd.dvd, eq_comm] using ZMod.intCast_zmod_eq_zero_iff_dvd a 2
  have h2 (y : CycloCompletionModule ℤ S ℤ) :
      CycloCompletionModule.map ((2 : ℤ) • LinearMap.id) y = (2 : ℤ) • y := by
    refine (digitsEquiv ℤ (isMonicCofinalChain_cycloChain ℤ S)).injective ?_
    ext n k
    rw [CycloCompletionModule.map_def, digitsEquiv_map]
    simp
  simpa only [Set.mem_range, h2] using CycloCompletionModule.map_exact hex x

/-- The inclusion `ℤ → ℚ` stays injective on completions. -/
example (S : Set ℕ) : Function.Injective
    (CycloCompletionModule.map (S := S) (Algebra.linearMap ℤ ℚ)) :=
  CycloCompletionModule.map_injective Int.cast_injective

end TauCeti.Examples
