/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.XPow.SubOne
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Remainder

/-!
# Examples: the simultaneous remainder map

At order three, the simultaneous remainder map `E_3` sends `q`, `q ^ 2` and `1 - q` to `z_3`,
`-1 - z_3` and `1 - z_3`. Over `ℤ` the factors `q - 1` and `q + 1` of `q ^ 2 - 1` generate an
ideal containing `2`. They are not coprime (`TauCeti.Examples.not_isCoprime_cyclotomic_one_two`),
but a common multiple of them is still a multiple of `q ^ 2 - 1`, and `E_2` is injective but not
surjective. Over `ℚ`, `E_2` is bijective. Over `ZMod 4`, where `2` is a zero divisor, `E_2` is not
injective. For `N ≥ 1`, `E_N` is injective over every ring that is torsion-free as a `ℤ`-module
and bijective over every `ℚ`-algebra.
-/

public section

open Polynomial TauCeti

namespace TauCeti.Examples

/-- Over `ℤ`, the ideal `(q - 1, q + 1)` contains `2`, as `(q - 1) (q + 1) = q ^ 2 - 1`. -/
example : C (2 : ℤ) ∈ Ideal.span {(X - 1 : ℤ[X]), X + 1} := by
  simpa using C_natCast_mem_span_pair_of_mul_dvd_X_pow_sub_one (R := ℤ) (N := 2)
    (f := X - 1) (g := X + 1) ⟨1, by ring⟩

/-- Over `ℤ`, a common multiple of `q - 1` and `q + 1` is a multiple of `q ^ 2 - 1`, although
`q - 1` and `q + 1` are not coprime. -/
example (x : ℤ[X]) (h1 : X - 1 ∣ x) (h2 : X + 1 ∣ x) : X ^ 2 - 1 ∣ x := by
  have e : ∏ i, ![X - C 1, X + C 1] i = (X ^ 2 - 1 : ℤ[X]) := by
    simp [Fin.prod_univ_two]
    ring
  rw [← e]
  refine prod_dvd_of_prod_dvd_X_pow_sub_one (N := 2)
    (IsRegular.of_ne_zero (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)).left
    (fun i _ ↦ by fin_cases i; exacts [monic_X_sub_C 1, monic_X_add_C 1]) (dvd_of_eq e)
    fun i _ ↦ ?_
  fin_cases i <;> simpa

/-- At order three, `E_3` sends `q` to `z_3`. -/
example : simultaneousRemainder ℤ 3 (AdjoinRoot.root _) ⟨3, by norm_num⟩ = AdjoinRoot.root _ :=
  simultaneousRemainder_root _

/-- At order three, `E_3` sends `q ^ 2` to `-1 - z_3`, as `Φ_3 = q ^ 2 + q + 1`. -/
example : simultaneousRemainder ℤ 3 (AdjoinRoot.root _ ^ 2) ⟨3, by norm_num⟩ =
    -1 - AdjoinRoot.root _ := by
  rw [map_pow, Pi.pow_apply, simultaneousRemainder_root, ← AdjoinRoot.mk_X, ← map_pow,
    ← map_one (AdjoinRoot.mk _), ← map_neg, ← map_sub, AdjoinRoot.mk_eq_mk]
  simp only [PNat.val_ofNat]
  rw [cyclotomic_prime ℤ 3]
  exact ⟨1, by simp [Finset.sum_range_succ]; ring⟩

/-- At order three, `E_3` sends `1 - q` to `1 - z_3`. -/
example : simultaneousRemainder ℤ 3 (1 - AdjoinRoot.root _) ⟨3, by norm_num⟩ =
    1 - AdjoinRoot.root _ := by
  simp

/-- Over `ℤ`, `E_2` is injective, as `2` is not a zero divisor. -/
example : Function.Injective (simultaneousRemainder ℤ 2) :=
  simultaneousRemainder_injective (IsRegular.of_ne_zero (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)).left

/-- Over `ℤ`, `E_2` is not surjective: no class has remainder `1` modulo `Φ_1 = q - 1` and `0`
modulo `Φ_2 = q + 1`, as `g(1) - g(-1)` is even for every `g ∈ ℤ[q]`. -/
example : ¬Function.Surjective (simultaneousRemainder ℤ 2) := by
  intro h
  obtain ⟨y, hy⟩ := h fun m ↦ if (m : ℕ) = 1 then 1 else 0
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  have h1 := congr_fun hy ⟨1, by norm_num⟩
  have h2 := congr_fun hy ⟨2, by norm_num⟩
  rw [simultaneousRemainder_mk] at h1 h2
  change AdjoinRoot.mk (cyclotomic 1 ℤ) g = 1 at h1
  change AdjoinRoot.mk (cyclotomic 2 ℤ) g = 0 at h2
  rw [← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk, cyclotomic_one] at h1
  rw [AdjoinRoot.mk_eq_zero, cyclotomic_two] at h2
  have e1 := eval_dvd (x := (1 : ℤ)) h1
  have e2 := eval_dvd (x := (-1 : ℤ)) h2
  simp only [eval_sub, eval_add, eval_X, eval_one, sub_self, neg_add_cancel, zero_dvd_iff,
    sub_eq_zero] at e1 e2
  have h := sub_dvd_eval_sub (1 : ℤ) (-1) g
  rw [e1, e2] at h
  norm_num at h

/-- Over `ℚ`, `E_2` is bijective. -/
example : Function.Bijective (simultaneousRemainder ℚ 2) :=
  simultaneousRemainder_bijective (by norm_num)

/-- Over `ZMod 4`, where `2` is a zero divisor, `E_2` is not injective: the class of `2 q + 2` is
nonzero, while `2 q + 2 = 2 (q + 1) = 2 (q - 1) + 4` vanishes modulo `Φ_1 = q - 1` and
`Φ_2 = q + 1`. -/
example : ¬Function.Injective (simultaneousRemainder (ZMod 4) 2) := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  have h4 : (4 : (ZMod 4)[X]) = 0 := by simpa using CharP.cast_eq_zero (ZMod 4)[X] 4
  intro h
  have hne : AdjoinRoot.mk (X ^ 2 - 1 : (ZMod 4)[X]) (2 * X + 2) ≠ 0 := by
    rw [Ne, AdjoinRoot.mk_eq_zero]
    refine (monic_X_pow_sub_one two_ne_zero).not_dvd_of_natDegree_lt (fun h0 ↦ ?_) ?_
    · have h2 := congr_arg (fun p : (ZMod 4)[X] ↦ p.coeff 0) h0
      simp only [coeff_add, coeff_ofNat_mul, coeff_X_zero, mul_zero, zero_add,
        coeff_ofNat_zero, coeff_zero] at h2
      exact absurd h2 (by decide)
    · have hle : (2 * X + 2 : (ZMod 4)[X]).natDegree ≤ 1 := by compute_degree
      rw [← C_1, natDegree_X_pow_sub_C]
      omega
  refine hne (h ?_)
  funext m
  rw [simultaneousRemainder_mk, map_zero, Pi.zero_apply, AdjoinRoot.mk_eq_zero]
  have hm : ((m : ℕ+) : ℕ) = 1 ∨ ((m : ℕ+) : ℕ) = 2 := by
    have := Nat.le_of_dvd two_pos m.property
    have := (m : ℕ+).pos
    omega
  rcases hm with hm | hm <;> rw [hm]
  · exact ⟨2, by rw [cyclotomic_one]; linear_combination h4⟩
  · exact ⟨2, by rw [cyclotomic_two]; ring⟩

/-- For `N ≥ 1`, `E_N` is injective over every ring that is torsion-free as a `ℤ`-module. -/
example {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R] (N : ℕ) [NeZero N] :
    Function.Injective (simultaneousRemainder R N) := by
  refine simultaneousRemainder_injective fun x y h ↦ ?_
  have := Module.IsTorsionFree.isSMulRegular (M := R)
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N) : (N : ℤ) ≠ 0))
  exact this (by simpa [zsmul_eq_mul] using h)

/-- For `N ≥ 1`, `E_N` is bijective over every `ℚ`-algebra. -/
example {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] :
    Function.Bijective (simultaneousRemainder R N) := by
  refine simultaneousRemainder_bijective ?_
  simpa using (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (NeZero.ne N) : (N : ℚ) ≠ 0)).map
    (algebraMap ℚ R)

end TauCeti.Examples
