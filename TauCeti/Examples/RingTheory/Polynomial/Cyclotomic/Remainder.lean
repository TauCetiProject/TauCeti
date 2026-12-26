/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.XPow.SubOne
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Remainder
import TauCeti.Examples.RingTheory.Polynomial.Resultant.Remainder

/-!
# Examples: the simultaneous remainder map

At order three, the simultaneous remainder map `E_3` sends `q`, `q ^ 2` and `1 - q` to `z_3`,
`-1 - z_3` and `1 - z_3`. Over `ℤ` the factors `q - 1` and `q + 1` of `q ^ 2 - 1` generate an
ideal containing `2`. They are not coprime (`TauCeti.Examples.not_isCoprime_cyclotomic_one_two`),
but a common multiple of them is still a multiple of `q ^ 2 - 1`, and `E_2` is injective but not
surjective. Over `ℚ`, `E_2` is bijective. Over `ZMod 4`, where `2` is a zero divisor, `E_2` is not
injective. For `N ≥ 1`, `E_N` is injective over every ring that is torsion-free as a `ℤ`-module
and bijective over every `ℚ`-algebra.

The rows of the remainder matrix of `E_N` are `(1, 0)` at `N = 1`, `(1, 0), (2, 0)` at `N = 2`
and `(1, 0), (3, 0), (3, 1)` at `N = 3`, and the matrices are `[1]`, `[[1, 1], [1, -1]]` and
`[[1, 1, 1], [1, 0, -1], [0, 1, -1]]`. Its absolute determinant `D_2(N)` is
`1, 2, 3, 8, 5, 72, 7, 128` for `N = 1, …, 8`.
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
    (IsRegular.of_ne_zero (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)).left (dvd_of_eq e) fun i _ ↦ ?_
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
  rw [simultaneousRemainder_mk, ite_eq_left (by simp), ← map_one (AdjoinRoot.mk _),
    AdjoinRoot.mk_eq_mk] at h1
  rw [simultaneousRemainder_mk, ite_eq_right (by simp), AdjoinRoot.mk_eq_zero] at h2
  simp only [PNat.val_ofNat, cyclotomic_one, cyclotomic_two] at h1 h2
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

/-- At order one the remainder matrix has the single row `(1, 0)`. -/
theorem listRemainderLabels_divisors_one :
    listRemainderLabels Nat.totient (Nat.divisors 1).sort = [(1, 0)] := by
  rw [Nat.divisors_one, Finset.sort_singleton]
  simp

/-- At order two the rows of the remainder matrix are `(1, 0)` and `(2, 0)`. -/
theorem listRemainderLabels_divisors_two :
    listRemainderLabels Nat.totient (Nat.divisors 2).sort = [(1, 0), (2, 0)] := by
  rw [Nat.prime_two.divisors]
  simp [Finset.sort_insert]

/-- At order three the rows of the remainder matrix are `(1, 0)`, `(3, 0)` and `(3, 1)`. -/
theorem listRemainderLabels_divisors_three :
    listRemainderLabels Nat.totient (Nat.divisors 3).sort = [(1, 0), (3, 0), (3, 1)] := by
  rw [Nat.prime_three.divisors]
  simp [Finset.sort_insert, Nat.totient_prime Nat.prime_three, List.range_succ]

/-- The remainder matrix of `E_1` is `[1]`. -/
theorem simultaneousRemainderMatrix_one : simultaneousRemainderMatrix ℤ 1 = !![1] := by
  refine Eq.trans ?_ remainderMatrix_one_X_sub_one
  ext r k
  fin_cases r
  rw [simultaneousRemainderMatrix_apply (m := 1) (j := 0)
    (by rw [listRemainderLabels_divisors_one]; rfl), cyclotomic_one]
  exact (remainderMatrix_natAdd (1 : ℤ[X]) (X - 1) (0 : Fin 1) k).symm

/-- The remainder matrix of `E_2` has rows `[1, 1]` and `[1, -1]`. -/
theorem simultaneousRemainderMatrix_two :
    simultaneousRemainderMatrix ℤ 2 = !![1, 1; 1, -1] := by
  refine Eq.trans ?_ remainderMatrix_X_sub_one_X_add_one
  ext r k
  fin_cases r
  · rw [simultaneousRemainderMatrix_apply (m := 1) (j := 0)
      (by rw [listRemainderLabels_divisors_two]; rfl), cyclotomic_one]
    exact (remainderMatrix_castAdd (n := 1) (X - 1 : ℤ[X]) (X + 1) (0 : Fin 1) k).symm
  · rw [simultaneousRemainderMatrix_apply (m := 2) (j := 0)
      (by rw [listRemainderLabels_divisors_two]; rfl), cyclotomic_two]
    exact (remainderMatrix_natAdd (X - 1 : ℤ[X]) (X + 1) (0 : Fin 1) k).symm

/-- The remainder matrix of `E_3` has rows `[1, 1, 1]`, `[1, 0, -1]` and `[0, 1, -1]`. -/
theorem simultaneousRemainderMatrix_three :
    simultaneousRemainderMatrix ℤ 3 = !![1, 1, 1; 1, 0, -1; 0, 1, -1] := by
  refine Eq.trans ?_ remainderMatrix_X_sub_one_X_sq_add_X_add_one
  have h3 : cyclotomic 3 ℤ = X ^ 2 + X + 1 := by simp [cyclotomic_three]
  ext r k
  fin_cases r
  · rw [simultaneousRemainderMatrix_apply (m := 1) (j := 0)
      (by rw [listRemainderLabels_divisors_three]; rfl), cyclotomic_one]
    exact (remainderMatrix_castAdd (n := 2) (X - 1 : ℤ[X]) (X ^ 2 + X + 1) (0 : Fin 1) k).symm
  · rw [simultaneousRemainderMatrix_apply (m := 3) (j := 0)
      (by rw [listRemainderLabels_divisors_three]; rfl), h3]
    exact (remainderMatrix_natAdd (X - 1 : ℤ[X]) (X ^ 2 + X + 1) (0 : Fin 2) k).symm
  · rw [simultaneousRemainderMatrix_apply (m := 3) (j := 1)
      (by rw [listRemainderLabels_divisors_three]; rfl), h3]
    exact (remainderMatrix_natAdd (X - 1 : ℤ[X]) (X ^ 2 + X + 1) (1 : Fin 2) k).symm

/-- The second determinant factor `D_2(N) = |det E_N|` for `N = 1, …, 8` is
`1, 2, 3, 8, 5, 72, 7, 128`. -/
example : (List.range 8).map (fun n ↦ (simultaneousRemainderMatrix ℤ (n + 1)).det.natAbs) =
    [1, 2, 3, 8, 5, 72, 7, 128] := by
  simp only [natAbs_det_simultaneousRemainderMatrix, cycloAdjIndex_def]
  decide +kernel

end TauCeti.Examples
