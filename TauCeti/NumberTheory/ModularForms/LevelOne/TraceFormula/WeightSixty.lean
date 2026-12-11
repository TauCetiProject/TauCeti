/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.EichlerSelberg

import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.NumberTheory.HurwitzClassNumber
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# The characteristic polynomial of `T₂` on `S₆₀(SL(2, ℤ))`

The space `S₆₀(SL(2, ℤ))` has dimension `5` (`CuspForm.dimension_level_one`), and the Hecke
operator `T₂` on it has characteristic polynomial

    X⁵ + 449691864 X⁴ - 2209450184054433792 X³ - 736010060393513697870348288 X²
      + 810634763334812972416233648439689216 X + 263222216157060824115203098902237248565018624.

This file computes it from the Eichler–Selberg trace formula
`TauCeti.trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min`, without a basis of the space.

* The trace formula gives the traces of `T₂`, `T₄`, `T₈`, `T₁₆` and `T₃₂`. Its class-number sides
  need the Hurwitz class numbers `H(4n - t²)` for `t² ≤ 4n`; the nineteen of them not in
  `TauCeti.NumberTheory.HurwitzClassNumber` are each evaluated by the kernel. The Dickson values
  `P₆₀(t, n) = E₅₈(t, n)` are evaluated in the integers by running the recurrence
  `E_{j+2} = t E_{j+1} - n E_j`, which the kernel does in linear time.
* `T_{2^j} = E_j(T₂, 2⁵⁹)` (`TauCeti.heckeTCuspLevelOne_prime_pow_eq_aeval_dickson`) writes `T₂ʲ`
  for `j ≤ 5` as a combination of `T₁, T₂, …, T_{2^j}`, so the traces of the powers of `T₂` follow
  from the traces above and `dim S₆₀(SL(2, ℤ)) = 5`.
* Newton's identities (`LinearMap.mul_coeff_reverse_charpoly_eq_neg_sum`) turn the traces of
  `T₂, T₂², …, T₂⁵` into the coefficients of the characteristic polynomial.

## Main results

* `TauCeti.trace_heckeTCuspLevelOne_sixty_two`, `TauCeti.trace_heckeTCuspLevelOne_sixty_four`,
  `TauCeti.trace_heckeTCuspLevelOne_sixty_eight`, `TauCeti.trace_heckeTCuspLevelOne_sixty_sixteen`,
  `TauCeti.trace_heckeTCuspLevelOne_sixty_thirtyTwo`: the traces of `T₂`, `T₄`, `T₈`, `T₁₆` and
  `T₃₂` on `S₆₀(SL(2, ℤ))`.
* `TauCeti.charpoly_heckeTCuspLevelOne_sixty_two`: the characteristic polynomial of `T₂` on
  `S₆₀(SL(2, ℤ))` is the polynomial above.

## References

* D. Zagier, *The Eichler–Selberg trace formula on SL₂(ℤ)*, appendix to S. Lang,
  *Introduction to Modular Forms*, Springer, 1976.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Proposition 5.3.1.
-/

public section

open Module Polynomial
open scoped MatrixGroups

namespace TauCeti

/-! ### Hurwitz class numbers

The class numbers `H(4n - t²)` for `n ∈ {2, 4, 8, 16, 32}` and `t² ≤ 4n` that are not in
`TauCeti.NumberTheory.HurwitzClassNumber`, each a weighted count of reduced forms evaluated by the
kernel. -/

private theorem hurwitzClassNumber_23 : hurwitzClassNumber 23 = 3 := by decide +kernel
private theorem hurwitzClassNumber_28 : hurwitzClassNumber 28 = 2 := by decide +kernel
private theorem hurwitzClassNumber_31 : hurwitzClassNumber 31 = 3 := by decide +kernel
private theorem hurwitzClassNumber_32 : hurwitzClassNumber 32 = 3 := by decide +kernel
private theorem hurwitzClassNumber_39 : hurwitzClassNumber 39 = 4 := by decide +kernel
private theorem hurwitzClassNumber_47 : hurwitzClassNumber 47 = 5 := by decide +kernel
private theorem hurwitzClassNumber_48 : hurwitzClassNumber 48 = 10 / 3 := by decide +kernel
private theorem hurwitzClassNumber_55 : hurwitzClassNumber 55 = 4 := by decide +kernel
private theorem hurwitzClassNumber_60 : hurwitzClassNumber 60 = 4 := by decide +kernel
private theorem hurwitzClassNumber_63 : hurwitzClassNumber 63 = 5 := by decide +kernel
private theorem hurwitzClassNumber_64 : hurwitzClassNumber 64 = 7 / 2 := by decide +kernel
private theorem hurwitzClassNumber_79 : hurwitzClassNumber 79 = 5 := by decide +kernel
private theorem hurwitzClassNumber_92 : hurwitzClassNumber 92 = 6 := by decide +kernel
private theorem hurwitzClassNumber_103 : hurwitzClassNumber 103 = 5 := by decide +kernel
private theorem hurwitzClassNumber_112 : hurwitzClassNumber 112 = 4 := by decide +kernel
private theorem hurwitzClassNumber_119 : hurwitzClassNumber 119 = 10 := by decide +kernel
private theorem hurwitzClassNumber_124 : hurwitzClassNumber 124 = 6 := by decide +kernel
private theorem hurwitzClassNumber_127 : hurwitzClassNumber 127 = 5 := by decide +kernel
private theorem hurwitzClassNumber_128 : hurwitzClassNumber 128 = 7 := by decide +kernel

/-! ### The traces of `T₂`, `T₄`, `T₈`, `T₁₆` and `T₃₂` -/

/-- `m` steps of the recurrence `E_{j+2} = t E_{j+1} - a E_j` of the Dickson values
`E_j = (dickson 2 a j).eval t`, from the pair `(x, y) = (E_j, E_{j+1})` to `E_{j+m}`. It is tail
recursive, so the kernel evaluates it in linear time. (The Lucas sequence `TauCeti.lucasU` computes
the same values, but its definition is not exposed to the kernel outside its module.) -/
private def dicksonIter {R : Type*} [CommRing R] (a t : R) : ℕ → R → R → R
  | 0, x, _ => x
  | m + 1, x, y => dicksonIter a t m y (t * y - a * x)

private theorem dicksonIter_eval_dickson {R : Type*} [CommRing R] (a t : R) (m j : ℕ) :
    dicksonIter a t m ((dickson 2 a j).eval t) ((dickson 2 a (j + 1)).eval t) =
      (dickson 2 a (j + m)).eval t := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have h : t * (dickson 2 a (j + 1)).eval t - a * (dickson 2 a j).eval t =
        (dickson 2 a (j + 1 + 1)).eval t := by
      simp [dickson_add_two]
    rw [dicksonIter, h, ih, add_right_comm, add_assoc]

/-- The Dickson value `E_m(t, a)` at integers, as the integer computed by `dicksonIter`. -/
private theorem dickson_two_eval_intCast (a : ℕ) (t : ℤ) (m : ℕ) :
    (dickson 2 (a : ℂ) m).eval (t : ℂ) = ((dicksonIter (a : ℤ) t m 1 t : ℤ) : ℂ) := by
  have h := eval_intCast_map (Int.castRingHom ℂ) (dickson 2 (a : ℤ) m) t
  have h₀ := dicksonIter_eval_dickson (a : ℤ) t m 0
  norm_num [map_dickson] at h h₀
  rw [h, h₀]

/-- The integers `t` with `t² ≤ 4n` are those with `|t| ≤ s`, for `s = ⌊√(4n)⌋`. -/
private theorem filter_sq_le_eq_Icc {n s : ℕ} (hs : s ^ 2 ≤ 4 * n) (hs' : 4 * n < (s + 1) ^ 2) :
    (Finset.Icc (-4 * (n : ℤ)) (4 * n)).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)) =
      Finset.Icc (-(s : ℤ)) s := by
  have h₁ : (s : ℤ) ^ 2 ≤ 4 * n := by exact_mod_cast hs
  have h₂ : 4 * (n : ℤ) < (s + 1) ^ 2 := by exact_mod_cast hs'
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨-, ht⟩
    constructor <;> nlinarith [h₂]
  · rintro ⟨ht₁, ht₂⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [h₁]

/-- The trace formula in weight `60` as the image of a rational number that the kernel can
evaluate: the `t`-sum runs over `-s, …, s` for `s = ⌊√(4n)⌋`, and the Dickson values are computed
by `dicksonIter`. -/
private theorem trace_heckeTCuspLevelOne_sixty (n s : ℕ) [NeZero n] (hs : s ^ 2 ≤ 4 * n)
    (hs' : 4 * n < (s + 1) ^ 2) :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 n) =
      ((-(∑ i ∈ Finset.range (2 * s + 1),
          hurwitzClassNumber (4 * n - (-s + (i : ℤ)) ^ 2).toNat *
            (dicksonIter (n : ℤ) (-s + i) 58 1 (-s + i) : ℤ)) / 2 -
        (∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℚ) ^ 59) / 2 : ℚ) : ℂ) := by
  rw [trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min (w := 58) (by norm_num)
      (by decide) (by decide) n, filter_sq_le_eq_Icc hs hs', Int.Icc_eq_finset_map,
    Finset.sum_map, Nat.sum_divisorsAntidiagonal (fun a b ↦ ((min a b : ℕ) : ℂ) ^ (58 + 1)),
    show (s + 1 - -(s : ℤ)).toNat = 2 * s + 1 by omega]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    dickson_two_eval_intCast, Rat.cast_sub, Rat.cast_div, Rat.cast_neg, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Nat.reduceAdd]

/-- **The trace of `T₂` on `S₆₀(SL(2, ℤ))` is `-449691864`**, by the Eichler–Selberg trace
formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_two :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2) = -449691864 := by
  rw [trace_heckeTCuspLevelOne_sixty 2 2 (by norm_num) (by norm_num), ← Rat.cast_ofNat (α := ℂ),
    ← Rat.cast_neg, Rat.cast_inj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.reduceMul, Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reducePow,
    Int.reduceSub, Int.reduceToNat, hurwitzClassNumber_four, hurwitzClassNumber_seven,
    hurwitzClassNumber_eight]
  decide +kernel

/-- **The trace of `T₄` on `S₆₀(SL(2, ℤ))` is `1738819379139544640`**, by the Eichler–Selberg
trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_four :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 4) = 1738819379139544640 := by
  rw [trace_heckeTCuspLevelOne_sixty 4 4 (by norm_num) (by norm_num), ← Rat.cast_ofNat (α := ℂ),
    Rat.cast_inj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.reduceMul, Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reducePow,
    Int.reduceSub, Int.reduceToNat, hurwitzClassNumber_zero, hurwitzClassNumber_seven,
    hurwitzClassNumber_twelve, hurwitzClassNumber_fifteen, hurwitzClassNumber_sixteen]
  decide +kernel

/-- **The trace of `T₈` on `S₆₀(SL(2, ℤ))` is `-345163648945131266751137280`**, by the
Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_eight :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 8) = -345163648945131266751137280 := by
  rw [trace_heckeTCuspLevelOne_sixty 8 5 (by norm_num) (by norm_num), ← Rat.cast_ofNat (α := ℂ),
    ← Rat.cast_neg, Rat.cast_inj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.reduceMul, Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reducePow,
    Int.reduceSub, Int.reduceToNat, hurwitzClassNumber_seven, hurwitzClassNumber_sixteen,
    hurwitzClassNumber_23, hurwitzClassNumber_28, hurwitzClassNumber_31, hurwitzClassNumber_32]
  decide +kernel

/-- **The trace of `T₁₆` on `S₆₀(SL(2, ℤ))` is `694835480494500010980166187386081280`**, by the
Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_sixteen :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 16) = 694835480494500010980166187386081280 := by
  rw [trace_heckeTCuspLevelOne_sixty 16 8 (by norm_num) (by norm_num),
    ← Rat.cast_ofNat (α := ℂ), Rat.cast_inj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.reduceMul, Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reducePow,
    Int.reduceSub, Int.reduceToNat, hurwitzClassNumber_zero, hurwitzClassNumber_fifteen,
    hurwitzClassNumber_28, hurwitzClassNumber_39, hurwitzClassNumber_48, hurwitzClassNumber_55,
    hurwitzClassNumber_60, hurwitzClassNumber_63, hurwitzClassNumber_64]
  decide +kernel

/-- **The trace of `T₃₂` on `S₆₀(SL(2, ℤ))` is
`-1074522626525330530995966308544265757955293184`**, by the Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_thirtyTwo :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 32) =
      -1074522626525330530995966308544265757955293184 := by
  rw [trace_heckeTCuspLevelOne_sixty 32 11 (by norm_num) (by norm_num),
    ← Rat.cast_ofNat (α := ℂ), ← Rat.cast_neg, Rat.cast_inj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.reduceMul, Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reducePow,
    Int.reduceSub, Int.reduceToNat, hurwitzClassNumber_seven, hurwitzClassNumber_28,
    hurwitzClassNumber_47, hurwitzClassNumber_64, hurwitzClassNumber_79, hurwitzClassNumber_92,
    hurwitzClassNumber_103, hurwitzClassNumber_112, hurwitzClassNumber_119, hurwitzClassNumber_124,
    hurwitzClassNumber_127, hurwitzClassNumber_128]
  decide +kernel

/-! ### The characteristic polynomial of `T₂` -/

private theorem finrank_cuspForm_sixty : finrank ℂ (CuspForm 𝒮ℒ 60) = 5 := by
  simpa [Nat.ModEq] using CuspForm.dimension_level_one 60 (by decide)

/-- `X², …, X⁵` as combinations of the Dickson polynomials `E_j = dickson 2 e j`. -/
private theorem X_pow_eq_dickson {R : Type*} [CommRing R] (e : R) :
    (X : R[X]) ^ 2 = dickson 2 e 2 + C e ∧
      (X : R[X]) ^ 3 = dickson 2 e 3 + C (2 * e) * dickson 2 e 1 ∧
      (X : R[X]) ^ 4 = dickson 2 e 4 + C (3 * e) * dickson 2 e 2 + C (2 * e ^ 2) ∧
      (X : R[X]) ^ 5 =
        dickson 2 e 5 + C (4 * e) * dickson 2 e 3 + C (5 * e ^ 2) * dickson 2 e 1 := by
  simp only [dickson_add_two, zero_add, Nat.reduceAdd, dickson_one, dickson_zero, map_mul,
    map_pow, map_ofNat, Nat.cast_ofNat]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The traces of `T₂², …, T₂⁵` on `S₆₀(SL(2, ℤ))`, from those of `T₄, …, T₃₂` through
`T_{2^j} = E_j(T₂, 2⁵⁹)`. -/
private theorem trace_pow_heckeTCuspLevelOne_sixty_two :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 2) = 4621123140656662080 ∧
      LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 3) = -863623069397468870551340544 ∧
      LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 4) =
        7024988852212450664637136898288455680 ∧
      LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 5) =
        -2617594582362029773712841192024643647492685824 := by
  have hpow (P : ℂ[X]) (m : ℕ) (h : X ^ m = P) :
      heckeTCuspLevelOne 60 2 ^ m = aeval (heckeTCuspLevelOne 60 2) P := by
    rw [← h, map_pow, aeval_X]
  obtain ⟨h2, h3, h4, h5⟩ := X_pow_eq_dickson (((2 : ℕ) : ℂ) ^ ((60 : ℤ) - 1))
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [hpow _ _ h2, hpow _ _ h3, hpow _ _ h4, hpow _ _ h5, map_add, map_mul,
      ← heckeTCuspLevelOne_prime_pow_eq_aeval_dickson, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, smul_eq_mul, LinearMap.trace_one, finrank_cuspForm_sixty,
      Nat.reducePow, pow_one, trace_heckeTCuspLevelOne_sixty_two,
      trace_heckeTCuspLevelOne_sixty_four, trace_heckeTCuspLevelOne_sixty_eight,
      trace_heckeTCuspLevelOne_sixty_sixteen, trace_heckeTCuspLevelOne_sixty_thirtyTwo]
    norm_num

/-- **The characteristic polynomial of `T₂` on `S₆₀(SL(2, ℤ))`.**

The space is five-dimensional (`CuspForm.dimension_level_one`). Newton's identities
`r c_r = -(c_{r-1} p₁ + ⋯ + c₀ p_r)` (`LinearMap.mul_coeff_reverse_charpoly_eq_neg_sum`) give the
coefficients `c_r` of the reversed characteristic polynomial from the traces `p_j` of `T₂ʲ`, which
come from the trace formula through `T_{2^j} = E_j(T₂, 2⁵⁹)`. -/
@[simp]
theorem charpoly_heckeTCuspLevelOne_sixty_two :
    (heckeTCuspLevelOne 60 2).charpoly =
      X ^ 5 + C 449691864 * X ^ 4 - C 2209450184054433792 * X ^ 3 -
        C 736010060393513697870348288 * X ^ 2 + C 810634763334812972416233648439689216 * X +
        C 263222216157060824115203098902237248565018624 := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := trace_pow_heckeTCuspLevelOne_sixty_two
  have hp1 : LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 1) = -449691864 := by
    rw [pow_one, trace_heckeTCuspLevelOne_sixty_two]
  set T := heckeTCuspLevelOne 60 2
  have h1 := T.mul_coeff_reverse_charpoly_eq_neg_sum 1
  have h2 := T.mul_coeff_reverse_charpoly_eq_neg_sum 2
  have h3 := T.mul_coeff_reverse_charpoly_eq_neg_sum 3
  have h4 := T.mul_coeff_reverse_charpoly_eq_neg_sum 4
  have h5 := T.mul_coeff_reverse_charpoly_eq_neg_sum 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, hp1, hp2, hp3, hp4, hp5] at h1 h2 h3 h4 h5
  have hc0 : T.charpoly.reverse.coeff 0 = 1 := by
    rw [coeff_zero_reverse, (LinearMap.charpoly_monic T).leadingCoeff]
  have hc1 : T.charpoly.reverse.coeff 1 = 449691864 := by
    rw [hc0] at h1
    linear_combination h1
  have hc2 : T.charpoly.reverse.coeff 2 = -2209450184054433792 := by
    rw [hc0, hc1] at h2
    linear_combination h2 / 2
  have hc3 : T.charpoly.reverse.coeff 3 = -736010060393513697870348288 := by
    rw [hc0, hc1, hc2] at h3
    linear_combination h3 / 3
  have hc4 : T.charpoly.reverse.coeff 4 = 810634763334812972416233648439689216 := by
    rw [hc0, hc1, hc2, hc3] at h4
    linear_combination h4 / 4
  have hc5 : T.charpoly.reverse.coeff 5 = 263222216157060824115203098902237248565018624 := by
    rw [hc0, hc1, hc2, hc3, hc4] at h5
    linear_combination h5 / 5
  have hdeg : T.charpoly.natDegree = 5 := by
    rw [LinearMap.charpoly_natDegree, finrank_cuspForm_sixty]
  have hcoeff (r : ℕ) (hr : r ≤ 5) : T.charpoly.coeff r = T.charpoly.reverse.coeff (5 - r) := by
    rw [coeff_reverse, hdeg, revAt_le (Nat.sub_le 5 r), Nat.sub_sub_self hr]
  rw [T.charpoly.as_sum_range_C_mul_X_pow, hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hcoeff 0 (by norm_num),
    hcoeff 1 (by norm_num), hcoeff 2 (by norm_num), hcoeff 3 (by norm_num),
    hcoeff 4 (by norm_num), hcoeff 5 le_rfl, Nat.reduceSub, Nat.reduceAdd, hc0, hc1, hc2, hc3,
    hc4, hc5, map_neg, map_one, pow_zero, pow_one, mul_one, one_mul]
  ring

end TauCeti
