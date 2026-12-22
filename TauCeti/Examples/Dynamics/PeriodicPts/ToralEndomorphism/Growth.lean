/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism.Growth
import Mathlib.Data.Int.NatAbs
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Analysis.SpecificLimits.LogOneSubPow
import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Fixed-point growth on the torus: examples and a counterexample

For the cat map the two characteristic roots are reciprocal, and the normalized logarithm
of the fixed-point count tends to the logarithm of the larger one. For the doubling map
on the circle it tends to `log 2`.

Taking the product of doubling with negation illustrates why one cannot drop hyperbolicity
from `TauCeti.tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism`. The odd iterates
have twice as many fixed points as for doubling, so have the same exponential growth rate.
Every even iterate fixes a whole circle, so its `Nat.card` and hence its logarithm are zero.
-/

public section

open Filter Function Matrix Polynomial Topology
open scoped Real

namespace TauCeti

/-! ### Arnold's cat map -/

/-- The eigenvalues of the cat map are `(3 + √5) / 2` and its reciprocal, with multiplicity one. -/
theorem aroots_charpoly_catMap :
    catMap.charpoly.aroots ℂ = {↑((3 + √5) / 2 : ℝ), ↑(((3 + √5) / 2 : ℝ)⁻¹)} := by
  have hP : catMap.charpoly = C 1 * X ^ 2 + C (-3) * X + C 1 := by
    rw [charpoly_fin_two, det_catMap]
    norm_num [catMap_def, trace_fin_two, sub_eq_add_neg]
  rw [hP, aroots_quadratic_eq_pair_iff_of_ne_zero' (by simp)]
  set r := (3 + √5) / 2
  have hr : r ≠ 0 := by unfold r; positivity
  have hsum : r + r⁻¹ = 3 := by
    unfold r
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num
  exact ⟨mod_cast hsum, mod_cast mul_inv_cancel₀ hr⟩

/-- With `r = (3 + √5) / 2`, the `n`-th iterate of the cat map has `rⁿ + r⁻ⁿ - 2`
fixed points for `n > 0`. At `n = 0` both sides are zero by the `Nat.card` convention. -/
theorem natCard_fixedPoints_iterate_toralEndomorphism_catMap (n : ℕ) :
    (Nat.card (fixedPoints (⇑(toralEndomorphism catMap))^[n]) : ℝ) =
      ((3 + √5) / 2) ^ n + (((3 + √5) / 2) ^ n)⁻¹ - 2 := by
  rw [natCard_fixedPoints_iterate_toralEndomorphism_eq_prod_aroots, aroots_charpoly_catMap]
  set r := (3 + √5) / 2
  have hr : 1 ≤ r := by unfold r; linarith [Real.sqrt_nonneg 5]
  have hn := one_le_pow₀ hr (n := n)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, inv_pow]
  rw [abs_of_nonpos (sub_nonpos.mpr hn), abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn))]
  field_simp
  ring

/-- The normalized logarithm of the fixed-point count for the cat map tends to the logarithm
of its expanding eigenvalue. -/
theorem tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism_catMap :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.card (fixedPoints (⇑(toralEndomorphism catMap))^[n])) / n)
      atTop (𝓝 (Real.log ((3 + √5) / 2))) := by
  have h := tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism catMap fun _ hz ↦
    norm_ne_one_of_mem_aroots_catMap (by rwa [aroots_charpoly_map_intCast])
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    (charpoly_monic _).leadingCoeff, ← algebraMap_int_eq, roots_charpoly_map_eq_aroots,
    aroots_charpoly_catMap] at h
  set r := (3 + √5) / 2
  have hr : 1 ≤ r := by unfold r; linarith [Real.sqrt_nonneg 5]
  simpa [Real.posLog_eq_log_max_one, abs_of_nonneg (zero_le_one.trans hr), max_eq_right hr,
    max_eq_left (inv_le_one_of_one_le₀ hr)] using h

/-! ### Doubling and the product of doubling with negation -/

/-- The `n`-th iterate of doubling has `2ⁿ - 1` fixed points, using `Nat.card` at `n = 0`. -/
theorem natCard_fixedPoints_iterate_toralEndomorphism_two (n : ℕ) :
    Nat.card (fixedPoints (⇑(toralEndomorphism !![(2 : ℤ)]))^[n]) = 2 ^ n - 1 := by
  rw [natCard_fixedPoints_iterate_toralEndomorphism,
    show !![(2 : ℤ)] = diagonal ![2] by decide, diagonal_pow, det_fin_one]
  simpa using Int.natAbs_natCast_sub_natCast_of_le (one_le_pow₀ one_le_two (n := n))

/-- The normalized logarithm of the fixed-point count for doubling tends to `log 2`. -/
theorem tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism_two :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.card (fixedPoints (⇑(toralEndomorphism !![2]))^[n])) / n)
      atTop (𝓝 (Real.log 2)) := by
  have h := Real.tendsto_log_abs_one_sub_pow_div_atTop 2
  rw [Real.posLog_eq_log (by norm_num)] at h
  refine h.congr fun n ↦ ?_
  rw [natCard_fixedPoints_iterate_toralEndomorphism_two, Nat.cast_sub (one_le_pow₀ one_le_two),
    abs_of_nonpos (sub_nonpos.mpr (one_le_pow₀ one_le_two)), neg_sub]
  norm_num

/-- Every even iterate of the product of doubling with negation has infinitely many fixed points. -/
theorem infinite_fixedPoints_iterate_toralEndomorphism_two_neg_one {n : ℕ} (hn : Even n) :
    (fixedPoints (⇑(toralEndomorphism (diagonal ![2, -1])))^[n]).Infinite := by
  rw [Set.Infinite, finite_fixedPoints_iterate_toralEndomorphism_iff, diagonal_pow, det_fin_two]
  simp [hn.neg_one_pow]

/-- An odd iterate of the product of doubling with negation has `2 (2ⁿ - 1)` fixed points. -/
theorem natCard_fixedPoints_iterate_toralEndomorphism_two_neg_one {n : ℕ} (hn : Odd n) :
    Nat.card (fixedPoints (⇑(toralEndomorphism (diagonal ![2, -1])))^[n]) = 2 * (2 ^ n - 1) := by
  rw [natCard_fixedPoints_iterate_toralEndomorphism, diagonal_pow, det_fin_two, mul_comm (2 : ℕ)]
  simpa [hn.neg_one_pow, Int.natAbs_mul] using
    Int.natAbs_natCast_sub_natCast_of_le (one_le_pow₀ one_le_two (n := n))

/-- The normalized logarithms for the odd iterates of `diag(2,-1)` tend to `log 2`. -/
theorem tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism_two_neg_one_odd :
    Tendsto (fun k : ℕ ↦ Real.log (Nat.card (fixedPoints
      (⇑(toralEndomorphism (diagonal ![2, -1])))^[2 * k + 1])) / (↑(2 * k + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
    tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism_two
  rw [zero_add] at h
  have ho : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' two_pos)
  refine (h.comp ho).congr fun k ↦ ?_
  have hpos : 1 < (2 : ℕ) ^ (2 * k + 1) := one_lt_pow₀ one_lt_two (by omega)
  simp only [Function.comp_apply, natCard_fixedPoints_iterate_toralEndomorphism_two,
    natCard_fixedPoints_iterate_toralEndomorphism_two_neg_one (odd_two_mul_add_one k),
    Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hpos)), add_div]

/-- Without hyperbolicity, normalized logarithmic fixed-point counts need not converge:
for `diag(2,-1)` the even terms vanish, but the odd terms tend to `log 2`. -/
theorem not_tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism_two_neg_one (l : ℝ) :
    ¬ Tendsto (fun n : ℕ ↦ Real.log (Nat.card (fixedPoints
      (⇑(toralEndomorphism (diagonal ![2, -1])))^[n])) / n) atTop (𝓝 l) := by
  intro h
  have he : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have ho : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp he
  have hz : l = 0 := by
    apply tendsto_nhds_unique (h.comp he)
    refine tendsto_const_nhds.congr fun k ↦ ?_
    simp only [Function.comp_apply,
      (infinite_fixedPoints_iterate_toralEndomorphism_two_neg_one (even_two_mul k)).card_eq_zero,
      Nat.cast_zero, Real.log_zero, zero_div]
  exact (Real.log_pos one_lt_two).ne (hz.symm.trans (tendsto_nhds_unique (h.comp ho)
    tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism_two_neg_one_odd))

end TauCeti
