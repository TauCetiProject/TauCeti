/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Affine
public import TauCeti.NumberTheory.Height.House

import TauCeti.Algebra.Polynomial.Card.RootSetUnion
import TauCeti.Analysis.PSeries
import TauCeti.Data.Int.Interval
import TauCeti.NumberTheory.Height.Comparison
import TauCeti.NumberTheory.Height.NumberField

/-!
# Counting algebraic numbers and points of bounded height

An algebraic number of degree at most `d` and naive height at most `B` is a root of an integer
polynomial of degree at most `d` whose coefficients have absolute value at most `B`. There are at
most `(2⌊B⌋ + 1)^(d + 1)` such polynomials, each with at most `d` roots, which gives an explicit
form of Northcott's theorem for the naive height.

For an algebraic integer the naive height is bounded by a power of the house
(`TauCeti.naiveHeight_le_two_mul_pow_of_house_le`), and the same counting argument, now with
monic polynomials, bounds the number of algebraic integers of bounded degree and bounded house.

In degree one the count covers the rationals of bounded absolute logarithmic height.

The statements about algebraic numbers hold in an arbitrary field of characteristic zero, for
instance `ℂ` or an algebraic closure of `ℚ`; no complex embedding of the ambient field is needed.

In a number field `K` of degree `n` the naive height of `x` is at most `2ⁿ` times the relative
height `Height.mulHeight₁ x` (`TauCeti.naiveHeight_le_two_pow_finrank_mul_mulHeight₁`), so the
elements, and the tuples of elements, of bounded relative height are counted too. For tuples the
height is the affine height `Height.mulHeightAff a = ∏_v max(1, |a₁|_v, …, |a_d|_v)`, with the
absolute values normalised for the product formula, and not the projective one, which is invariant
under scaling. The number of `a ∈ K^d` of affine height at most `R` is at most `C R^N` for `R ≥ 1`,
with `C` and `N` depending only on `K` and `d` (`TauCeti.exists_ncard_setOf_mulHeightAff_le`). So
the reciprocals of a large power of the affine height are summable over `K^d`.

## Main results

* `TauCeti.finite_setOf_naiveHeight_le`: the elements of degree at most `d` and naive height at
  most `B` form a finite set with at most `d (2⌊B⌋ + 1)^(d + 1)` elements.
* `TauCeti.finite_and_ncard_setOf_absLogHeight₁_rat_le`: the rationals of absolute logarithmic
  height at most `H` form a finite set with at most `(2⌊exp H⌋ + 1)²` elements.
* `TauCeti.finite_setOf_isIntegral_natDegree_eq_house_le`: the algebraic integers of degree
  exactly `k` and house at most `C` form a finite set with at most `k (2⌊(2 max(C, 1))ᵏ⌋ + 1)ᵏ`
  elements.
* `TauCeti.finite_setOf_isIntegral_house_le`: the algebraic integers of degree at most `d` and
  house at most `C` form a finite set with at most `∑ₖ₌₀ᵈ k (2⌊(2 max(C, 1))ᵏ⌋ + 1)ᵏ`
  elements.
* `TauCeti.finite_setOf_mulHeight₁_le`: the elements of relative height at most `R` of a number
  field of degree `n` form a finite set with at most `n (2⌊2ⁿ R⌋ + 1)^(n + 1)` elements.
* `TauCeti.finite_setOf_mulHeightAff_le`: the `d`-tuples of affine height at most `R` form a finite
  set with at most the `d`-th power of that number of elements.
* `TauCeti.exists_ncard_setOf_mulHeightAff_le`: the resulting polynomial bound for `R ≥ 1`.
* `TauCeti.exists_summable_inv_mulHeightAff_pow`: the reciprocals of some power of the affine height
  are summable over `K^ι`.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 1, Theorem 1.7, and
  ch. 3, Exercise 3.6.
-/

public section

open Height Module Polynomial

namespace TauCeti

variable {F : Type*} [Field F] [CharZero F]

/-- **Northcott's theorem for the naive height, with Evertse's count.** In a field of
characteristic zero, the algebraic elements of degree at most `d` and naive height at most `B`
form a finite set with at most `d (2⌊B⌋ + 1)^(d + 1)` elements. -/
theorem finite_setOf_naiveHeight_le (d : ℕ) (B : ℝ) :
    {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ naiveHeight z ≤ B}.Finite ∧
      {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ naiveHeight z ≤ B}.ncard ≤
        d * (2 * ⌊B⌋₊ + 1) ^ (d + 1) := by
  classical
  -- Every such element is a root of its primitive minimal polynomial `F_z`, an integer
  -- polynomial of degree at most `d` with coefficients bounded by `⌊B⌋₊`.
  have hsub : {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ naiveHeight z ≤ B} ⊆
      ⋃ (f : ℤ[X]) (_ : f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (⌊B⌋₊ : ℤ)),
        ((f.map (Int.castRingHom F)).roots.toFinset : Set F) := by
    rintro z ⟨hz, hzd, hzB⟩
    have hroot := mem_rootSet.2 ⟨primitiveMinpoly_ne_zero z, aeval_primitiveMinpoly hz⟩
    rw [rootSet_def, aroots_def, algebraMap_int_eq] at hroot
    refine Set.mem_iUnion₂.2 ⟨primitiveMinpoly z,
      ⟨by rwa [natDegree_primitiveMinpoly], fun i ↦ ?_⟩, hroot⟩
    have h : |((primitiveMinpoly z).coeff i : ℝ)| ≤ B := by
      simpa only [Int.norm_eq_abs] using (norm_coeff_primitiveMinpoly_le_naiveHeight z i).trans hzB
    rw [Int.natCast_floor_eq_floor ((abs_nonneg _).trans h)]
    exact Int.le_floor.2 (by rwa [Int.cast_abs])
  have hfin :=
    Polynomial.finite_biUnion_roots_natDegree_le_abs_intCoeff_le (Int.castRingHom F) d ⌊B⌋₊
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  rw [mul_comm]
  exact Polynomial.ncard_biUnion_roots_natDegree_le_abs_intCoeff_le _ d _

/-- **Rationals of bounded height, with a count.** The rationals of absolute logarithmic height at
most `H` form a finite set with at most `(2⌊exp H⌋ + 1)²` elements: they are the rationals of
degree one and naive height at most `exp H`. -/
theorem finite_and_ncard_setOf_absLogHeight₁_rat_le (H : ℝ) :
    {q : ℚ | NumberField.absLogHeight₁ q ≤ H}.Finite ∧
      {q : ℚ | NumberField.absLogHeight₁ q ≤ H}.ncard ≤ (2 * ⌊Real.exp H⌋₊ + 1) ^ 2 := by
  have hsub : {q : ℚ | NumberField.absLogHeight₁ q ≤ H} ⊆
      {z : ℚ | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ 1 ∧ naiveHeight z ≤ Real.exp H} := by
    intro q hq
    have hq' : Height.mulHeight₁ q ≤ Real.exp H := by
      rw [← Real.log_le_iff_le_exp (Height.mulHeight₁_pos q), ← Height.logHeight₁_eq_log_mulHeight₁]
      simpa using (NumberField.absLogHeight₁_ratCast (F := ℚ) q).symm.trans_le hq
    refine ⟨Algebra.IsAlgebraic.isAlgebraic q, by simp [minpoly.eq_X_sub_C'], ?_⟩
    simpa using (naiveHeight_ratCast_eq_mulHeight₁ (F := ℚ) q).trans_le hq'
  obtain ⟨hfin, hcard⟩ := finite_setOf_naiveHeight_le (F := ℚ) 1 (Real.exp H)
  exact ⟨hfin.subset hsub, by simpa using (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-- **Algebraic integers of exact degree and bounded house, with a count.** In a field of
characteristic zero, the algebraic integers whose minimal polynomial has degree exactly `k` and
whose house is at most `C` form a finite set with at most `k (2⌊(2 max(C, 1))ᵏ⌋ + 1)ᵏ` elements:
they are roots of monic integer polynomials of degree `k` whose lower coefficients are bounded by
`(2 max(C, 1))ᵏ`. -/
theorem finite_setOf_isIntegral_natDegree_eq_house_le (k : ℕ) (C : ℝ) :
    {z : F | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree = k ∧ house z ≤ C}.Finite ∧
      {z : F | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree = k ∧ house z ≤ C}.ncard ≤
        k * (2 * ⌊(2 * max C 1) ^ k⌋₊ + 1) ^ k := by
  classical
  set N := ⌊(2 * max C 1) ^ k⌋₊
  let s : Fin (k + 1) → Finset ℤ := Fin.lastCases {1} fun _ ↦ Finset.Icc (-(N : ℤ)) N
  have hsub : {z : F | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree = k ∧ house z ≤ C} ⊆
      ⋃ (f : ℤ[X]) (_ : f.natDegree ≤ k ∧ ∀ i : Fin (k + 1), f.coeff i ∈ s i),
        ((f.map (Int.castRingHom F)).roots.toFinset : Set F) := by
    rintro z ⟨hz, hzk, hzC⟩
    have hdeg : (primitiveMinpoly z).natDegree = k := by rwa [natDegree_primitiveMinpoly]
    have hmon : (primitiveMinpoly z).Monic := by
      rw [primitiveMinpoly_eq_minpoly_int hz]
      exact minpoly.monic hz
    have hroot := mem_rootSet.2 ⟨primitiveMinpoly_ne_zero z,
      aeval_primitiveMinpoly (hz.tower_top (A := ℚ)).isAlgebraic⟩
    rw [rootSet_def, aroots_def, algebraMap_int_eq] at hroot
    refine Set.mem_iUnion₂.2 ⟨primitiveMinpoly z, ⟨hdeg.le, Fin.lastCases ?_ fun i ↦ ?_⟩, hroot⟩
    · dsimp only [s]
      rw [Fin.lastCases_last, Fin.val_last, ← hdeg, coeff_natDegree, hmon.leadingCoeff]
      exact Finset.mem_singleton_self 1
    · have h : |((primitiveMinpoly z).coeff i : ℝ)| ≤ (2 * max C 1) ^ k := by
        simpa only [Int.norm_eq_abs, hzk] using
          (norm_coeff_primitiveMinpoly_le_naiveHeight z i).trans <|
            naiveHeight_le_two_mul_pow_of_house_le hz (le_max_right C 1)
              (hzC.trans (le_max_left C 1))
      dsimp only [s]
      rw [Fin.lastCases_castSucc, Fin.val_castSucc, Finset.mem_Icc, ← abs_le,
        Int.natCast_floor_eq_floor ((abs_nonneg _).trans h)]
      exact Int.le_floor.2 (by rwa [Int.cast_abs])
  have hfin := Polynomial.finite_biUnion_roots_natDegree_le_coeff_mem_pi (Int.castRingHom F) k
    fun i ↦ (s i).finite_toSet
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans <|
    (Polynomial.ncard_biUnion_roots_natDegree_le_coeff_mem_pi_le _ k s).trans_eq ?_⟩
  simp only [s, Fin.prod_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc,
    Int.card_Icc_neg_natCast_natCast,
    Finset.card_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul,
    mul_comm]

/-- **Finiteness of algebraic integers of bounded house, with a count.** In a field of
characteristic zero, the algebraic integers of degree at most `d` and house at most `C` form a
finite set with at most `∑ₖ₌₀ᵈ k (2⌊(2 max(C, 1))ᵏ⌋ + 1)ᵏ` elements. -/
theorem finite_setOf_isIntegral_house_le (d : ℕ) (C : ℝ) :
    {z : F | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ house z ≤ C}.Finite ∧
      {z : F | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ house z ≤ C}.ncard ≤
        ∑ k ∈ Finset.range (d + 1), k * (2 * ⌊(2 * max C 1) ^ k⌋₊ + 1) ^ k := by
  have hk := (finite_setOf_isIntegral_natDegree_eq_house_le (F := F) · C)
  -- Split according to the exact degree `k ≤ d` of the minimal polynomial.
  have hsub : {z : F | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ house z ≤ C} ⊆
      ⋃ k ∈ Finset.range (d + 1),
        {z : F | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree = k ∧ house z ≤ C} := by
    rintro z ⟨hz, hzd, hzC⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨_, Nat.lt_succ_of_le hzd, hz, rfl, hzC⟩
  have hfin := (Finset.range (d + 1)).finite_toSet.biUnion fun k _ ↦ (hk k).1
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  exact (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (hk k).2)

/-! ### Points of bounded relative height over a number field -/

section NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- **Elements of bounded relative height, with a count.** In a number field of degree `n`, the
elements of relative height at most `R` form a finite set with at most
`n (2⌊2ⁿ R⌋ + 1)^(n + 1)` elements. -/
theorem finite_setOf_mulHeight₁_le (R : ℝ) :
    {x : K | mulHeight₁ x ≤ R}.Finite ∧
      {x : K | mulHeight₁ x ≤ R}.ncard ≤
        finrank ℚ K * (2 * ⌊2 ^ finrank ℚ K * R⌋₊ + 1) ^ (finrank ℚ K + 1) := by
  obtain ⟨hfin, hcard⟩ :=
    finite_setOf_naiveHeight_le (F := K) (finrank ℚ K) (2 ^ finrank ℚ K * R)
  have hsub : {x : K | mulHeight₁ x ≤ R} ⊆ {z : K | IsAlgebraic ℚ z ∧
      (minpoly ℚ z).natDegree ≤ finrank ℚ K ∧ naiveHeight z ≤ 2 ^ finrank ℚ K * R} :=
    fun x hx ↦ ⟨.of_finite ℚ x, minpoly.natDegree_le x,
      (naiveHeight_le_two_pow_finrank_mul_mulHeight₁ x).trans
        (mul_le_mul_of_nonneg_left hx (by positivity))⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

variable (ι : Type*) [Fintype ι]

/-- **Points of bounded affine height, with a count.** In a number field `K` of degree `n`, the
tuples in `K^ι` of affine height at most `R` form a finite set with at most
`(n (2⌊2ⁿ R⌋ + 1)^(n + 1))^(card ι)` elements. -/
theorem finite_setOf_mulHeightAff_le (R : ℝ) :
    {a : ι → K | mulHeightAff a ≤ R}.Finite ∧
      {a : ι → K | mulHeightAff a ≤ R}.ncard ≤
        (finrank ℚ K * (2 * ⌊2 ^ finrank ℚ K * R⌋₊ + 1) ^ (finrank ℚ K + 1)) ^
          Fintype.card ι := by
  classical
  obtain ⟨hfin, hcard⟩ := finite_setOf_mulHeight₁_le K R
  -- every coordinate of such a tuple has relative height at most `R`
  have hsub : {a : ι → K | mulHeightAff a ≤ R} ⊆ Fintype.piFinset fun _ : ι ↦ hfin.toFinset :=
    fun a ha ↦ Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i ↦
      hfin.mem_toFinset.2 ((mulHeight₁_le_mulHeightAff a i).trans ha)
  refine ⟨(Finset.finite_toSet _).subset hsub,
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.pow_le_pow_left hcard _

omit [Fintype ι] in
/-- **Polynomial count of rational points of affine space.** For a number field `K` and a finite
type `ι` there are constants `C` and `N` such that for every `R ≥ 1` the set of tuples in `K^ι` of
affine height at most `R` is finite, with at most `C R^N` elements. -/
theorem exists_ncard_setOf_mulHeightAff_le [Finite ι] :
    ∃ (C : ℝ) (N : ℕ), ∀ R : ℝ, 1 ≤ R → {a : ι → K | mulHeightAff a ≤ R}.Finite ∧
      ({a : ι → K | mulHeightAff a ≤ R}.ncard : ℝ) ≤ C * R ^ N := by
  have := Fintype.ofFinite ι
  set n := finrank ℚ K
  refine ⟨(n * (2 * 2 ^ n + 1) ^ (n + 1)) ^ Fintype.card ι, (n + 1) * Fintype.card ι,
    fun R hR ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := finite_setOf_mulHeightAff_le K ι R
  refine ⟨hfin, (Nat.cast_le.2 hcard).trans ?_⟩
  have : 0 ≤ R := zero_le_one.trans hR
  have hfloor : (2 * ⌊2 ^ n * R⌋₊ + 1 : ℝ) ≤ (2 * 2 ^ n + 1) * R := by
    linarith [Nat.floor_le (show 0 ≤ 2 ^ n * R by positivity)]
  push_cast
  rw [pow_mul, ← mul_pow, mul_assoc, ← mul_pow]
  gcongr

omit [Fintype ι] in
/-- For a number field `K` and a finite type `ι`, the reciprocals of some power of the affine height
are summable over `K^ι`. -/
theorem exists_summable_inv_mulHeightAff_pow [Finite ι] :
    ∃ r : ℕ, Summable fun x : ι → K ↦ (mulHeightAff x ^ r)⁻¹ := by
  obtain ⟨C, N, h⟩ := exists_ncard_setOf_mulHeightAff_le K ι
  have hfin (R : ℝ) : {x : ι → K | mulHeightAff x ≤ R}.Finite :=
    (h (max R 1) (le_max_right _ _)).1.subset fun x (hx : _ ≤ _) ↦ hx.trans (le_max_left _ _)
  refine ⟨N + 1, (summable_mul_rpow_of_count_growth (fun x : ι → K ↦ mulHeightAff x) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hfin (B := N) (p := (N + 1 : ℕ)) (C := C) (by simp)
    ((Filter.eventually_ge_atTop 1).mono fun R hR ↦ ?_)).congr fun x ↦ ?_⟩
  · rw [tsum_const, nsmul_eq_mul, mul_one, Nat.card_coe_set_eq, Real.rpow_natCast]
    exact (h R hR).2
  · rw [one_mul, Real.rpow_neg (mulHeightAff_pos x).le, Real.rpow_natCast]

end NumberField

end TauCeti
