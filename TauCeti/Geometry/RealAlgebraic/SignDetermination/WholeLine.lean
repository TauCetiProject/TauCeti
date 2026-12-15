/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Algebra.Polynomial.Eval.Infinity
public import TauCeti.Algebra.Polynomial.RealClosed.Sampling
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots

/-! # Sign determination on the whole real line

`sampleProduct Q` multiplies the nonzero members of a finite polynomial family.
Its `Polynomial.signSamples` realize all and only the sign conditions realized anywhere
in an ordered real closed field. Roots supply the point samples, Rolle supplies samples
in bounded complementary intervals, and two outer points cover the unbounded intervals.
Zero inputs, repeated factors, constant families, and empty tuples are included.

`fullInverse_mulVec_signSum_pos_iff` characterizes whole-line realizability by positivity
of the recovered BKR sample counts. These counts count sample points, not all points of
the real line; no assertion of finite cardinality for an interval is made.

Beyond every root of `sampleProduct Q` each input has its sign at `+∞`, the sign of its leading
coefficient (`sign_eval_eq_sign_leadingCoeff_of_forall_lt`), and before every root its sign at
`-∞` (`sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt`). Hence a sign condition is realized on
the line exactly when it is realized at a root of `C * C'`, `C = sampleProduct Q`, or is the sign
condition of the family at `+∞` or at `-∞` (`exists_sign_eval_eq_iff`). Unlike the sample counts
above, the root clause is then a condition on Tarski queries of the single polynomial `C * C'`
against products of the inputs (`exists_sign_eval_eq_iff_tarskiQuery`).

## References

S. Basu, R. Pollack, and M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*, second edition](https://doi.org/10.1007/3-540-33099-2),
Chapter 10, for univariate sign determination by roots and complementary intervals;
Lemma 2.75 and Corollary 2.73, for realizability by Tarski queries at the roots of a product
and its derivative and at infinity (stated there for strict sign conditions).

C. Cohen and A. Mahboubi, Formal proofs in real algebraic geometry: from ordered fields to
quantifier elimination, *Logical Methods in Computer Science* 8 (1:02), 2012, §6.2.1, for the
same reduction for strict inequalities.
-/

public section

namespace TauCeti.SignDetermination

open Polynomial Finset SignType
open scoped Matrix

section Product

variable {R J : Type*} [CommSemiring R] [Fintype J]

open scoped Classical in
/-- The product of the nonzero input polynomials. It is `1` if all inputs are zero. -/
noncomputable def sampleProduct (Q : J → R[X]) : R[X] :=
  ∏ j ∈ Finset.univ.filter (fun j => Q j ≠ 0), Q j

open scoped Classical in
/-- The sampling polynomial omits precisely the zero inputs. -/
theorem sampleProduct_def (Q : J → R[X]) :
    sampleProduct Q = ∏ j ∈ Finset.univ.filter (fun j => Q j ≠ 0), Q j := (rfl)

/-- Every nonzero input divides the sampling polynomial. -/
theorem dvd_sampleProduct (Q : J → R[X]) {j : J} (hj : Q j ≠ 0) : Q j ∣ sampleProduct Q := by
  classical
  rw [sampleProduct_def]
  exact dvd_prod_of_mem Q (by simp [hj])

/-- Omitting zero inputs makes the sampling polynomial nonzero. -/
theorem sampleProduct_ne_zero [IsDomain R] (Q : J → R[X]) : sampleProduct Q ≠ 0 := by
  classical
  rw [sampleProduct_def]
  exact prod_ne_zero_iff.mpr fun j hj => (mem_filter.mp hj).2

/-- A family of zero polynomials has sampling polynomial `1`. -/
@[simp]
theorem sampleProduct_zero : sampleProduct (fun _ : J => (0 : R[X])) = 1 := by
  classical
  simp [sampleProduct_def]

/-- An empty tuple has sampling polynomial `1`. -/
@[simp]
theorem sampleProduct_of_isEmpty [IsEmpty J] (Q : J → R[X]) : sampleProduct Q = 1 := by
  classical
  simp [sampleProduct_def]

end Product

variable {R J : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [Fintype J]

/-- Every whole-line sign condition occurs at a root, critical point, or outer sample
of the product of the nonzero inputs. The same sample works for every input. -/
theorem exists_mem_signSamples_sign_eq (Q : J → R[X]) (x : R) :
    ∃ y ∈ (sampleProduct Q).signSamples, ∀ j, sign ((Q j).eval y) = sign ((Q j).eval x) := by
  obtain ⟨y, hy, hxy | hfree⟩ :=
    (sampleProduct Q).exists_mem_signSamples (sampleProduct_ne_zero Q) x
  · exact ⟨y, hy, fun j => by rw [hxy]⟩
  refine ⟨y, hy, fun j => ?_⟩
  by_cases hj : Q j = 0
  · simp [hj]
  have hne : ∀ z ∈ Set.uIcc x y, (Q j).eval z ≠ 0 := by
    intro z hz hz0
    exact hfree z hz (eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hz0)
  exact ((Q j).sign_eval_eq_of_forall_mem_uIcc hne).symm

/-- A sign condition has positive sample count exactly when it is realized on the whole line.
Use this characterization before expanding sample membership with `Finset.signCount_pos`. -/
theorem signCount_signSamples_pos_iff (Q : J → R[X]) (σ : J → SignType) :
    0 < signCount (sampleProduct Q).signSamples Q σ ↔
      ∃ x : R, ∀ j, sign ((Q j).eval x) = σ j := by
  rw [signCount_pos]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hsign⟩ := exists_mem_signSamples_sign_eq Q x
    exact ⟨y, hy, fun j => (hsign j).trans (hx j)⟩

/-- Inverting the BKR moments of the sample set determines whole-line realizability.
The recovered entries are rational casts of natural sample counts. -/
theorem fullInverse_mulVec_signSum_pos_iff [DecidableEq J]
    (Q : J → R[X]) (σ : J → SignType) :
    0 < (fullInverse J *ᵥ (fun e =>
      (signSum (sampleProduct Q).signSamples (∏ j, Q j ^ (e j).val) : ℚ))) σ ↔
      ∃ x : R, ∀ j, sign ((Q j).eval x) = σ j := by
  rw [fullInverse_mulVec_signSum]
  simp only [Nat.cast_pos, signCount_signSamples_pos_iff]

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- A root of a nonzero input is a root of the sampling polynomial. -/
private theorem mem_roots_sampleProduct (Q : J → R[X]) {j : J} (hj : Q j ≠ 0) {z : R}
    (hz : (Q j).eval z = 0) : z ∈ (sampleProduct Q).roots.toFinset := by
  rw [Multiset.mem_toFinset, mem_roots (sampleProduct_ne_zero Q)]
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hz

/-- To the right of every root of the sampling polynomial, every input has the sign of its
leading coefficient, its sign at `+∞`. -/
theorem sign_eval_eq_sign_leadingCoeff_of_forall_lt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, r < b) (j : J) :
    sign ((Q j).eval b) = sign (Q j).leadingCoeff := by
  by_cases hj : Q j = 0
  · simp [hj]
  obtain ⟨B, hB⟩ := exists_sign_atTop (Q j)
  rw [← hB (max b B + 1) ((le_max_right b B).trans_lt (lt_add_one _))]
  refine sign_eval_const (Q j) ((le_max_left b B).trans (lt_add_one _).le) fun z hz hz0 => ?_
  exact (hb z (mem_roots_sampleProduct Q hj hz0)).not_ge hz.1

/-- To the left of every root of the sampling polynomial, every input `Q j` has the sign of
`(Q j).leadingCoeff * (-1) ^ (Q j).natDegree`, its sign at `-∞`. -/
theorem sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, b < r) (j : J) :
    sign ((Q j).eval b) = sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) := by
  by_cases hj : Q j = 0
  · simp [hj]
  obtain ⟨B, hB⟩ := exists_sign_atBot (Q j)
  rw [← hB (min b B - 1) ((sub_one_lt _).trans_le (min_le_right b B))]
  refine (sign_eval_const (Q j) ((sub_one_lt _).le.trans (min_le_left b B))
    fun z hz hz0 => ?_).symm
  exact (hb z (mem_roots_sampleProduct Q hj hz0)).not_ge hz.2

/-- **Realizability on the line.** A sign condition `τ` on a finite family `Q` is realized at
some point of `R` if and only if it is realized at a root of `C * C'`, where `C = sampleProduct Q`
is the product of the nonzero inputs, or it is the sign condition of the family at `+∞`, or the
one at `-∞`. Adapted from Basu–Pollack–Roy, Lemma 2.75, which treats strict sign conditions on
families without zero members. -/
theorem exists_sign_eval_eq_iff (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = τ j) ↔
      (∃ r ∈ (sampleProduct Q * derivative (sampleProduct Q)).roots.toFinset,
          ∀ j, sign ((Q j).eval r) = τ j) ∨
        (∀ j, sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  set C := sampleProduct Q
  have hC : C ≠ 0 := sampleProduct_ne_zero Q
  -- The outer samples `± b` lie beyond every root of `C`.
  set b : R := ∑ z ∈ C.roots.toFinset, |z| + 1
  have hb (r : R) (hr : r ∈ C.roots.toFinset) : -b < r ∧ r < b :=
    abs_lt.mp ((single_le_sum (fun z _ => abs_nonneg z) hr).trans_lt (lt_add_one _))
  -- A root of `C` or of `C'` is a root of `C * C'` as soon as `C' ≠ 0`.
  have hmem {r : R} (hd : derivative C ≠ 0) (hr : C.eval r = 0 ∨ (derivative C).eval r = 0) :
      r ∈ (C * derivative C).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hC hd), IsRoot.def, eval_mul]
    exact mul_eq_zero.mpr hr
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hsign⟩ := exists_mem_signSamples_sign_eq Q x
    have hyτ (j : J) : sign ((Q j).eval y) = τ j := (hsign j).trans (hx j)
    rcases (mem_signSamples C y).mp hy with hy | hy | rfl | rfl
    · have hy := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)
      have hd : derivative C ≠ 0 := derivative_ne_zero.mpr
        (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root hC hy)).ne'
      exact Or.inl ⟨y, hmem hd (Or.inl hy), hyτ⟩
    · have hy := mem_roots'.mp (Multiset.mem_toFinset.mp hy)
      exact Or.inl ⟨y, hmem hy.1 (Or.inr hy.2), hyτ⟩
    · exact Or.inr <| Or.inr fun j =>
        (sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt Q (fun r hr => (hb r hr).1) j).symm.trans
          (hyτ j)
    · exact Or.inr <| Or.inl fun j =>
        (sign_eval_eq_sign_leadingCoeff_of_forall_lt Q (fun r hr => (hb r hr).2) j).symm.trans
          (hyτ j)
  · rintro (⟨r, -, hr⟩ | h | h)
    · exact ⟨r, hr⟩
    · exact ⟨b, fun j =>
        (sign_eval_eq_sign_leadingCoeff_of_forall_lt Q (fun r hr => (hb r hr).2) j).trans (h j)⟩
    · exact ⟨-b, fun j =>
        (sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt Q (fun r hr => (hb r hr).1) j).trans
          (h j)⟩

/-- **Realizability by Tarski queries.** In `exists_sign_eval_eq_iff`, the root clause is the
positivity of the `τ`-entry of the Ben-Or–Kozen–Reif inverse `fullInverse J` applied to the
Tarski queries of `C * C'`, `C = sampleProduct Q`, against the products `∏ j, Q j ^ e j`,
`e : J → Fin 3` (Basu–Pollack–Roy, Corollary 2.73 and Lemma 2.75). When `C * C' = 0` these
queries all vanish and the root clause fails. -/
theorem exists_sign_eval_eq_iff_tarskiQuery [DecidableEq J] (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = τ j) ↔
      0 < (fullInverse J *ᵥ fun e : J → Fin 3 =>
          (tarskiQuery (sampleProduct Q * derivative (sampleProduct Q))
            (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        (∀ j, sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  rw [exists_sign_eval_eq_iff, fullInverse_mulVec_tarskiQuery, Nat.cast_pos, signCount_pos]

end TauCeti.SignDetermination
