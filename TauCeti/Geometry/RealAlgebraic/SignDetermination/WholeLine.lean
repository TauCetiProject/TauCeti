/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Algebra.Polynomial.RealClosed.Sampling
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Polynomial
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots

/-! # Sign determination on the whole real line

`sampleProduct Q` multiplies the nonzero members of a finite polynomial family.
Its `Polynomial.signSamples` realize all and only the sign conditions realized anywhere
in an ordered real closed field. Roots supply the point samples, Rolle supplies samples
in bounded complementary intervals, and two outer points cover the unbounded intervals.
Zero inputs, repeated factors, constant families, and empty tuples are included.

`fullInverse_mulVec_signSum_pos_iff` characterizes whole-line realizability by positivity
of the recovered BKR sample counts. These counts count sample points, not all points of
the real line; no assertion of finite cardinality for an interval is made.

Beyond the roots of `sampleProduct Q` every member of the family has its sign at `+∞` or at
`-∞` (`sign_eval_eq_sign_leadingCoeff_of_forall_lt`,
`sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt`). Hence a sign condition is realized on the
line exactly when it is realized at a root of `C * C'`, with `C = sampleProduct Q`, or it is the
sign condition of the family at `+∞` or at `-∞` (`exists_sign_eval_eq_iff`). Positivity of
the BKR inverse applied to Tarski queries of `C * C'` decides the root clause
(`exists_sign_eval_eq_iff_tarskiQuery`). Unlike the sample counts above, these Tarski queries
involve only the polynomial `C * C'` and products of members of the family, not sample points.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*, second edition](https://doi.org/10.1007/3-540-33099-2),
Chapter 10, for univariate sign determination by roots and complementary intervals;
Corollary 2.73 and Lemma 2.75 (stated for strict sign conditions and the product of all members)
for realizability at roots of `C * C'` and at infinity.

C. Cohen and A. Mahboubi, Formal proofs in real algebraic geometry: from ordered fields to
quantifier elimination, *Logical Methods in Computer Science* 8 (1:02), 2012, §6.2.1, for the
same witnesses for a conjunction of strict inequalities.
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

section Roots

variable {R J : Type*} [CommRing R] [IsDomain R] [Fintype J]

/-- Every root of a member of the family is a root of the sampling polynomial, with at least
the same multiplicity. -/
theorem roots_le_roots_sampleProduct (Q : J → R[X]) (j : J) :
    (Q j).roots ≤ (sampleProduct Q).roots := by
  rcases eq_or_ne (Q j) 0 with hj | hj
  · simp [hj]
  exact roots.le_of_dvd (sampleProduct_ne_zero Q) (dvd_sampleProduct Q hj)

end Roots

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

/-- To the right of every root of the sampling polynomial, every member of the family has the
sign of its leading coefficient, its sign at `+∞`. -/
theorem sign_eval_eq_sign_leadingCoeff_of_forall_lt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, r < b) (j : J) :
    sign ((Q j).eval b) = sign (Q j).leadingCoeff :=
  (Q j).sign_eval_eq_sign_leadingCoeff_of_forall_mem_roots_lt fun x hx =>
    hb x (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (roots_le_roots_sampleProduct Q j) hx))

/-- To the left of every root of the sampling polynomial, every member `Q j` of the family has
the sign of `(Q j).leadingCoeff * (-1) ^ (Q j).natDegree`, its sign at `-∞`. -/
theorem sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, b < r) (j : J) :
    sign ((Q j).eval b) = sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) :=
  (Q j).sign_eval_eq_sign_leadingCoeff_mul_of_forall_mem_roots_gt fun x hx =>
    hb x (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (roots_le_roots_sampleProduct Q j) hx))

/-- **Realizability on the line.** A sign condition `σ` on a finite family `Q` is realized at a
point of `R` if and only if it is realized at a root of `C * C'`, where `C = sampleProduct Q`, or
it is the sign condition of the family at `+∞`, or the one at `-∞`. Zero members and equalities
are allowed; the signs at `±∞` are those of the leading coefficients, the latter twisted by
`(-1) ^ natDegree`. -/
theorem exists_sign_eval_eq_iff (Q : J → R[X]) (σ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = σ j) ↔
      (∃ r ∈ (sampleProduct Q * derivative (sampleProduct Q)).roots.toFinset,
          ∀ j, sign ((Q j).eval r) = σ j) ∨
        (∀ j, sign (Q j).leadingCoeff = σ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = σ j) := by
  set C := sampleProduct Q
  have hC : C ≠ 0 := sampleProduct_ne_zero Q
  -- The outer points of `C.signSamples` lie beyond every root of `C`.
  set b : R := (∑ y ∈ C.roots.toFinset, |y|) + 1
  have habs (r : R) (hr : r ∈ C.roots.toFinset) : |r| < b :=
    (single_le_sum (fun y _ => abs_nonneg y) hr).trans_lt (lt_add_one _)
  have hlt (r : R) (hr : r ∈ C.roots.toFinset) : r < b := (le_abs_self r).trans_lt (habs r hr)
  have hgt (r : R) (hr : r ∈ C.roots.toFinset) : -b < r := neg_lt_of_abs_lt (habs r hr)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hyx⟩ := exists_mem_signSamples_sign_eq Q x
    have hσ (j : J) : sign ((Q j).eval y) = σ j := (hyx j).trans (hx j)
    rcases (C.mem_signSamples y).mp hy with hy | hy | rfl | rfl
    · -- A root of `C` is a root of `C * C'`; `C` is then nonconstant, so `C' ≠ 0`.
      have hroot := (mem_roots hC).mp (Multiset.mem_toFinset.mp hy)
      have hD : derivative C ≠ 0 :=
        derivative_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root hC hroot)).ne'
      refine Or.inl ⟨y, ?_, hσ⟩
      rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hC hD), IsRoot, eval_mul, hroot, zero_mul]
    · -- A root of `C'` is a root of `C * C'`.
      obtain ⟨hD, hroot⟩ := mem_roots'.mp (Multiset.mem_toFinset.mp hy)
      refine Or.inl ⟨y, ?_, hσ⟩
      rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hC hD), IsRoot, eval_mul, hroot, mul_zero]
    · exact Or.inr (Or.inr fun j =>
        (sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt Q hgt j).symm.trans (hσ j))
    · exact Or.inr (Or.inl fun j =>
        (sign_eval_eq_sign_leadingCoeff_of_forall_lt Q hlt j).symm.trans (hσ j))
  · rintro (⟨r, -, hr⟩ | h | h)
    · exact ⟨r, hr⟩
    · exact ⟨b, fun j => (sign_eval_eq_sign_leadingCoeff_of_forall_lt Q hlt j).trans (h j)⟩
    · exact ⟨-b, fun j => (sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt Q hgt j).trans (h j)⟩

/-- **Realizability by Tarski queries.** In `exists_sign_eval_eq_iff` the root clause is the
positivity of the `σ`-entry of the BKR inverse `fullInverse J` applied to the Tarski queries of
`C * C'` against the products `∏ j, Q j ^ e j`, `e : J → Fin 3`, where `C = sampleProduct Q`.
That entry is the number of distinct roots of `C * C'` at which `σ` holds. -/
theorem exists_sign_eval_eq_iff_tarskiQuery [DecidableEq J] (Q : J → R[X]) (σ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = σ j) ↔
      0 < (fullInverse J *ᵥ fun e : J → Fin 3 =>
          (tarskiQuery (sampleProduct Q * derivative (sampleProduct Q))
            (∏ j, Q j ^ (e j).val) : ℚ)) σ ∨
        (∀ j, sign (Q j).leadingCoeff = σ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = σ j) := by
  rw [exists_sign_eval_eq_iff, fullInverse_mulVec_tarskiQuery, Nat.cast_pos, signCount_pos]

end TauCeti.SignDetermination
