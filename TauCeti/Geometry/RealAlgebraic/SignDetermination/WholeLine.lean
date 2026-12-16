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

Beyond every root of `sampleProduct Q`, each input has the sign of its leading coefficient
(`sign_eval_eq_sign_leadingCoeff_of_forall_lt`); below every root, it has the sign of
`leadingCoeff * (-1) ^ natDegree` (`sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt`).
`exists_sign_eval_eq_iff` states that a sign condition is realized on the line exactly when it
is realized at a root of `C * derivative C`, with `C = sampleProduct Q`, or it is the sign
condition of the inputs at `+∞` or at `-∞`. `exists_sign_eval_eq_iff_tarskiQuery` replaces the
root clause by the positivity of an entry of `fullInverse` applied to the Tarski queries of
`C * derivative C`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*, second edition](https://doi.org/10.1007/3-540-33099-2),
Chapter 10, for univariate sign determination by roots and complementary intervals.
`exists_sign_eval_eq_iff` is adapted from Lemma 2.75 (p. 67) there, which treats strict sign
conditions, and `exists_sign_eval_eq_iff_tarskiQuery` from Corollary 2.73 (p. 66) and
Lemma 2.75. `exists_sign_eval_eq_iff` is also adapted from C. Cohen, A. Mahboubi,
[Formal proofs in real algebraic geometry: from ordered fields to quantifier elimination]
(https://doi.org/10.2168/LMCS-8(1:2)2012), LMCS 8(1), 2012, §6.2.1, formula (6.2), p. 31,
which treats a conjunction of strict inequalities.

A prior Lean formalization of the signs near infinity and of realizability on the line with
its Tarski-query form is `POLY/Semialgebraic/Realizable.lean` in B. Braams's `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), commit ee86ee8.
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

/-- A root of a nonzero input is a root of the sampling polynomial. -/
theorem mem_roots_sampleProduct (Q : J → R[X]) {j : J} (hj : Q j ≠ 0) {z : R}
    (hz : (Q j).eval z = 0) : z ∈ (sampleProduct Q).roots := by
  rw [mem_roots (sampleProduct_ne_zero Q), IsRoot.def]
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hz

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

/-- To the right of every root of the sampling polynomial, every input has the sign of its
leading coefficient. -/
theorem sign_eval_eq_sign_leadingCoeff_of_forall_lt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, r < b) (j : J) :
    sign ((Q j).eval b) = sign (Q j).leadingCoeff := by
  by_cases hj : Q j = 0
  · simp [hj]
  exact (Q j).sign_eval_eq_sign_leadingCoeff_of_forall_mem_Ici fun z hz hz0 =>
    (hb z (Multiset.mem_toFinset.mpr (mem_roots_sampleProduct Q hj hz0))).not_ge
      (Set.mem_Ici.mp hz)

/-- To the left of every root of the sampling polynomial, every input `Q j` has the sign of
`(Q j).leadingCoeff * (-1) ^ (Q j).natDegree`. -/
theorem sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, b < r) (j : J) :
    sign ((Q j).eval b) = sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) := by
  by_cases hj : Q j = 0
  · simp [hj]
  exact (Q j).sign_eval_eq_sign_leadingCoeff_mul_of_forall_mem_Iic fun z hz hz0 =>
    (hb z (Multiset.mem_toFinset.mpr (mem_roots_sampleProduct Q hj hz0))).not_ge
      (Set.mem_Iic.mp hz)

/-- A sign condition `τ` is realized at a point of `R` if and only if it is realized at a root
of `C * derivative C`, with `C = sampleProduct Q`, or it is the sign condition of the inputs at
`+∞` (the signs of the leading coefficients) or at `-∞` (the signs of
`leadingCoeff * (-1) ^ natDegree`). -/
theorem exists_sign_eval_eq_iff (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = τ j) ↔
      (∃ r ∈ (sampleProduct Q * derivative (sampleProduct Q)).roots.toFinset,
          ∀ j, sign ((Q j).eval r) = τ j) ∨
        (∀ j, sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  -- The outer samples lie strictly beyond every root of the sampling polynomial.
  have hbound (r : R) (hr : r ∈ (sampleProduct Q).roots.toFinset) :
      |r| < (∑ y ∈ (sampleProduct Q).roots.toFinset, |y|) + 1 :=
    (single_le_sum (fun y _ => abs_nonneg y) hr).trans_lt (lt_add_one _)
  have hpos := sign_eval_eq_sign_leadingCoeff_of_forall_lt Q
    fun r hr => (abs_lt.mp (hbound r hr)).2
  have hneg := sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt Q
    fun r hr => (abs_lt.mp (hbound r hr)).1
  have hroots : (sampleProduct Q).roots.toFinset ∪
      (derivative (sampleProduct Q)).roots.toFinset ⊆
        (sampleProduct Q * derivative (sampleProduct Q)).roots.toFinset := by
    rcases eq_or_ne (derivative (sampleProduct Q)) 0 with h | h
    · rw [h, eq_C_of_derivative_eq_zero h]
      simp
    · rw [roots_mul (mul_ne_zero (sampleProduct_ne_zero Q) h), Multiset.toFinset_add]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hsign⟩ := exists_mem_signSamples_sign_eq Q x
    have hyτ (j : J) : sign ((Q j).eval y) = τ j := (hsign j).trans (hx j)
    rcases (mem_signSamples _ y).mp hy with hy | hy | rfl | rfl
    · exact Or.inl ⟨y, hroots (mem_union_left _ hy), hyτ⟩
    · exact Or.inl ⟨y, hroots (mem_union_right _ hy), hyτ⟩
    · exact Or.inr <| Or.inr fun j => (hneg j).symm.trans (hyτ j)
    · exact Or.inr <| Or.inl fun j => (hpos j).symm.trans (hyτ j)
  · rintro (⟨r, -, hr⟩ | h | h)
    · exact ⟨r, hr⟩
    · exact ⟨_, fun j => (hpos j).trans (h j)⟩
    · exact ⟨_, fun j => (hneg j).trans (h j)⟩

/-- A sign condition `τ` is realized at a point of `R` if and only if the `τ`-entry of
`fullInverse J` applied to the Tarski queries of `C * derivative C` against the products
`∏ j, Q j ^ e j`, `e : J → Fin 3`, is positive, with `C = sampleProduct Q`, or `τ` is the sign
condition of the inputs at `+∞` or at `-∞`. -/
theorem exists_sign_eval_eq_iff_tarskiQuery [DecidableEq J] (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = τ j) ↔
      0 < (fullInverse J *ᵥ fun e : J → Fin 3 =>
          (tarskiQuery (sampleProduct Q * derivative (sampleProduct Q))
            (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        (∀ j, sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  rw [exists_sign_eval_eq_iff, fullInverse_mulVec_tarskiQuery, Nat.cast_pos, signCount_pos]

end TauCeti.SignDetermination
