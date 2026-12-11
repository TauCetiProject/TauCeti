/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Ring.Semireal
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.Algebra.Polynomial.Coeff.List
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.QuadraticAlgebra.RealPolynomial
import TauCeti.Data.List.SignVariations
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Normal polynomials and sign variations of polynomials with roots in a sector

A polynomial over an ordered commutative ring is *normal* (`Polynomial.IsNormal`, Basu–Pollack–Roy,
p. 47) if its leading coefficient is positive, its coefficients `aᵢ` are nonnegative and
log-concave, `aₖ aₖ₊₂ ≤ aₖ₊₁²`, and no zero coefficient lies between two nonzero ones.
Equivalently (`Polynomial.isNormal_iff_mul_le`), `p ≠ 0`, the coefficients are nonnegative and
`aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j`. Products of normal polynomials are normal
(`Polynomial.IsNormal.mul`, Lemma 2.43), and `(X - x) A` has exactly one sign variation for normal
`A` and `x > 0` (`Polynomial.IsNormal.signVariations_X_sub_C_mul`, Proposition 2.44).

Let `R` be a real closed field and `R[i] = QuadraticAlgebra R (-1) 0`, and let `B` be the closed
sector `{z : Re z ≤ 0, (Im z)² ≤ 3 (Re z)²}` (`Polynomial.sector`). Then:

* if all roots of `T` in `R[i]` have nonpositive real part, `T` has no sign variation
  (`Polynomial.signVariations_eq_zero_of_forall_re_nonpos`, Proposition 2.39);
* a monic polynomial with all roots in `B` is normal (`Polynomial.isNormal_of_forall_mem_sector`,
  Proposition 2.40);
* if at most one root of `T`, counted with multiplicity, lies outside `B`, then the number of sign
  variations of `T` is the number of roots outside `B`
  (`Polynomial.signVariations_eq_countP_not_mem_sector`).

## Main definitions

* `Polynomial.IsNormal`: normal polynomials.
* `Polynomial.sector`: the closed sector `B` of `R[i]`.

## Main statements

* `Polynomial.isNormal_iff_mul_le`: the characterization of normality by `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ`.
* `Polynomial.IsNormal.mul`: products of normal polynomials are normal.
* `Polynomial.IsNormal.signVariations_X_sub_C_mul`: `Var((X - x) A) = 1`.
* `Polynomial.monic_induction_on_roots`: induction over the linear and irreducible quadratic
  factors of a monic polynomial over a real closed field with roots in a given set.
* `Polynomial.signVariations_eq_zero_of_forall_re_nonpos`: Proposition 2.39.
* `Polynomial.isNormal_of_forall_mem_sector`: Proposition 2.40.
* `Polynomial.signVariations_eq_countP_not_mem_sector`: Propositions 2.40 and 2.44.

## Proofs

The product of normal polynomials is normal by the Cauchy–Binet formula for `2 × 2` minors of the
product of the Toeplitz matrices of the coefficient sequences, all of whose `2 × 2` minors are
nonnegative. The algebraic closedness of `R[i]` is
`TauCeti.RealClosure.isAlgClosed_quadraticAlgebra`.

The file is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Normal.lean`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Propositions 2.39 and 2.40, Lemmas 2.41-2.43 and Proposition 2.44, pp. 47-49.
-/

public section

open Polynomial

namespace Polynomial

section SignVariations

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- A polynomial with nonnegative coefficients has no sign variation. -/
theorem signVariations_eq_zero_of_coeff_nonneg {P : R[X]} (h : ∀ i, 0 ≤ P.coeff i) :
    P.signVariations = 0 := by
  refine List.signVariations_eq_zero_of_forall_nonneg fun x hx => ?_
  obtain ⟨i, rfl⟩ := exists_eq_coeff_of_mem_coeffList hx
  exact h i

/-- If every coefficient of `P` after a positive one is nonnegative, then `P` has at most one
sign variation. -/
theorem signVariations_le_one_of_coeff {P : R[X]}
    (h : ∀ k m, k ≤ m → 0 < P.coeff k → 0 ≤ P.coeff m) : P.signVariations ≤ 1 := by
  classical
  by_cases hP : P = 0
  · simp [hP, signVariations_zero]
  by_cases hpos : ∃ k, 0 < P.coeff k
  · set K := Nat.find hpos
    have hK : K ≤ P.natDegree + 1 := by
      by_contra hc
      exact (Nat.find_spec hpos).ne' (coeff_eq_zero_of_natDegree_lt (by omega))
    have hsplit : List.range (P.natDegree + 1) =
        List.range K ++ List.range' K (P.natDegree + 1 - K) := by
      have := List.range'_append_1 (s := 0) (m := K) (n := P.natDegree + 1 - K)
      rw [List.range_eq_range', List.range_eq_range']
      simpa [Nat.add_sub_cancel' hK] using this.symm
    rw [signVariations, coeffList_of_ne_zero hP, hsplit, List.reverse_append, List.map_append,
      List.signVariations_append]
    have h1 : (List.map P.coeff (List.range' K (P.natDegree + 1 - K)).reverse).signVariations =
        0 := by
      refine List.signVariations_eq_zero_of_forall_nonneg fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_reverse, List.mem_range'_1] at hm
      exact h K m hm.1 (Nat.find_spec hpos)
    have h2 : (List.map P.coeff (List.range K).reverse).signVariations = 0 := by
      refine List.signVariations_eq_zero_of_forall_nonpos fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_reverse, List.mem_range] at hm
      exact not_lt.1 (Nat.find_min hpos hm)
    rw [h1, h2]
    split <;> omega
  · push Not at hpos
    rw [signVariations]
    refine (List.signVariations_eq_zero_of_forall_nonpos fun x hx => ?_).trans_le zero_le_one
    obtain ⟨i, rfl⟩ := exists_eq_coeff_of_mem_coeffList hx
    exact hpos i

end SignVariations

section Normal

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- A *normal* polynomial (Basu–Pollack–Roy, p. 47): positive leading coefficient, nonnegative
coefficients `aᵢ` with `aₖ aₖ₊₂ ≤ aₖ₊₁²`, and no zero coefficient between two nonzero ones. -/
def IsNormal (p : R[X]) : Prop :=
  0 < p.leadingCoeff ∧ (∀ i, 0 ≤ p.coeff i) ∧
    (∀ k, p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2) ∧
    ∀ i j h, i < j → j < h → p.coeff i ≠ 0 → p.coeff h ≠ 0 → p.coeff j ≠ 0

/-- The defining property of a normal polynomial. -/
theorem isNormal_def {p : R[X]} : IsNormal p ↔
    0 < p.leadingCoeff ∧ (∀ i, 0 ≤ p.coeff i) ∧
      (∀ k, p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2) ∧
      ∀ i j h, i < j → j < h → p.coeff i ≠ 0 → p.coeff h ≠ 0 → p.coeff j ≠ 0 :=
  Iff.rfl

/-- A normal polynomial has positive leading coefficient. -/
theorem IsNormal.leadingCoeff_pos {p : R[X]} (hp : IsNormal p) : 0 < p.leadingCoeff := hp.1

/-- A normal polynomial has nonnegative coefficients. -/
theorem IsNormal.coeff_nonneg {p : R[X]} (hp : IsNormal p) (i : ℕ) : 0 ≤ p.coeff i := hp.2.1 i

/-- A normal polynomial is nonzero. -/
theorem IsNormal.ne_zero {p : R[X]} (hp : IsNormal p) : p ≠ 0 := by
  rintro rfl
  exact hp.1.ne' leadingCoeff_zero

/-- Nonnegative coefficients with `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for `i ≤ j`: normality without the
condition `p ≠ 0`. -/
private def MulLe (p : R[X]) : Prop :=
  (∀ i, 0 ≤ p.coeff i) ∧ ∀ i j, i ≤ j → p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j

/-- **Normality by the inequalities `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ`**: `p` is normal exactly when `p ≠ 0`, its
coefficients are nonnegative, and `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j`. -/
theorem isNormal_iff_mul_le [IsStrictOrderedRing R] {p : R[X]} :
    IsNormal p ↔ p ≠ 0 ∧ (∀ i, 0 ≤ p.coeff i) ∧
      ∀ i j, i ≤ j → p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j := by
  constructor
  · rintro ⟨hlc, h0, hlog, hint⟩
    refine ⟨fun hp => by simp [hp] at hlc, h0, fun i j hij => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction n with
    | zero => rw [add_zero, mul_comm]
    | succ n ih =>
      by_cases hi : p.coeff i = 0
      · rw [hi, zero_mul]; exact mul_nonneg (h0 _) (h0 _)
      by_cases hj : p.coeff (i + (n + 1) + 1) = 0
      · rw [hj, mul_zero]; exact mul_nonneg (h0 _) (h0 _)
      have hm : 0 < p.coeff (i + n + 1) :=
        (h0 _).lt_of_ne (hint i _ _ (by omega) (by omega) hi hj).symm
      have hn : 0 < p.coeff (i + n) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact (h0 _).lt_of_ne (Ne.symm (by simpa using hi))
        · exact (h0 _).lt_of_ne (hint i _ _ (by omega) (by omega) hi hj).symm
      have h1 := ih (by omega)
      have h2 := hlog (i + n)
      rw [show i + n + 2 = i + (n + 1) + 1 by omega, show i + n + 1 = i + (n + 1) by omega] at h2
      rw [show i + n + 1 = i + (n + 1) by omega] at h1
      refine le_of_mul_le_mul_left ?_ hn
      nlinarith [h0 i, h0 (i + (n + 1)), h0 (i + 1)]
  · rintro ⟨hp, h0, hle⟩
    refine ⟨(h0 p.natDegree).lt_of_ne (leadingCoeff_ne_zero.2 hp).symm, h0,
      fun k => by simpa [sq] using hle k (k + 1) (by omega), fun i j h hij hjh hi hh => ?_⟩
    -- `0 < aᵢ a_h ≤ aᵢ₊₁ a_{h-1}` gives `aᵢ₊₁ ≠ 0`; step from `i` towards `j`.
    have step (i : ℕ) (hih : i + 1 < h) (hi : p.coeff i ≠ 0) : p.coeff (i + 1) ≠ 0 := by
      intro h1
      have := hle i (h - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), h1, zero_mul] at this
      have := mul_pos ((h0 i).lt_of_ne (Ne.symm hi)) ((h0 h).lt_of_ne (Ne.symm hh))
      linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i with
    | zero => simpa using step i (by omega) hi
    | succ d ih =>
      have := ih (i + 1) (step i (by omega) hi) (by omega) (by omega)
      rwa [show i + 1 + d + 1 = i + (d + 1) + 1 by omega] at this

/-- The coefficients of `p` extended by zero to negative indices. -/
private noncomputable def cz (p : R[X]) (n : ℤ) : R := if 0 ≤ n then p.coeff n.toNat else 0

omit [LinearOrder R] in
private theorem cz_of_neg (p : R[X]) {n : ℤ} (hn : n < 0) : cz p n = 0 := by
  simp [cz, not_le.2 hn]

omit [LinearOrder R] in
private theorem cz_natCast (p : R[X]) (n : ℕ) : cz p n = p.coeff n := by
  simp [cz]

private theorem cz_nonneg {p : R[X]} (hp : MulLe p) (n : ℤ) : 0 ≤ cz p n := by
  unfold cz
  split
  · exact hp.1 _
  · exact le_rfl

/-- The defining inequality of `MulLe`, for integer indices. -/
private theorem MulLe.cz_step [IsStrictOrderedRing R] {p : R[X]} (hp : MulLe p) {i j : ℤ}
    (hij : i ≤ j) :
    cz p i * cz p (j + 1) ≤ cz p (i + 1) * cz p j := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [cz_of_neg p hi, zero_mul]
    exact mul_nonneg (cz_nonneg hp _) (cz_nonneg hp _)
  · lift i to ℕ using hi
    lift j to ℕ using (Int.natCast_nonneg i).trans hij
    have e (k : ℕ) : cz p ((k : ℤ) + 1) = p.coeff (k + 1) := by
      exact_mod_cast cz_natCast p (k + 1)
    rw [e, e, cz_natCast, cz_natCast]
    exact hp.2 i j (by exact_mod_cast hij)

/-- Under `MulLe`, `a_α a_δ ≤ a_β a_γ` whenever `α ≤ β, γ` and `α + δ = β + γ`. -/
private theorem MulLe.cz_le [IsStrictOrderedRing R] {p : R[X]} (hp : MulLe p) :
    ∀ (n : ℕ) {α β γ δ : ℤ}, β - α = n → α ≤ γ → α + δ = β + γ →
      cz p α * cz p δ ≤ cz p β * cz p γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β γ δ hn hαγ hsum
  rcases eq_or_lt_of_le (Int.natCast_nonneg n) with h0 | hpos
  · have hβ : β = α := by omega
    subst hβ
    have hδ : δ = γ := by omega
    rw [hδ]
  rcases le_or_gt β γ with hβγ | hγβ
  · have h1 := hp.cz_step (i := α) (j := δ - 1) (by omega)
    have h2 := ih (n - 1) (by omega) (α := α + 1) (β := β) (γ := γ) (δ := δ - 1) (by omega)
      (by omega) (by omega)
    rw [sub_add_cancel] at h1
    exact h1.trans h2
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, γ - α = m := ⟨(γ - α).toNat, by omega⟩
    have := ih m (by omega) (α := α) (β := γ) (γ := β) (δ := δ) hm (by omega) (by omega)
    rwa [mul_comm (cz p γ)] at this

omit [LinearOrder R] in
/-- The coefficients of a product as a convolution over the integers: for any finite set `S`
containing `[t, k + t]`, `(p q)ₖ = ∑_{u ∈ S} p_{k+t-u} q_{u-t}`. -/
private theorem cz_mul (p q : R[X]) (k t : ℤ) {S : Finset ℤ} (hS : Finset.Icc t (k + t) ⊆ S) :
    ∑ u ∈ S, cz p (k + t - u) * cz q (u - t) = cz (p * q) k := by
  rw [← Finset.sum_subset hS fun u _ hu => by
    rcases lt_or_ge u t with h | h
    · rw [cz_of_neg q (by omega), mul_zero]
    · rw [cz_of_neg p (by simp only [Finset.mem_Icc] at hu; omega), zero_mul]]
  rcases lt_or_ge k 0 with hk | hk
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, cz_of_neg _ hk]
  lift k to ℕ using hk
  rw [cz_natCast, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_nbij' (fun u => (k + t - u).toNat) (fun i => (k : ℤ) + t - i) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    have h1 : k + t - u = ((k + t - u).toNat : ℤ) := by omega
    have h2 : u - t = ((k - (k + t - u).toNat : ℕ) : ℤ) := by omega
    rw [h1, h2, cz_natCast, cz_natCast]
    simp only [Int.toNat_natCast]

/-- The product of two polynomials with `MulLe` has `MulLe` (Basu–Pollack–Roy, Lemma 2.43). -/
private theorem MulLe.mul [IsStrictOrderedRing R] {p q : R[X]} (hp : MulLe p) (hq : MulLe q) :
    MulLe (p * q) := by
  refine ⟨coeff_mul_nonneg hp.1 hq.1, fun i j hij => ?_⟩
  set S := Finset.Icc (0 : ℤ) (j + 1)
  have e (k : ℕ) : cz (p * q) ((k : ℤ) + 1) = (p * q).coeff (k + 1) := by
    exact_mod_cast cz_natCast (p * q) (k + 1)
  have c1 := cz_mul p q ((i : ℤ) + 1) 0 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  have c2 := cz_mul p q (j : ℤ) 1 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  have c3 := cz_mul p q (i : ℤ) 1 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  have c4 := cz_mul p q ((j : ℤ) + 1) 0 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  rw [e] at c1 c4
  rw [cz_natCast] at c2 c3
  have key := Finset.sum_mul_sum_sub_sum_mul_sum_nonneg S (fun u => cz p ((i : ℤ) + 1 - u))
    (fun w => cz p ((j : ℤ) + 1 - w)) (fun u => cz q u) (fun u => cz q (u - 1))
    (fun u w huw => sub_nonneg.2 (hp.cz_le ((w - u).toNat) (α := i + 1 - w) (β := i + 1 - u)
      (γ := j + 1 - w) (δ := j + 1 - u) (by omega) (by omega) (by ring)))
    (fun u w huw => sub_nonneg.2 (by
      rw [mul_comm (cz q w)]
      exact hq.cz_le 1 (α := u - 1) (β := u) (γ := w - 1) (δ := w) (by omega) (by omega)
        (by ring)))
  simp only [add_zero, sub_zero] at c1 c4
  simp only [c1, c2, c3, c4] at key
  linarith

/-- `MulLe` needs to be checked only for `j + 1 ≤ natDegree`. -/
private theorem mulLe_of_le_natDegree [IsStrictOrderedRing R] {p : R[X]} (h0 : ∀ i, 0 ≤ p.coeff i)
    (h : ∀ i j, i ≤ j → j + 1 ≤ p.natDegree →
      p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j) : MulLe p := by
  refine ⟨h0, fun i j hij => ?_⟩
  by_cases hj : j + 1 ≤ p.natDegree
  · exact h i j hij hj
  · rw [coeff_eq_zero_of_natDegree_lt (n := j + 1) (by omega), mul_zero]
    exact mul_nonneg (h0 _) (h0 _)

private theorem mulLe_one [IsStrictOrderedRing R] : MulLe (1 : R[X]) :=
  mulLe_of_le_natDegree (fun i => by rw [coeff_one]; split <;> simp) fun i j _ hj => by
    simp at hj

/-- `X - r` has `MulLe` for `r ≤ 0` (Basu–Pollack–Roy, Lemma 2.41, p. 48). -/
private theorem mulLe_X_sub_C [IsStrictOrderedRing R] {r : R} (hr : r ≤ 0) : MulLe (X - C r) := by
  have h0 (i : ℕ) : 0 ≤ (X - C r : R[X]).coeff i := by
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> linarith
  refine mulLe_of_le_natDegree h0 fun i j hij hj => ?_
  have : j = 0 := by
    have := natDegree_X_sub_C_le r (R := R)
    omega
  subst this
  obtain rfl : i = 0 := by omega
  rw [mul_comm]

omit [LinearOrder R] in
/-- The coefficients of the quadratic `X² - 2s X + c`. -/
theorem coeff_X_sq_sub_C_mul_X_add_C (s c : R) (i : ℕ) :
    (X ^ 2 - C (2 * s) * X + C c : R[X]).coeff i =
      if i = 0 then c else if i = 1 then -(2 * s) else if i = 2 then 1 else 0 := by
  rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
  rcases i with _ | _ | _ | i <;> simp

/-- `X² - 2s X + (s² + t²)` with `s ≤ 0`, `t² ≤ 3 s²` has `MulLe` (Basu–Pollack–Roy, Lemma 2.42). -/
private theorem mulLe_quadratic [IsStrictOrderedRing R] {s t : R} (hs : s ≤ 0)
    (ht : t ^ 2 ≤ 3 * s ^ 2) :
    MulLe (X ^ 2 - C (2 * s) * X + C (s ^ 2 + t ^ 2) : R[X]) := by
  have hc := coeff_X_sq_sub_C_mul_X_add_C s (s ^ 2 + t ^ 2)
  have hdeg : (X ^ 2 - C (2 * s) * X + C (s ^ 2 + t ^ 2) : R[X]).natDegree ≤ 2 := by
    compute_degree
  refine mulLe_of_le_natDegree (fun i => ?_) fun i j hij hj => ?_
  · rw [hc]
    split_ifs <;> nlinarith
  · have hj2 : j ≤ 1 := by omega
    interval_cases j <;> interval_cases i <;> simp only [hc] <;> norm_num <;> nlinarith

omit [LinearOrder R] in
private theorem coeff_X_sub_C_mul_eq_cz (y : R) (A : R[X]) (k : ℕ) :
    ((X - C y) * A).coeff k = cz A ((k : ℤ) - 1) - y * A.coeff k := by
  rw [sub_mul, coeff_sub, coeff_C_mul]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, cz_of_neg A (by norm_num)]
  · rw [coeff_X_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, cz_natCast]

/-- If `A` has `MulLe` and `y > 0`, then `(X - y) A` has at most one sign variation. -/
private theorem MulLe.signVariations_X_sub_C_mul_le_one [IsStrictOrderedRing R] {A : R[X]}
    (hA : MulLe A) {y : R} (hy : 0 < y) : ((X - C y) * A).signVariations ≤ 1 := by
  refine signVariations_le_one_of_coeff fun k m hkm hk => ?_
  rw [coeff_X_sub_C_mul_eq_cz] at hk ⊢
  rw [← cz_natCast] at hk ⊢
  have h1 := hA.cz_le 1 (α := (k : ℤ) - 1) (β := k) (γ := (m : ℤ) - 1) (δ := m) (by ring)
    (by omega) (by ring)
  have h2 := cz_nonneg hA (k : ℤ)
  have h3 := cz_nonneg hA ((m : ℤ) - 1)
  have h5 : 0 < cz A ((k : ℤ) - 1) := by nlinarith
  nlinarith [cz_nonneg hA (m : ℤ)]

/-- **The product of normal polynomials is normal** (Basu–Pollack–Roy, Lemma 2.43, p. 48). -/
theorem IsNormal.mul [IsStrictOrderedRing R] {p q : R[X]} (hp : IsNormal p) (hq : IsNormal q) :
    IsNormal (p * q) := by
  obtain ⟨hp0, hp'⟩ := isNormal_iff_mul_le.1 hp
  obtain ⟨hq0, hq'⟩ := isNormal_iff_mul_le.1 hq
  exact isNormal_iff_mul_le.2 ⟨mul_ne_zero hp0 hq0, MulLe.mul hp' hq'⟩

/-- `1` is normal. -/
theorem isNormal_one [IsStrictOrderedRing R] : IsNormal (1 : R[X]) :=
  isNormal_iff_mul_le.2 ⟨one_ne_zero, mulLe_one⟩

/-- `X - r` is normal for `r ≤ 0` (Basu–Pollack–Roy, Lemma 2.41, p. 48). -/
theorem isNormal_X_sub_C [IsStrictOrderedRing R] {r : R} (hr : r ≤ 0) : IsNormal (X - C r) :=
  isNormal_iff_mul_le.2 ⟨X_sub_C_ne_zero r, mulLe_X_sub_C hr⟩

/-- A quadratic `X² - 2s X + (s² + t²)` with `s ≤ 0` and `t² ≤ 3 s²`, that is, with roots
`s ± t i` in the sector `B`, is normal (Basu–Pollack–Roy, Lemma 2.42, p. 48). -/
theorem isNormal_quadratic [IsStrictOrderedRing R] {s t : R} (hs : s ≤ 0)
    (ht : t ^ 2 ≤ 3 * s ^ 2) :
    IsNormal (X ^ 2 - C (2 * s) * X + C (s ^ 2 + t ^ 2) : R[X]) := by
  refine isNormal_iff_mul_le.2 ⟨Monic.ne_zero ?_, mulLe_quadratic hs ht⟩
  monicity!

/-- A normal polynomial has no sign variation. -/
theorem IsNormal.signVariations_eq_zero {p : R[X]} (hp : IsNormal p) :
    p.signVariations = 0 :=
  signVariations_eq_zero_of_coeff_nonneg hp.coeff_nonneg

/-- **One sign variation.** If `A` is normal and `x > 0`, then `(X - x) A` has exactly one sign
variation (Basu–Pollack–Roy, Proposition 2.44, p. 49). -/
theorem IsNormal.signVariations_X_sub_C_mul [IsStrictOrderedRing R] {A : R[X]} (hA : IsNormal A)
    {x : R} (hx : 0 < x) : ((X - C x) * A).signVariations = 1 := by
  have hne : (X - C x) * A ≠ 0 := mul_ne_zero (X_sub_C_ne_zero x) hA.ne_zero
  have hge : 0 < ((X - C x) * A).signVariations :=
    lt_of_lt_of_le (Multiset.countP_pos.2 ⟨x, (mem_roots hne).2 (by simp), hx⟩)
      (roots_countP_pos_le_signVariations _)
  have hle := MulLe.signVariations_X_sub_C_mul_le_one (isNormal_iff_mul_le.1 hA).2 hx
  omega

end Normal

section RealClosed

variable {R : Type*} [Field R]

variable [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

open scoped TauCeti.RealClosure

/-- **Induction on the roots in `R[i]`.** Let `S ⊆ R[i]` and let `P` be a property of
polynomials over a real closed field `R` that holds for `1`, is closed under products, and holds
for `X - r` with `r ∈ S` and for `X² - 2 Re(z) X + |z|²` with `z ∈ S \ R`. Then `P` holds for
every monic polynomial all of whose roots in `R[i]` lie in `S`. -/
theorem monic_induction_on_roots {P : R[X] → Prop} {S : Set (QuadraticAlgebra R (-1) 0)}
    {T : R[X]} (hT : T.Monic)
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∈ S)
    (one : P 1) (mul : ∀ p q, P p → P q → P (p * q))
    (lin : ∀ r : R, algebraMap R (QuadraticAlgebra R (-1) 0) r ∈ S → P (X - C r))
    (quad : ∀ z ∈ S, z.im ≠ 0 → P (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2))) :
    P T := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  induction hn : T.natDegree using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rwa [hT.natDegree_eq_zero.1 hn]
  have hTmap : T.map ι ≠ 0 := (hT.map ι).ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (T.map ι) (by
    rw [degree_map, degree_eq_natDegree hT.ne_zero, hn]
    exact_mod_cast hpos.ne')
  have hzr : z ∈ (T.map ι).roots := (mem_roots hTmap).2 hz
  have descend : ∀ D : R[X], D.Monic → 0 < D.natDegree → P D → D ∣ T → P T := by
    intro D hD hDpos hPD ⟨T₁, hT₁⟩
    have hT₁m : T₁.Monic := hD.of_mul_monic_left (hT₁ ▸ hT)
    have hdeg : T₁.natDegree < n := by
      rw [← hn, hT₁, hD.natDegree_mul hT₁m]
      omega
    have hroots : ∀ w ∈ (T₁.map ι).roots, w ∈ S := fun w hw => h w (by
      rw [mem_roots hTmap, IsRoot, hT₁, Polynomial.map_mul, eval_mul,
        ((mem_roots (hT₁m.map ι).ne_zero).1 hw), mul_zero])
    rw [hT₁]
    exact mul _ _ hPD (ih _ hdeg hT₁m hroots rfl)
  by_cases him : z.im = 0
  · have hzx : ι z.re = z := QuadraticAlgebra.algebraMap_re_of_im_eq_zero him
    exact descend _ (monic_X_sub_C _) (by simp) (lin _ (hzx ▸ h z hzr))
      (dvd_iff_isRoot.2 (QuadraticAlgebra.isRoot_re_of_isRoot_map hz him))
  · refine descend _ ?_ ?_ (quad z (h z hzr) him)
      (QuadraticAlgebra.X_sq_sub_C_mul_X_add_C_dvd_of_isRoot_map hz him)
    · monicity!
    · have : (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : R[X]).natDegree = 2 := by
        compute_degree!
      omega

/-- The closed sector `B = {z ∈ R[i] : Re z ≤ 0, (Im z)² ≤ 3 (Re z)²}` of half-angle `π/3` about
the negative real axis (Basu–Pollack–Roy, Proposition 2.40, p. 48). -/
def sector : Set (QuadraticAlgebra R (-1) 0) := {z | z.re ≤ 0 ∧ z.im ^ 2 ≤ 3 * z.re ^ 2}

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- Membership in the sector `B`. -/
@[simp]
theorem mem_sector {z : QuadraticAlgebra R (-1) 0} :
    z ∈ sector ↔ z.re ≤ 0 ∧ z.im ^ 2 ≤ 3 * z.re ^ 2 :=
  Iff.rfl

/-- A monic polynomial over a real closed field all of whose roots in `R[i]` have nonpositive
real part has nonnegative coefficients. -/
theorem coeff_nonneg_of_forall_re_nonpos {T : R[X]} (hT : T.Monic)
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z.re ≤ 0) (i : ℕ) :
    0 ≤ T.coeff i := by
  refine monic_induction_on_roots (P := fun p => ∀ i, 0 ≤ p.coeff i) (S := {z | z.re ≤ 0}) hT h
    isNormal_one.coeff_nonneg (fun p q hp hq => coeff_mul_nonneg hp hq) (fun r hr => ?_)
    (fun z hz _ => ?_) i
  · exact (isNormal_X_sub_C (by simpa using hr)).coeff_nonneg
  · intro i
    have : z.re ≤ 0 := hz
    rw [coeff_X_sq_sub_C_mul_X_add_C]
    split_ifs <;> nlinarith

/-- A monic polynomial over a real closed field all of whose roots in `R[i]` lie in the sector
`B` is normal (Basu–Pollack–Roy, Proposition 2.40, p. 48). -/
theorem isNormal_of_forall_mem_sector {T : R[X]} (hT : T.Monic)
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∈ sector) :
    IsNormal T :=
  monic_induction_on_roots hT h isNormal_one (fun _ _ => IsNormal.mul)
    (fun _ hr => isNormal_X_sub_C (by simpa [mem_sector] using hr.1))
    (fun z (hz : z ∈ sector) _ => isNormal_quadratic hz.1 hz.2)

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- A nonzero polynomial over a field is its leading coefficient times a monic polynomial with the
same roots in every domain `A` it maps to. -/
theorem exists_monic_eq_C_leadingCoeff_mul {A : Type*} [CommRing A] [IsDomain A] (f : R →+* A)
    {T : R[X]} (hT : T ≠ 0) :
    ∃ T' : R[X], T'.Monic ∧ T = C T.leadingCoeff * T' ∧ (T'.map f).roots = (T.map f).roots := by
  have hc : T.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hT
  refine ⟨C T.leadingCoeff⁻¹ * T, monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc),
    by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul], ?_⟩
  rw [Polynomial.map_mul, map_C, roots_C_mul _ ((map_ne_zero_iff f f.injective).2 (inv_ne_zero hc))]

/-- **No sign variation** (Basu–Pollack–Roy, Proposition 2.39, p. 47). If all roots in `R[i]`
of a polynomial `T` over a real closed field have nonpositive real part, then `T` has no sign
variation. -/
theorem signVariations_eq_zero_of_forall_re_nonpos {T : R[X]}
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z.re ≤ 0) :
    T.signVariations = 0 := by
  by_cases hT : T = 0
  · simp [hT, signVariations_zero]
  obtain ⟨T', hT', hTT', hroots⟩ :=
    exists_monic_eq_C_leadingCoeff_mul (algebraMap R (QuadraticAlgebra R (-1) 0)) hT
  rw [hTT', signVariations_C_mul _ (leadingCoeff_ne_zero.2 hT)]
  exact signVariations_eq_zero_of_coeff_nonneg
    (coeff_nonneg_of_forall_re_nonpos hT' (hroots ▸ h))

/-- A polynomial over a real closed field all of whose roots in `R[i]` lie in the sector `B` has
no sign variation. -/
theorem signVariations_eq_zero_of_forall_mem_sector {T : R[X]}
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∈ sector) :
    T.signVariations = 0 :=
  signVariations_eq_zero_of_forall_re_nonpos fun z hz => (h z hz).1

open scoped Classical in
/-- **One sign variation** (Basu–Pollack–Roy, Propositions 2.40 and 2.44, pp. 48–49). If all
roots in `R[i]` of a polynomial `T` over a real closed field, except at most one counted with
multiplicity, lie in the sector `B`, then the number of sign variations of `T` is the number of
roots outside `B`. For `T = 0` both numbers are `0`. -/
theorem signVariations_eq_countP_not_mem_sector {T : R[X]}
    (h : (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (· ∉ sector) ≤ 1) :
    T.signVariations =
      (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (· ∉ sector) := by
  by_cases hT : T = 0
  · simp [hT]
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [h0]
    exact signVariations_eq_zero_of_forall_mem_sector fun z hz =>
      by_contra fun hz' => (Multiset.countP_pos.2 ⟨z, hz, hz'⟩).ne' h0
  rw [h1]
  obtain ⟨y, hy, hyB⟩ := Multiset.countP_pos.1 (h1 ▸ Nat.one_pos)
  have hTmap : T.map ι ≠ 0 := (Polynomial.map_ne_zero hT)
  -- the root outside the sector is real: otherwise it and its conjugate are two roots outside
  have him : y.im = 0 := by
    by_contra him
    have hsyB : star y ∉ sector := by simpa [mem_sector] using hyB
    have hle := Multiset.filter_le_filter (· ∉ sector)
      (QuadraticAlgebra.pair_star_le_roots_map hT ((mem_roots hTmap).1 hy) him)
    rw [Multiset.filter_eq_self.2 (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        forall_eq_or_imp, forall_eq]
      exact ⟨hyB, hsyB⟩)] at hle
    have hcard := Multiset.card_le_card hle
    rw [← Multiset.countP_eq_card_filter, h1, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton] at hcard
    omega
  have hyx : ι y.re = y := QuadraticAlgebra.algebraMap_re_of_im_eq_zero him
  have hr : 0 < y.re := by
    by_contra hr
    exact hyB ⟨not_lt.1 hr, by rw [him, zero_pow two_ne_zero]; positivity⟩
  have hroot : T.IsRoot y.re :=
    QuadraticAlgebra.isRoot_re_of_isRoot_map ((mem_roots hTmap).1 hy) him
  set A := T /ₘ (X - C y.re)
  have hTA : (X - C y.re) * A = T := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hA : A ≠ 0 := by rintro hA; rw [hA, mul_zero] at hTA; exact hT hTA.symm
  have hrootsT : (T.map ι).roots = y ::ₘ (A.map ι).roots := by
    rw [← hTA, Polynomial.map_mul, roots_mul (by rw [← Polynomial.map_mul, hTA]; exact hTmap),
      Polynomial.map_sub, map_X, map_C, roots_X_sub_C, hyx, Multiset.singleton_add]
  have hAB : ∀ z ∈ (A.map ι).roots, z ∈ sector := fun z hz => by_contra fun hzB => by
    rw [hrootsT, Multiset.countP_cons_of_pos (p := fun x => x ∉ sector) _ hyB] at h1
    have : 0 < (A.map ι).roots.countP (· ∉ sector) := Multiset.countP_pos.2 ⟨z, hz, hzB⟩
    omega
  obtain ⟨A', hA', hAA', hrootsA⟩ := exists_monic_eq_C_leadingCoeff_mul ι hA
  rw [← hTA, hAA', mul_left_comm, signVariations_C_mul _ (leadingCoeff_ne_zero.2 hA)]
  exact (isNormal_of_forall_mem_sector hA' (hrootsA ▸ hAB)).signVariations_X_sub_C_mul hr

end RealClosed

end Polynomial
