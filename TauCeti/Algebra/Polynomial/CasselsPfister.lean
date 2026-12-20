/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.RingTheory.Localization.SumsOfSquares

/-!
# The Cassels–Pfister theorem for sums of squares

Let `F` be a field. A polynomial `p ∈ F[X]` that is a sum of `n` squares in `F(X)` is a sum of `n`
squares in `F[X]`. This is the Cassels–Pfister theorem for the quadratic form `⟨1, …, 1⟩`; there is
no condition on the characteristic of `F`. As a consequence, if `2 ≠ 0` in `F`, then `X² + a` is a
sum of `m + 1` squares in `F(X)` exactly when `a` or `-1` is a sum of `m` squares in `F`.

A family indexed by a finite type `ι` is called anisotropic here if `∑ i, xᵢ² = 0` with `xᵢ ∈ F`
only for `x = 0`. In that case the degree of `∑ i, gᵢ²` is at least twice the degree of each
polynomial `gᵢ`, and the theorem is proved by descent on the degree of a common denominator. In the
other case every polynomial is a sum of squares indexed by `ι` if `2 ≠ 0`, and the theorem follows
from unique factorization if `2 = 0`, as a sum of squares is then a square.

## Main results

* `Polynomial.natDegree_le_of_natDegree_sum_sq_le`: the degree bound in the anisotropic case.
* `Polynomial.exists_algebraMap_eq_sum_sq_iff`: the **Cassels–Pfister theorem** for sums of squares.
* `Polynomial.exists_X_sq_add_C_eq_sum_sq_iff`: **Cassels' lemma** on `X² + a`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Proposition 6.4.7,
  pp. 116–117.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS, 2008, Theorem 17.3, p. 71.
* The descent is adapted from B. Braams, `lean-POLY`, `POLY/Positivity/CasselsPfister.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace Polynomial

variable {ι : Type*} [Fintype ι]

/-- Suppose that a sum of squares indexed by `ι` vanishes in `R` only if all its terms vanish. If
the sum of squares of the polynomials `gᵢ ∈ R[X]` has degree at most `2 * n`, then every `gᵢ` has
degree at most `n`. -/
theorem natDegree_le_of_natDegree_sum_sq_le {R : Type*} [CommSemiring R]
    (hR : ∀ x : ι → R, ∑ i, x i ^ 2 = 0 → x = 0) {g : ι → R[X]} {n : ℕ}
    (h : (∑ i, g i ^ 2).natDegree ≤ 2 * n) (i : ι) : (g i).natDegree ≤ n := by
  -- Let `d` be the largest degree; the coefficient of degree `2 d` of the sum is `∑ j, cⱼ²`, where
  -- `cⱼ` is the coefficient of degree `d` of `gⱼ`.
  set d := Finset.univ.sup fun j ↦ (g j).natDegree with hd
  have hle (j : ι) : (g j).natDegree ≤ d :=
    Finset.le_sup (f := fun j ↦ (g j).natDegree) (Finset.mem_univ j)
  refine (hle i).trans (not_lt.1 fun hlt ↦ ?_)
  have hc : ∑ j, (g j).coeff d ^ 2 = 0 := by
    simp only [← coeff_pow_of_natDegree_le (hle _), ← finsetSum_coeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    fun j ↦ (g j).natDegree
  have h0 : (g j).leadingCoeff = 0 := by
    rw [leadingCoeff, ← hj, ← hd]
    exact congrFun (hR _ hc) j
  rw [leadingCoeff_eq_zero.1 h0, natDegree_zero] at hj
  omega

/-- If a sum of squares indexed by `ι` vanishes in `R` only if all its terms vanish, then the same
holds in `R[X]`. -/
theorem eq_zero_of_sum_sq_eq_zero {R : Type*} [CommSemiring R]
    (hR : ∀ x : ι → R, ∑ i, x i ^ 2 = 0 → x = 0) {g : ι → R[X]} (h : ∑ i, g i ^ 2 = 0) :
    g = 0 := by
  have hC (i : ι) : g i = C ((g i).coeff 0) :=
    eq_C_of_natDegree_le_zero (natDegree_le_of_natDegree_sum_sq_le hR (by simp [h]) i)
  have h0 := hR (fun i ↦ (g i).coeff 0) <| by
    simpa only [finsetSum_coeff, coeff_zero, sq, mul_coeff_zero] using congrArg (·.coeff 0) h
  funext i
  rw [hC i, congrFun h0 i, Pi.zero_apply, C_0, Pi.zero_apply]

variable {F : Type*} [Field F]

/-- In characteristic two, a polynomial `p` with `p f² = ∑ i, gᵢ²` for some `f ≠ 0` is a square: a
sum of squares is then a square. -/
private theorem exists_eq_sq_of_mul_sq_eq_sum_sq [CharP F 2] {p f : F[X]} (hf : f ≠ 0)
    {g : ι → F[X]} (h : p * f ^ 2 = ∑ i, g i ^ 2) : ∃ q : F[X], p = q ^ 2 := by
  rw [← CharTwo.sum_sq] at h
  obtain ⟨q, hq⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1
    (Dvd.intro_left p h)
  exact ⟨q, mul_right_cancel₀ (pow_ne_zero 2 hf) (by rw [h, hq]; ring)⟩

/-- One step of the descent: a common denominator `f` of positive degree is replaced by one of
smaller degree. -/
private theorem exists_natDegree_lt_of_mul_sq_eq_sum_sq {p f : F[X]} {g : ι → F[X]}
    (hf : 0 < f.natDegree) (h : p * f ^ 2 = ∑ i, g i ^ 2) :
    ∃ f' : F[X], f' ≠ 0 ∧ f'.natDegree < f.natDegree ∧
      ∃ g' : ι → F[X], p * f' ^ 2 = ∑ i, g' i ^ 2 := by
  classical
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  -- Divide `g` by `f` with quotient `y` and remainder `r`.
  set y : ι → F[X] := fun i ↦ g i / f
  set r : ι → F[X] := fun i ↦ g i % f
  have h' : p * f ^ 2 = f ^ 2 * ∑ i, y i ^ 2 + 2 * f * 1 * ∑ i, y i * r i +
      1 ^ 2 * ∑ i, r i ^ 2 := by
    rw [h, ← TauCeti.sum_mul_add_mul_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_mul, EuclideanDomain.div_add_mod]
  by_cases hr : ∑ i, r i ^ 2 = 0
  · -- `1` is a denominator.
    by_cases hF : ∀ x : ι → F, ∑ i, x i ^ 2 = 0 → x = 0
    swap
    · -- If `∑ i, xᵢ² = 0` with `xⱼ ≠ 0`, then `p` is a square in characteristic two, and
      -- otherwise every polynomial is a sum of squares indexed by `ι`.
      push Not at hF
      obtain ⟨x, hx, hx0⟩ := hF
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
      refine ⟨1, one_ne_zero, by simpa using hf, ?_⟩
      simp only [one_pow, mul_one]
      by_cases h2 : (2 : F) = 0
      · have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
        obtain ⟨q, rfl⟩ := exists_eq_sq_of_mul_sq_eq_sum_sq hf0 h
        exact ⟨Pi.single j q, by simp [sq, Pi.single_apply]⟩
      refine TauCeti.exists_eq_sum_sq_of_sum_sq_eq_zero (x := fun i ↦ C (x i)) (j := j) ?_ ?_ p
      · simp only [← C_pow, ← map_sum, hx, C_0]
      · rw [← C_ofNat, ← C_mul]
        exact (mul_ne_zero h2 hj).isUnit.map C
    -- Otherwise `f` divides `g`.
    have hr0 (i : ι) : r i = 0 := congrFun (eq_zero_of_sum_sq_eq_zero hF hr) i
    refine ⟨1, one_ne_zero, by simpa using hf, y, mul_right_cancel₀ (pow_ne_zero 2 hf0) ?_⟩
    rw [hr] at h'
    simp only [hr0, mul_zero, Finset.sum_const_zero, add_zero] at h'
    linear_combination h'
  -- Otherwise reflect `g / f` in the hyperplane orthogonal to `r`.
  set Y := ∑ i, y i ^ 2
  set f' := (p - Y) * f - 2 * ∑ i, y i * r i with hf'
  have key : f * f' = ∑ i, r i ^ 2 := by rw [hf']; linear_combination h'
  have hf'0 : f' ≠ 0 := fun h0 ↦ hr (by rw [← key, h0, mul_zero])
  refine ⟨f', hf'0, ?_, fun i ↦ f' * y i + (-(p - Y)) * r i, ?_⟩
  · have hle : (∑ i, r i ^ 2).natDegree ≤ 2 * (f.natDegree - 1) :=
      natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_pow_le_of_le 2 <|
        Nat.le_sub_one_of_lt (natDegree_mod_lt (g i) hf.ne')
    rw [← key, natDegree_mul hf0 hf'0] at hle
    omega
  · rw [TauCeti.sum_mul_add_mul_sq]
    linear_combination (p - Y) ^ 2 * key

/-- The Cassels–Pfister theorem with a common denominator, by descent on its degree. -/
private theorem exists_eq_sum_sq_of_mul_sq_eq_sum_sq {p f : F[X]} (hf : f ≠ 0) {g : ι → F[X]}
    (h : p * f ^ 2 = ∑ i, g i ^ 2) : ∃ w : ι → F[X], p = ∑ i, w i ^ 2 := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f g with
  | _ d ih =>
  subst hd
  rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
  · -- `f` is a nonzero constant.
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hd
    have hc : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ (C_ne_zero.1 hf), C_1]
    refine ⟨fun i ↦ g i * C c⁻¹, ?_⟩
    simp only [mul_pow, ← Finset.sum_mul, ← h]
    rw [mul_assoc, ← mul_pow, hc, one_pow, mul_one]
  · obtain ⟨f', hf', hlt, g', hg'⟩ := exists_natDegree_lt_of_mul_sq_eq_sum_sq hd h
    exact ih _ hlt hf' hg' rfl

variable {K : Type*} [CommRing K] [Algebra F[X] K] [IsFractionRing F[X] K]

/-- The **Cassels–Pfister theorem** for sums of squares: a polynomial over a field `F` is a sum of
squares indexed by the finite type `ι` in the field of rational functions `F(X)` exactly when it
is one in `F[X]`. -/
theorem exists_algebraMap_eq_sum_sq_iff {p : F[X]} :
    (∃ v : ι → K, algebraMap F[X] K p = ∑ i, v i ^ 2) ↔ ∃ w : ι → F[X], p = ∑ i, w i ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦
    ⟨fun i ↦ algebraMap F[X] K (w i), by simp only [hw, map_sum, map_pow]⟩⟩
  obtain ⟨f, hf, g, hg⟩ :=
    (IsLocalization.exists_algebraMap_eq_sum_sq_iff (nonZeroDivisors F[X])).1 h
  exact exists_eq_sum_sq_of_mul_sq_eq_sum_sq (nonZeroDivisors.ne_zero hf) hg

/-- **Cassels' lemma**: let `F` be a field with `2 ≠ 0`. Then `X² + a` is a sum of `m + 1` squares
in the field of rational functions `F(X)` exactly when `a` is a sum of `m` squares in `F` or `-1`
is a sum of `m` squares in `F`. -/
theorem exists_X_sq_add_C_eq_sum_sq_iff (hF : (2 : F) ≠ 0) {a : F} {m : ℕ} :
    (∃ v : Fin (m + 1) → K, algebraMap F[X] K (X ^ 2 + C a) = ∑ i, v i ^ 2) ↔
      (∃ w : Fin m → F, a = ∑ i, w i ^ 2) ∨ ∃ w : Fin m → F, -1 = ∑ i, w i ^ 2 := by
  rw [exists_algebraMap_eq_sum_sq_iff]
  constructor
  · rintro ⟨h, hh⟩
    by_cases hani : ∀ x : Fin (m + 1) → F, ∑ i, x i ^ 2 = 0 → x = 0
    · -- `h₀ = c X + d`; evaluate at a point `e` with `e² = h₀(e)²`.
      left
      have hdeg := natDegree_le_of_natDegree_sum_sq_le hani (n := 1)
        (by rw [← hh]; compute_degree!) 0
      obtain ⟨e, he⟩ : ∃ e : F, e ^ 2 = (h 0).eval e ^ 2 := by
        rw [eq_X_add_C_of_natDegree_le_one hdeg]
        set c := (h 0).coeff 1
        set d := (h 0).coeff 0
        simp only [eval_add, eval_mul, eval_C, eval_X]
        -- The difference of the squares is `((1 - c) e - d) ((1 + c) e + d)`.
        by_cases hc : 1 - c = 0
        · have hc' : 1 + c ≠ 0 := fun h0 ↦ hF (by linear_combination hc + h0)
          refine ⟨-d / (1 + c), ?_⟩
          linear_combination ((1 - c) * (-d / (1 + c)) - d) * mul_div_cancel₀ (-d) hc'
        · refine ⟨d / (1 - c), ?_⟩
          linear_combination ((1 + c) * (d / (1 - c)) + d) * mul_div_cancel₀ d hc
      refine ⟨fun i ↦ (h i.succ).eval e, ?_⟩
      have := congrArg (eval e) hh
      simp only [eval_add, eval_pow, eval_X, eval_C, eval_finsetSum, Fin.sum_univ_succ] at this
      linear_combination this - he
    · right
      push Not at hani
      obtain ⟨x, hx, hx0⟩ := hani
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
      rw [Pi.zero_apply] at hj
      rw [Fin.sum_univ_succAbove _ j] at hx
      refine ⟨fun i ↦ x (j.succAbove i) / x j, ?_⟩
      simp only [div_pow, ← Finset.sum_div]
      rw [eq_div_iff (pow_ne_zero 2 hj)]
      linear_combination -hx
  · rintro (⟨w, rfl⟩ | ⟨w, hw⟩)
    · exact ⟨Fin.cons X fun i ↦ C (w i), by simp [Fin.sum_univ_succ]⟩
    · refine TauCeti.exists_eq_sum_sq_of_sum_sq_eq_zero
        (x := (Fin.cons 1 fun i ↦ C (w i) : Fin (m + 1) → F[X])) (j := 0) ?_ ?_ _
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← C_pow, ← map_sum, ← hw]
        rw [one_pow, ← C_1, ← C_add, add_neg_cancel, C_0]
      · rw [Fin.cons_zero, mul_one, ← C_ofNat]
        exact hF.isUnit.map C

end Polynomial
