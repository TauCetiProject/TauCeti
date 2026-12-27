/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Degree.Operations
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

* `Polynomial.exists_algebraMap_eq_sum_sq_iff`: the **Cassels–Pfister theorem** for sums of squares.
* `TauCeti.exists_X_sq_add_C_eq_sum_sq_iff`: **Cassels' lemma** on `X² + a`.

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

variable {F : Type*} [Field F]

/-- In characteristic two, a polynomial `p` with `p f² = ∑ i, gᵢ²` for some `f ≠ 0` is a square: a
sum of squares is then a square. -/
private theorem exists_eq_sq_of_mul_sq_eq_sum_sq [CharP F 2] {p f : F[X]} (hf : f ≠ 0)
    {g : ι → F[X]} (h : p * f ^ 2 = ∑ i, g i ^ 2) : ∃ q : F[X], p = q ^ 2 := by
  rw [← CharTwo.sum_sq] at h
  have hs : IsSquare (p * f ^ 2) := (isSquare_iff_exists_sq _).2 ⟨_, h⟩
  exact (IsSquare.of_mul_right (pow_ne_zero 2 hf) hs (IsSquare.sq f)).exists_sq

/-- In the isotropic case, use a single square in characteristic two and universality
otherwise. -/
private theorem exists_eq_sum_sq_of_isotropic {p f : F[X]} (hf : f ≠ 0) {g : ι → F[X]}
    (h : p * f ^ 2 = ∑ i, g i ^ 2) {x : ι → F} (hx : ∑ i, x i ^ 2 = 0) (hx0 : x ≠ 0) :
    ∃ w : ι → F[X], p = ∑ i, w i ^ 2 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    obtain ⟨q, rfl⟩ := exists_eq_sq_of_mul_sq_eq_sum_sq hf h
    exact ⟨Pi.single j q, by simp [sq, Pi.single_apply]⟩
  refine TauCeti.exists_eq_sum_sq_of_sum_sq_eq_zero (x := fun i ↦ C (x i)) (j := j) ?_ ?_ p
  · simp only [← C_pow, ← map_sum, hx, C_0]
  · rw [← C_ofNat, ← C_mul]
    exact (mul_ne_zero h2 hj).isUnit.map C

/-- One step of the descent: a common denominator `f` of positive degree is replaced by one of
smaller degree. -/
private theorem exists_natDegree_lt_of_mul_sq_eq_sum_sq {p f : F[X]} {g : ι → F[X]}
    (hF : ∀ x : ι → F, ∑ i, x i ^ 2 = 0 → x = 0)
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
    have hr0 (i : ι) : r i = 0 := congrFun (Polynomial.eq_zero_of_sum_sq_eq_zero hF hr) i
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
  by_cases hF : ∀ x : ι → F, ∑ i, x i ^ 2 = 0 → x = 0
  swap
  · push Not at hF
    obtain ⟨x, hx, hx0⟩ := hF
    exact exists_eq_sum_sq_of_isotropic hf h hx hx0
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
  · obtain ⟨f', hf', hlt, g', hg'⟩ := exists_natDegree_lt_of_mul_sq_eq_sum_sq hF hd h
    exact ih _ hlt hf' hg' rfl

variable {K : Type*} [CommSemiring K] [Algebra F[X] K] [IsFractionRing F[X] K]

/-- The **Cassels–Pfister theorem** for sums of squares: a polynomial over a field `F` is a sum of
squares indexed by the finite type `ι` in the field of rational functions `F(X)` exactly when it
is one in `F[X]`. -/
theorem exists_algebraMap_eq_sum_sq_iff (p : F[X]) :
    (∃ v : ι → K, algebraMap F[X] K p = ∑ i, v i ^ 2) ↔ ∃ w : ι → F[X], p = ∑ i, w i ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦
    ⟨fun i ↦ algebraMap F[X] K (w i), by simp only [hw, map_sum, map_pow]⟩⟩
  obtain ⟨f, hf, g, hg⟩ :=
    (IsLocalization.exists_algebraMap_eq_sum_sq_iff (nonZeroDivisors F[X])).1 h
  exact exists_eq_sum_sq_of_mul_sq_eq_sum_sq (nonZeroDivisors.ne_zero hf) hg

end Polynomial

namespace TauCeti

open Polynomial

variable {F K ι : Type*} [Field F] [CommSemiring K] [Algebra F[X] K] [IsFractionRing F[X] K]
  [Fintype ι]

/-- An affine polynomial over a field of characteristic different from two takes the
value `e` or `-e` at some point `e`. -/
private theorem exists_sq_eq_eval_sq_of_natDegree_le_one (hF : (2 : F) ≠ 0) {h : F[X]}
    (hdeg : h.natDegree ≤ 1) : ∃ e : F, e ^ 2 = h.eval e ^ 2 := by
  rw [eq_X_add_C_of_natDegree_le_one hdeg]
  set c := h.coeff 1
  set d := h.coeff 0
  simp only [eval_add, eval_mul, eval_C, eval_X]
  -- The difference of the squares is `((1 - c) e - d) ((1 + c) e + d)`.
  by_cases hc : 1 - c = 0
  · have hc' : 1 + c ≠ 0 := fun h0 ↦ hF (by linear_combination hc + h0)
    refine ⟨-d / (1 + c), ?_⟩
    linear_combination ((1 - c) * (-d / (1 + c)) - d) * mul_div_cancel₀ (-d) hc'
  · refine ⟨d / (1 - c), ?_⟩
    linear_combination ((1 + c) * (d / (1 - c)) + d) * mul_div_cancel₀ d hc

/-- **Cassels' lemma**: let `F` be a field with `2 ≠ 0` and let `ι` have size `m`.
Then `X² + a` is a sum of squares indexed by `Option ι` in the rational function field `F(X)`
exactly when `a` or `-1` is a sum of `m` squares indexed by `ι` in `F`. -/
theorem exists_X_sq_add_C_eq_sum_sq_iff (hF : (2 : F) ≠ 0) {a : F} :
    (∃ v : Option ι → K, algebraMap F[X] K (X ^ 2 + C a) = ∑ i, v i ^ 2) ↔
      (∃ w : ι → F, a = ∑ i, w i ^ 2) ∨ ∃ w : ι → F, -1 = ∑ i, w i ^ 2 := by
  classical
  rw [Polynomial.exists_algebraMap_eq_sum_sq_iff]
  constructor
  · rintro ⟨h, hh⟩
    by_cases hani : ∀ x : Option ι → F, ∑ i, x i ^ 2 = 0 → x = 0
    · -- `h₀ = c X + d`; evaluate at a point `e` with `e² = h₀(e)²`.
      left
      have hdeg : (h none).natDegree ≤ 1 := by
        have hle := Polynomial.two_mul_natDegree_le_natDegree_sum_sq hani (g := h) none
        have hb : (∑ i, h i ^ 2).natDegree ≤ 2 := by rw [← hh]; compute_degree!
        omega
      obtain ⟨e, he⟩ := exists_sq_eq_eval_sq_of_natDegree_le_one hF hdeg
      refine ⟨fun i ↦ (h (some i)).eval e, ?_⟩
      have := congrArg (eval e) hh
      simp only [eval_add, eval_pow, eval_X, eval_C, eval_finsetSum, Fintype.sum_option] at this
      linear_combination this - he
    · right
      push Not at hani
      obtain ⟨x, hx, hx0⟩ := hani
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
      rw [Pi.zero_apply] at hj
      let y := x ∘ Equiv.swap none j
      have hy : ∑ i, y i ^ 2 = 0 := (Equiv.sum_comp (Equiv.swap none j) (fun i ↦ x i ^ 2)).trans hx
      have h1 := one_add_mul_sum_sq_erase_eq_zero hy (j := none) (c := (x j)⁻¹)
        (by simp [y, hj])
      have hsum : ∑ i ∈ Finset.univ.erase none, y i ^ 2 = ∑ i, y (some i) ^ 2 := by
        apply add_left_cancel (a := y none ^ 2)
        rw [Finset.add_sum_erase _ (fun i ↦ y i ^ 2) (Finset.mem_univ none),
          Fintype.sum_option]
      refine ⟨fun i ↦ (x j)⁻¹ * y (some i), ?_⟩
      simp only [mul_pow, ← Finset.mul_sum, ← hsum]
      exact neg_eq_of_add_eq_zero_right h1
  · rintro (⟨w, rfl⟩ | ⟨w, hw⟩)
    · exact ⟨fun i ↦ Option.elim i X (fun j ↦ C (w j)), by simp [Fintype.sum_option]⟩
    · refine TauCeti.exists_eq_sum_sq_of_sum_sq_eq_zero
        (x := (fun i : Option ι ↦ Option.elim i 1 (fun j ↦ C (w j)))) (j := none) ?_ ?_ _
      · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, ← C_pow, ← map_sum, ← hw]
        rw [one_pow, ← C_1, ← C_add, add_neg_cancel, C_0]
      · rw [Option.elim_none, mul_one, ← C_ofNat]
        exact hF.isUnit.map C

end TauCeti
