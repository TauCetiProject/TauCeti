/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.LinearAlgebra.QuadraticForm.CasselsPfister
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.RingTheory.Localization.IsSumSq

/-!
# The Cassels–Pfister theorem for sums of squares

Let `F` be a field. A polynomial `p ∈ F[X]` that is a sum of `n` squares in `F(X)` is a sum of `n`
squares in `F[X]`. This is the Cassels–Pfister theorem for the quadratic form `⟨1, …, 1⟩`; there is
no condition on the characteristic of `F`. As a consequence, if `2 ≠ 0` in `F`, then `X² + a` is a
sum of `m + 1` squares in `F(X)` exactly when `a` or `-1` is a sum of `m` squares in `F`.

After clearing denominators we apply the general Cassels–Pfister theorem to the diagonal form
with all weights equal to one. For Cassels' lemma, anisotropy bounds the degrees of the summands
by one, while a nonzero isotropic vector yields a representation of `-1`.

## Main results

* `Polynomial.exists_algebraMap_eq_sum_sq_iff`: the **Cassels–Pfister theorem** for sums of squares.
* `TauCeti.exists_X_sq_add_C_eq_sum_sq_iff`: **Cassels' lemma** on `X² + a`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Proposition 6.4.7,
  pp. 116–117.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS, 2008, Theorem 17.3, p. 71.
-/

public section

namespace Polynomial

variable {ι : Type*} [Fintype ι]

variable {F : Type*} [Field F]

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
  classical
  obtain ⟨w, hw⟩ := QuadraticForm.exists_extendScalars_polynomial_eq_of_eq_sq_mul
    (QuadraticMap.weightedSumSquares F (fun _ : ι ↦ (1 : F))) (h := p) (u := g)
    (nonZeroDivisors.ne_zero hf) (by
      rw [mul_comm (f ^ 2), hg]
      simp only [QuadraticForm.extendScalars_weightedSumSquares,
        QuadraticMap.weightedSumSquares_apply, Function.comp_apply, map_one, one_smul, sq])
  exact ⟨w, by simpa [QuadraticForm.extendScalars_weightedSumSquares,
    QuadraticMap.weightedSumSquares_apply, sq] using hw.symm⟩

end Polynomial

namespace TauCeti

open Polynomial

variable {F K ι : Type*} [Field F] [CommSemiring K] [Algebra F[X] K] [IsFractionRing F[X] K]
  [Fintype ι]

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
        have hQ : (QuadraticMap.weightedSumSquares F (fun _ : Option ι ↦ (1 : F))).Anisotropic := by
          intro x hx
          exact hani x (by simpa [QuadraticMap.weightedSumSquares_apply, sq] using hx)
        have hd := QuadraticForm.natDegree_extendScalars_polynomial hQ h
        simp only [QuadraticForm.extendScalars_weightedSumSquares,
          QuadraticMap.weightedSumSquares_apply, Function.comp_apply, map_one, one_smul, ← sq] at hd
        have hle := Finset.le_sup (f := fun i ↦ (h i).natDegree) (Finset.mem_univ none)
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
      exact exists_neg_one_eq_sum_sq_of_sum_sq_eq_zero hx hx0
  · rintro (⟨w, rfl⟩ | ⟨w, hw⟩)
    · exact ⟨fun i ↦ Option.elim i X (fun j ↦ C (w j)), by simp [Fintype.sum_option]⟩
    · let x : Option ι → F[X] := fun i ↦ Option.elim i 1 (fun j ↦ C (w j))
      let Q := QuadraticMap.weightedSumSquares F[X] (fun _ : Option ι ↦ (1 : F[X]))
      have hx : Q x = 0 := by
        simp only [Q, QuadraticMap.weightedSumSquares_apply, one_smul, ← sq, x,
          Fintype.sum_option, Option.elim_none, Option.elim_some, ← C_pow, ← map_sum, ← hw]
        rw [one_pow, ← C_1, ← C_add, add_neg_cancel, C_0]
      have hxy : IsUnit (QuadraticMap.polar Q x (Pi.single none 1)) := by
        have h2 : IsUnit (2 : F[X]) := by rw [← C_ofNat]; exact hF.isUnit.map C
        simpa [Q, QuadraticMap.polar_weightedSumSquares, Pi.single_apply, x] using h2
      obtain ⟨v, hv⟩ := (QuadraticMap.represents_iff Q _).mp
        (Q.represents_of_apply_eq_zero_of_isUnit_polar hx hxy (X ^ 2 + C a))
      exact ⟨v, by simpa [Q, QuadraticMap.weightedSumSquares_apply, sq] using hv.symm⟩

end TauCeti
