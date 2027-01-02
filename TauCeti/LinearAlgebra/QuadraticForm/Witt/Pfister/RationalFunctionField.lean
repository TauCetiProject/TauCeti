/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Artin.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Sum.TranscendenceDegree
import TauCeti.RingTheory.AlgebraicIndependent.FractionRing
import TauCeti.RingTheory.Localization.IsSumSq

/-!
# Pfister's bound on the number of squares

Let `R` be a real closed field and `F` the field of rational functions over `R` in at most `n`
variables. Every `n`-fold Pfister form over `F` represents every sum of squares in `F`. The form
`⟨⟨-1, …, -1⟩⟩` is the sum of `2 ^ n` squares, so every sum of squares in `F` is a sum of `2 ^ n`
squares. By Artin's theorem, if `R` is ordered, every polynomial or quotient of polynomials that is
nonnegative where it is defined is a sum of `2 ^ n` squares in every semifield containing `R[X_σ]`.

## Main results

* `TauCeti.exists_sum_pfisterForm_mul_sq_eq_of_isFractionRing_of_isSumSq`: Pfister forms represent
  sums of squares.
* `TauCeti.exists_eq_sum_sq_of_isFractionRing_of_isSumSq`: **Pfister's bound**.
* `MvPolynomial.exists_eq_sum_sq_of_forall_eval_nonneg` and
  `MvPolynomial.exists_div_eq_sum_sq_of_forall_eval_div_nonneg`: the bound for nonnegative values.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 6.4.17
  (p. 120) and Corollary 6.4.19 (p. 121). Their Theorem 6.4.17 is for every field of transcendence
  degree `n` over `R`, as in `TauCeti.exists_eq_sum_sq_of_isSumSq_of_trdeg_le`; here `F` is the
  field of rational functions, and the number of variables may be smaller than `n`. Their
  convention is `⟨⟨a⟩⟩ = ⟨1, a⟩`. Here `⟨⟨a⟩⟩ = ⟨1, -a⟩`.
-/

public section

namespace TauCeti

variable (R σ : Type*) {F : Type*} [Field R] [IsRealClosed R] [Finite σ] [Field F]
  [Algebra (MvPolynomial σ R) F] [IsFractionRing (MvPolynomial σ R) F] {n : ℕ}

include R σ

/-- **Pfister forms represent sums of squares**: let `R` be a real closed field, `σ` a finite type
with at most `n` elements and `F` the field of fractions of `R[X_σ]`. For all units `a₁, …, aₙ` of
`F` and every sum of squares `b` in `F`, there are `v i` in `F` with `∑ i, w i * v i ^ 2 = b`, where
the `w i` are the `2 ^ n` weights of the Pfister form `⟨⟨a₁, …, aₙ⟩⟩`. -/
theorem exists_sum_pfisterForm_mul_sq_eq_of_isFractionRing_of_isSumSq (hn : Nat.card σ ≤ n)
    (a : Fin n → Fˣ) {b : F} (hb : IsSumSq b) :
    ∃ v : Fin (2 ^ n) → F, ∑ i, (pfisterForm a i : F) * v i ^ 2 = b := by
  let : Algebra R F := .compHom F (algebraMap R (MvPolynomial σ R))
  have : IsScalarTower R (MvPolynomial σ R) F := .of_algebraMap_eq' rfl
  exact exists_sum_pfisterForm_mul_sq_eq_of_isSumSq (R := R)
    ((trdeg_eq_natCard_of_isFractionRing_mvPolynomial R σ).trans_le (Nat.cast_le.mpr hn)) a hb

/-- **Pfister's bound**: let `R` be a real closed field, `σ` a finite type with at most `n` elements
and `F` the field of fractions of `R[X_σ]`. Every sum of squares in `F` is a sum of `2 ^ n`
squares. -/
theorem exists_eq_sum_sq_of_isFractionRing_of_isSumSq (hn : Nat.card σ ≤ n) {b : F}
    (hb : IsSumSq b) : ∃ v : Fin (2 ^ n) → F, b = ∑ i, v i ^ 2 := by
  let : Algebra R F := .compHom F (algebraMap R (MvPolynomial σ R))
  have : IsScalarTower R (MvPolynomial σ R) F := .of_algebraMap_eq' rfl
  exact exists_eq_sum_sq_of_isSumSq_of_trdeg_le (R := R)
    ((trdeg_eq_natCard_of_isFractionRing_mvPolynomial R σ).trans_le (Nat.cast_le.mpr hn)) hb

end TauCeti

namespace MvPolynomial

variable {R σ F : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ}
  [Finite σ] [Semifield F] [Algebra (MvPolynomial σ R) F] [FaithfulSMul (MvPolynomial σ R) F]

/-- **Pfister's bound for nonnegative rational functions**: let `R` be an ordered real closed field,
`σ` a finite type with at most `n` elements and `F` a semifield containing `R[X_σ]`. If `p / q` is
nonnegative at every point where `q` does not vanish, then it is a sum of `2 ^ n` squares in `F`. -/
theorem exists_div_eq_sum_sq_of_forall_eval_div_nonneg (p q : MvPolynomial σ R)
    (hn : Nat.card σ ≤ n) (h : ∀ x, eval x q ≠ 0 → 0 ≤ eval x p / eval x q) :
    ∃ v : Fin (2 ^ n) → F,
      algebraMap (MvPolynomial σ R) F p / algebraMap (MvPolynomial σ R) F q = ∑ i, v i ^ 2 :=
  TauCeti.IsFractionRing.exists_div_eq_sum_sq (K := FractionRing (MvPolynomial σ R)) <|
    TauCeti.exists_eq_sum_sq_of_isFractionRing_of_isSumSq R σ hn
      (TauCeti.MvPolynomial.isSumSq_algebraMap_div_algebraMap_iff.mpr h)

/-- **Pfister's bound for nonnegative polynomials**: let `R` be an ordered real closed field, `σ` a
finite type with at most `n` elements and `F` a semifield containing `R[X_σ]`. A polynomial that is
nonnegative at every point is a sum of `2 ^ n` squares in `F`. -/
theorem exists_eq_sum_sq_of_forall_eval_nonneg (f : MvPolynomial σ R) (hn : Nat.card σ ≤ n)
    (hf : ∀ x, 0 ≤ eval x f) :
    ∃ v : Fin (2 ^ n) → F, algebraMap (MvPolynomial σ R) F f = ∑ i, v i ^ 2 := by
  simpa only [map_one, div_one] using exists_div_eq_sum_sq_of_forall_eval_div_nonneg (F := F) f 1 hn
    fun x _ ↦ by simpa only [map_one, div_one] using hf x

end MvPolynomial
