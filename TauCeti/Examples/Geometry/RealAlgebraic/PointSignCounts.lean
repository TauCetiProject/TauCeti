/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.FiniteAlgebra
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.FourthRootsOfUnity

/-!
# Sign counts at the points of three plane ideals

Let `k` be a field and `R` a linearly ordered field that is a `k`-algebra. This file computes the
sign counts of test polynomials at the points over `R` of three ideals of `k[x, y]`, with
`x = X 0` and `y = X 1`.

* The ideal `(x² − y, y² − 1)` has the points `(1, 1)` and `(−1, 1)`; the solutions with `y = −1`
  have no coordinates in `R`. The tests `(x, y, x − 1)` have the sign vectors `(+, +, 0)` and
  `(−, +, −)`, each with count one, and the empty tuple of tests has count two. Accordingly the
  Hermite query of `1` over an ordered field `k` is `2`, in every basis of the quotient.
* The ideal `(y, x² (x − 1))` has the points `(0, 0)` and `(1, 0)`, of which the first is a double
  solution. The tests `(x, y, x)` have the sign vectors `(0, 0, 0)` and `(+, 0, +)`, each with
  count one, so a repeated test keeps both its positions and a multiple point is counted once.
* The ideal `(y, x² + 1)` is proper and has no points over `R`. All its sign counts are zero, even
  for the empty tuple of tests.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Algorithm 12.8, p. 456.
-/

public section

namespace TauCeti

open MvPolynomial

variable {k R : Type*} [Field k] [Field R] [Algebra k R] [LinearOrder R]

/-- If an ideal has two points and the test polynomials have distinct sign vectors `u` and `v` at
them, then `u` and `v` have count one and all other sign vectors have count zero. -/
private theorem algHomSignCount_mk_of_zeroLocus_eq_pair {σ J : Type*} [DecidableEq (J → SignType)]
    {I : Ideal (MvPolynomial σ k)} {q : J → MvPolynomial σ k} {a b : σ → R}
    (h : zeroLocus R I = {a, b}) {u v : J → SignType}
    (ha : ∀ j, SignType.sign (aeval a (q j)) = u j)
    (hb : ∀ j, SignType.sign (aeval b (q j)) = v j) (huv : u ≠ v) (τ : J → SignType) :
    algHomSignCount k R (fun j => Ideal.Quotient.mk I (q j)) τ =
      if τ = u ∨ τ = v then 1 else 0 := by
  have key (c : σ → R) : c ∈ {c ∈ zeroLocus R I | ∀ j, SignType.sign (aeval c (q j)) = τ j} ↔
      c = a ∧ τ = u ∨ c = b ∧ τ = v := by
    rw [h, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right]
    refine or_congr (and_congr_right ?_) (and_congr_right ?_)
    · rintro rfl
      simp only [ha, funext_iff, eq_comm]
    · rintro rfl
      simp only [hb, funext_iff, eq_comm]
  rw [Ideal.algHomSignCount_mk]
  split_ifs with hτ
  · rw [Set.ncard_eq_one]
    obtain rfl | rfl := hτ
    · exact ⟨a, Set.ext fun c => (key c).trans (by simp [huv])⟩
    · exact ⟨b, Set.ext fun c => (key c).trans (by simp [huv.symm])⟩
  · rw [not_or] at hτ
    have hempty := Set.eq_empty_of_forall_notMem fun c hc => by simpa [hτ] using (key c).mp hc
    rw [hempty, Set.ncard_empty]

/-! ### The ideal `(x² − y, y² − 1)` -/

variable [IsStrictOrderedRing R]

variable (k R) in
/-- The points of `(x² − y, y² − 1)` over an ordered field are `(1, 1)` and `(−1, 1)`. -/
theorem zeroLocus_span_X_sq_sub_X_X_sq_sub_one :
    zeroLocus R (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) =
      {![1, 1], ![-1, 1]} := by
  ext a
  simp only [mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨hx, hy⟩
    have h1 : a 1 = 1 := by nlinarith [sq_nonneg (a 0)]
    exact (sq_eq_one_iff.mp (hx.trans h1)).imp (⟨·, h1⟩) (⟨·, h1⟩)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> simp [h0, h1]

variable (k R) in
/-- The ideal `(x² − y, y² − 1)` has two points over an ordered field. -/
theorem ncard_zeroLocus_span_X_sq_sub_X_X_sq_sub_one :
    (zeroLocus R
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))).ncard = 2 := by
  rw [zeroLocus_span_X_sq_sub_X_X_sq_sub_one, Set.ncard_pair fun h => ?_]
  have := congrFun h 0
  simp only [Matrix.cons_val_zero] at this
  linarith [zero_lt_one' R]

/-- At the points of `(x² − y, y² − 1)` the tests `(x, y, x − 1)` have the sign vectors `(+, +, 0)`
and `(−, +, −)`, each once. -/
theorem algHomSignCount_span_X_sq_sub_X_X_sq_sub_one (τ : Fin 3 → SignType) :
    algHomSignCount k R (fun j => Ideal.Quotient.mk
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))
        (![X 0, X 1, X 0 - 1] j)) τ = if τ = ![1, 1, 0] ∨ τ = ![-1, 1, -1] then 1 else 0 :=
  algHomSignCount_mk_of_zeroLocus_eq_pair (zeroLocus_span_X_sq_sub_X_X_sq_sub_one k R)
    (by simp [Fin.forall_fin_succ])
    (by
      have : (-1 - 1 : R) < 0 := by linarith [zero_lt_one' R]
      simp [Fin.forall_fin_succ, sign_neg this])
    (by decide) τ

/-- With no tests, the count at `(x² − y, y² − 1)` is the number of points, which is two. -/
theorem algHomSignCount_span_X_sq_sub_X_X_sq_sub_one_empty (τ : Fin 0 → SignType) :
    algHomSignCount k R (fun j => Ideal.Quotient.mk
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))
        ((![] : Fin 0 → MvPolynomial (Fin 2) k) j)) τ = 2 := by
  simp only [Ideal.algHomSignCount_mk, IsEmpty.forall_iff, and_true, Set.ofPred_mem_eq,
    ncard_zeroLocus_span_X_sq_sub_X_X_sq_sub_one]

/-- Over an ordered field `k`, the Hermite query of `1` in the quotient by `(x² − y, y² − 1)` is
`2` in every finite basis: the query sees the two points over a real closure, although the quotient
has dimension `4` (`TauCeti.finrank_quotient_span_X_sq_sub_X_X_sq_sub_one`). -/
theorem weightedHermiteQuery_one_span_X_sq_sub_X_X_sq_sub_one [LinearOrder k]
    [IsStrictOrderedRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)))) :
    b.weightedHermiteQuery 1 = 2 := by
  obtain ⟨S, _, _, _, _, f, hf, -⟩ := RealClosure.exists_realClosure k
  let := f.toAlgebra
  rw [← weightedQuery_eq_weightedHermiteQuery S hf, weightedQuery_one,
    ← Nat.card_congr (Ideal.zeroLocusEquivAlgHom _), Nat.card_coe_set_eq,
    ncard_zeroLocus_span_X_sq_sub_X_X_sq_sub_one, Nat.cast_ofNat]

/-! ### The ideal `(y, x² (x − 1))` -/

variable (k R) in
omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The points of `(y, x² (x − 1))` are `(0, 0)` and `(1, 0)`, over every field. -/
theorem zeroLocus_span_X_X_sq_mul_X_sub_one :
    zeroLocus R (Ideal.span {X 1, X 0 ^ 2 * (X 0 - 1)} : Ideal (MvPolynomial (Fin 2) k)) =
      {![0, 0], ![1, 0]} := by
  ext a
  simp [zeroLocus_span, funext_iff, Fin.forall_fin_two, sub_eq_zero, and_comm, or_and_right]

/-- At the points of `(y, x² (x − 1))` the tests `(x, y, x)` have the sign vectors `(0, 0, 0)` and
`(+, 0, +)`, each once. -/
theorem algHomSignCount_span_X_X_sq_mul_X_sub_one (τ : Fin 3 → SignType) :
    algHomSignCount k R (fun j => Ideal.Quotient.mk
      (Ideal.span {X 1, X 0 ^ 2 * (X 0 - 1)} : Ideal (MvPolynomial (Fin 2) k))
        (![X 0, X 1, X 0] j)) τ = if τ = ![0, 0, 0] ∨ τ = ![1, 0, 1] then 1 else 0 :=
  algHomSignCount_mk_of_zeroLocus_eq_pair (zeroLocus_span_X_X_sq_mul_X_sub_one k R)
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) (by decide) τ

/-! ### Ideals without points -/

variable (k R) in
/-- The ideal `(y, x² + 1)` has no points over an ordered field. -/
theorem zeroLocus_span_X_X_sq_add_one :
    zeroLocus R (Ideal.span {X 1, X 0 ^ 2 + 1} : Ideal (MvPolynomial (Fin 2) k)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun a ha => ?_
  simp only [zeroLocus_span, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Set.mem_ofPred_eq, map_add, map_pow, aeval_X, map_one] at ha
  exact (add_pos_of_nonneg_of_pos (sq_nonneg (a 0)) one_pos).ne' ha.2

/-- All sign counts at `(y, x² + 1)` are zero, for every tuple of tests, including the empty one. -/
theorem algHomSignCount_span_X_X_sq_add_one {J : Type*} (q : J → MvPolynomial (Fin 2) k)
    (τ : J → SignType) :
    algHomSignCount k R (fun j => Ideal.Quotient.mk
      (Ideal.span {X 1, X 0 ^ 2 + 1} : Ideal (MvPolynomial (Fin 2) k)) (q j)) τ = 0 := by
  simp [Ideal.algHomSignCount_mk, zeroLocus_span_X_X_sq_add_one]

end TauCeti
