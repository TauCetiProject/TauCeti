/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.FourthRootsOfUnity
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.TraceForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import TauCeti.RingTheory.Trace.Signature

/-!
# Real trace forms of `ℝ[x, y] ⧸ (x² − y, y² − 1)`

Let `I = (x² − y, y² − 1)` in `ℝ[x, y]` (with `x = X 0`, `y = X 1`) and `A = ℝ[x, y] ⧸ I`, of
dimension `4`. The points of `I` are the real points `(1, 1)`, `(−1, 1)` and the complex conjugate
pair `(±i, −1)`. This file computes the type of the trace form `α ↦ Tr (α² h)` of every `h` by an
explicit diagonalisation, without using the general count of real solutions
`Ideal.signature_traceFormOf`.

* `TauCeti.trace_mk_span_X_sq_sub_X_X_sq_sub_one`: the trace of the class of `p` is
  `p(1, 1) + p(−1, 1) + 2 Re p(i, −1)`, the sum of the values of `p` at the four complex points.
  Both sides are linear in the class of `p`, and on the basis `1, x, x², x³` they agree by
  `TauCeti.trace_mk_X_zero_pow_span_X_sq_sub_X_X_sq_sub_one`.
* `TauCeti.sigPos_sigNeg_traceFormOf_span_X_sq_sub_X_X_sq_sub_one`: the positive index of the trace
  form of `h` is the number of real points at which `h` is positive, plus one if `h(i, −1) ≠ 0`;
  the negative index is the number of real points at which `h` is negative, plus one if
  `h(i, −1) ≠ 0`. By the trace formula the quadratic form is
  `α ↦ h(1, 1) α(1, 1)² + h(−1, 1) α(−1, 1)² + 2 Re (h(i, −1) α(i, −1)²)`; the values of `α` at the
  three points are independent coordinates on `A`, and when `h(i, −1) = s²` with `s ≠ 0` the last
  term is `2 ((Re z)² − (Im z)²)` with `z = s α(i, −1)`.
* For `h = 1, y, x, x − 2, 2x + 1` the type is `(3, 1)`, `(3, 1)`, `(2, 2)`, `(1, 3)`, `(2, 2)`:
  `TauCeti.sigPos_sigNeg_traceForm_span_X_sq_sub_X_X_sq_sub_one` (the trace form of `1` is the
  trace form of `A`),
  `TauCeti.sigPos_sigNeg_traceFormOf_X_one_span_X_sq_sub_X_X_sq_sub_one`,
  `TauCeti.sigPos_sigNeg_traceFormOf_X_zero_span_X_sq_sub_X_X_sq_sub_one`,
  `TauCeti.sigPos_sigNeg_traceFormOf_X_zero_sub_two_span_X_sq_sub_X_X_sq_sub_one` and
  `TauCeti.sigPos_sigNeg_traceFormOf_two_mul_X_zero_add_one_span_X_sq_sub_X_X_sq_sub_one`.
* `TauCeti.signature_traceFormOf_span_X_sq_sub_X_X_sq_sub_one`: so the signatures are
  `2, 2, 0, −2, 0`. Since the real points are `(±1, 1)`
  (`TauCeti.zeroLocus_span_X_sq_sub_X_X_sq_sub_one_real`), these are the counts
  `#{h > 0} − #{h < 0}` that `Ideal.signature_traceFormOf` gives.
* `TauCeti.card_maximalSpectrum_finrank_eq_one_span_X_sq_sub_X_X_sq_sub_one` and
  `TauCeti.card_maximalSpectrum_finrank_eq_two_span_X_sq_sub_X_X_sq_sub_one`: since the trace form
  of `A` has type `(3, 1)`, the type of the trace form of a real algebra,
  `TauCeti.sigPos_sigNeg_traceForm`, shows that `A` has two maximal ideals with residue field of
  dimension `1` and one with residue field of dimension `2`: the real points `(±1, 1)` and the
  conjugate pair `(±i, −1)`. The Gram matrix of this trace form in the basis `1, x, y, xy` is
  `TauCeti.toMatrix_traceForm_span_X_sq_sub_X_X_sq_sub_one`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorems 5.1 and 5.3.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, §2.4, Theorem 2.8 and Corollary 2.9.
-/

public section

namespace TauCeti

open MvPolynomial

private theorem mem_zeroLocus_one_one :
    (![1, 1] : Fin 2 → ℝ) ∈ zeroLocus ℝ
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ)) := by
  simp only [mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff]
  norm_num

private theorem mem_zeroLocus_neg_one_one :
    (![-1, 1] : Fin 2 → ℝ) ∈ zeroLocus ℝ
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ)) := by
  simp only [mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff]
  norm_num

private theorem mem_zeroLocus_I_neg_one :
    (![Complex.I, -1] : Fin 2 → ℂ) ∈ zeroLocus ℂ
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ)) := by
  simp only [mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff]
  norm_num

/-- Evaluation at the real point `(1, 1)`. -/
private noncomputable def evalOneOne :
    (MvPolynomial (Fin 2) ℝ ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ))) →ₐ[ℝ] ℝ :=
  Ideal.zeroLocusEquivAlgHom _ ⟨_, mem_zeroLocus_one_one⟩

/-- Evaluation at the real point `(−1, 1)`. -/
private noncomputable def evalNegOneOne :
    (MvPolynomial (Fin 2) ℝ ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ))) →ₐ[ℝ] ℝ :=
  Ideal.zeroLocusEquivAlgHom _ ⟨_, mem_zeroLocus_neg_one_one⟩

/-- Evaluation at the complex point `(i, −1)`. -/
private noncomputable def evalINegOne :
    (MvPolynomial (Fin 2) ℝ ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ))) →ₐ[ℝ] ℂ :=
  Ideal.zeroLocusEquivAlgHom _ ⟨_, mem_zeroLocus_I_neg_one⟩

private theorem evalOneOne_mk (p : MvPolynomial (Fin 2) ℝ) :
    evalOneOne (Ideal.Quotient.mk _ p) = eval ![1, 1] p := by
  simp [evalOneOne]

private theorem evalNegOneOne_mk (p : MvPolynomial (Fin 2) ℝ) :
    evalNegOneOne (Ideal.Quotient.mk _ p) = eval ![-1, 1] p := by
  simp [evalNegOneOne]

private theorem evalINegOne_mk (p : MvPolynomial (Fin 2) ℝ) :
    evalINegOne (Ideal.Quotient.mk _ p) = aeval ![Complex.I, -1] p := by
  simp [evalINegOne]

/-- **The trace formula for `ℝ[x, y] ⧸ (x² − y, y² − 1)`.** The trace of the class of `p` is the
sum of the values of `p` at the four complex points `(1, 1)`, `(−1, 1)` and `(±i, −1)`; the
conjugate pair contributes twice the real part of the value at `(i, −1)`. -/
theorem trace_mk_span_X_sq_sub_X_X_sq_sub_one (p : MvPolynomial (Fin 2) ℝ) :
    Algebra.trace ℝ (MvPolynomial (Fin 2) ℝ ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ)))
        (Ideal.Quotient.mk _ p) =
      eval ![1, 1] p + eval ![-1, 1] p + 2 * (aeval ![Complex.I, -1] p).re := by
  have h : Algebra.trace ℝ (MvPolynomial (Fin 2) ℝ ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ))) =
      evalOneOne.toLinearMap + evalNegOneOne.toLinearMap +
        (2 : ℝ) • (Complex.reLm ∘ₗ evalINegOne.toLinearMap) := by
    refine basisQuotientSpanXSqSubXXSqSubOne.ext fun i ↦ ?_
    rw [basisQuotientSpanXSqSubXXSqSubOne_apply, trace_mk_X_zero_pow_span_X_sq_sub_X_X_sq_sub_one]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_pow, evalOneOne_mk, evalNegOneOne_mk, evalINegOne_mk,
      Complex.reLm_coe, smul_eq_mul]
    fin_cases i <;> norm_num [Complex.I_sq]
  rw [h]
  simp [evalOneOne_mk, evalNegOneOne_mk, evalINegOne_mk]

/-- The coordinates `α(1, 1)`, `α(−1, 1)`, `Re (s α(i, −1))`, `Im (s α(i, −1))` of `α`. -/
private noncomputable def coordinates (s : ℂ) :
    (MvPolynomial (Fin 2) ℝ ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ))) →ₗ[ℝ]
      (Fin 4 → ℝ) :=
  LinearMap.pi ![evalOneOne.toLinearMap, evalNegOneOne.toLinearMap,
    Complex.reLm ∘ₗ LinearMap.mulLeft ℝ s ∘ₗ evalINegOne.toLinearMap,
    Complex.imLm ∘ₗ LinearMap.mulLeft ℝ s ∘ₗ evalINegOne.toLinearMap]

private theorem coordinates_mk (s : ℂ) (p : MvPolynomial (Fin 2) ℝ) :
    coordinates s (Ideal.Quotient.mk _ p) =
      ![eval ![1, 1] p, eval ![-1, 1] p, (s * aeval ![Complex.I, -1] p).re,
        (s * aeval ![Complex.I, -1] p).im] := by
  ext i
  fin_cases i <;>
    simp [coordinates, evalOneOne_mk, evalNegOneOne_mk, evalINegOne_mk]

/-- The values at `(1, 1)`, `(−1, 1)` and `(i, −1)` can be prescribed independently: the class of
`a (1 + x)(1 + y)/4 + b (1 − x)(1 + y)/4 + (Re w + Im w x)(1 − y)/2` takes the values `a`, `b`,
`w`. -/
private theorem exists_eval_eq (a b : ℝ) (w : ℂ) :
    ∃ p : MvPolynomial (Fin 2) ℝ, eval ![1, 1] p = a ∧ eval ![-1, 1] p = b ∧
      aeval ![Complex.I, -1] p = w := by
  refine ⟨C (a / 4) * (1 + X 0) * (1 + X 1) + C (b / 4) * (1 - X 0) * (1 + X 1) +
    (C (w.re / 2) + C (w.im / 2) * X 0) * (1 - X 1), ?_, ?_, ?_⟩
  · simp
    ring
  · simp
    ring
  · apply Complex.ext <;> simp <;> ring

private theorem bijective_coordinates {s : ℂ} (hs : s ≠ 0) :
    Function.Bijective (coordinates s) := by
  have hsurj : Function.Surjective (coordinates s) := fun t ↦ by
    obtain ⟨p, h₁, h₂, h₃⟩ := exists_eval_eq (t 0) (t 1) (s⁻¹ * ⟨t 2, t 3⟩)
    refine ⟨Ideal.Quotient.mk _ p, ?_⟩
    rw [coordinates_mk, h₁, h₂, h₃, mul_inv_cancel_left₀ hs]
    ext i
    fin_cases i <;> simp
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hsurj, hsurj⟩
  rw [finrank_quotient_span_X_sq_sub_X_X_sq_sub_one, Module.finrank_fin_fun]

/-- The value of the quadratic form of the trace form of `h` at the class of `q`. -/
private theorem traceFormOf_mk_mk (h q : MvPolynomial (Fin 2) ℝ) :
    (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf h
        (Ideal.Quotient.mk _ q) (Ideal.Quotient.mk _ q) =
      eval ![1, 1] h * eval ![1, 1] q ^ 2 + eval ![-1, 1] h * eval ![-1, 1] q ^ 2 +
        2 * (aeval ![Complex.I, -1] h * aeval ![Complex.I, -1] q ^ 2).re := by
  rw [Ideal.traceFormOf_apply, ← map_mul, ← map_mul, trace_mk_span_X_sq_sub_X_X_sq_sub_one]
  simp only [map_mul]
  -- `ring_nf` also normalizes the product under `Complex.re`, which `ring` treats as an atom.
  ring_nf

/-- The number of indices of a vector `![a, b, c, d]` at which a predicate holds. -/
private theorem ncard_setOf_vecCons (P : ℝ → Prop) [DecidablePred P] (a b c d : ℝ) :
    {i : Fin 4 | P (![a, b, c, d] i)}.ncard =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) +
        if P d then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  -- The two sides differ only in their (subsingleton) decidability instances.
  congr

/-- **The type of the trace forms of `ℝ[x, y] ⧸ (x² − y, y² − 1)`.** The positive index of the
trace form `α ↦ Tr (α² h)` is the number of real points `(1, 1)`, `(−1, 1)` at which `h` is
positive, plus one if `h` does not vanish at the complex point `(i, −1)`. The negative index is
the number of real points at which `h` is negative, plus one if `h(i, −1) ≠ 0`. -/
theorem sigPos_sigNeg_traceFormOf_span_X_sq_sub_X_X_sq_sub_one (h : MvPolynomial (Fin 2) ℝ) :
    sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf h).toQuadraticMap =
        (if 0 < eval ![1, 1] h then 1 else 0) + (if 0 < eval ![-1, 1] h then 1 else 0) +
          (if aeval ![Complex.I, -1] h = 0 then 0 else 1) ∧
      sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf h).toQuadraticMap =
        (if eval ![1, 1] h < 0 then 1 else 0) + (if eval ![-1, 1] h < 0 then 1 else 0) +
          if aeval ![Complex.I, -1] h = 0 then 0 else 1 := by
  set c := aeval ![Complex.I, -1] h with hc
  -- Write `c = s ^ 2`, with `s = 1` when `c = 0`, and let `e` be `2` or `0` accordingly.
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  let s : ℂ := if c = 0 then 1 else r
  let e : ℝ := if c = 0 then 0 else 2
  have hs : s ≠ 0 := by
    by_cases h0 : c = 0
    · simp [s, h0]
    · simp only [s, h0, ite_false]
      rintro rfl
      exact h0 (by rw [← hr]; ring)
  have hQ : QuadraticMap.Equivalent
      ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf h).toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ ![eval ![1, 1] h, eval ![-1, 1] h, e, -e]) := by
    refine ⟨⟨LinearEquiv.ofBijective _ (bijective_coordinates hs), fun v ↦ ?_⟩⟩
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply]
    rw [coordinates_mk, LinearMap.BilinMap.toQuadraticMap_apply,
      traceFormOf_mk_mk, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, ← hc]
    -- The term of the conjugate pair is `2 Re (c α(i, −1)²) = e ((Re z)² − (Im z)²)`.
    by_cases h0 : c = 0
    · rw [show e = 0 by simp [e, h0], h0]
      simp
      ring
    · rw [show s = r by simp [s, h0], show e = 2 by simp [e, h0], ← hr]
      simp only [Complex.mul_re, Complex.mul_im, sq]
      ring
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hQ,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ, ncard_setOf_vecCons (0 < ·),
    ncard_setOf_vecCons (· < 0)]
  by_cases h0 : c = 0 <;> simp [e, h0]

/-- The trace form of `y` on `ℝ[x, y] ⧸ (x² − y, y² − 1)` has type `(3, 1)`. -/
theorem sigPos_sigNeg_traceFormOf_X_one_span_X_sq_sub_X_X_sq_sub_one :
    sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 1)).toQuadraticMap = 3 ∧
      sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 1)).toQuadraticMap = 1 := by
  have h := sigPos_sigNeg_traceFormOf_span_X_sq_sub_X_X_sq_sub_one (X 1)
  norm_num at h
  exact h

/-- The trace form of `x` on `ℝ[x, y] ⧸ (x² − y, y² − 1)` has type `(2, 2)`. -/
theorem sigPos_sigNeg_traceFormOf_X_zero_span_X_sq_sub_X_X_sq_sub_one :
    sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0)).toQuadraticMap = 2 ∧
      sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0)).toQuadraticMap = 2 := by
  have h := sigPos_sigNeg_traceFormOf_span_X_sq_sub_X_X_sq_sub_one (X 0)
  norm_num at h
  exact h

/-- The trace form of `x − 2` on `ℝ[x, y] ⧸ (x² − y, y² − 1)` has type `(1, 3)`. -/
theorem sigPos_sigNeg_traceFormOf_X_zero_sub_two_span_X_sq_sub_X_X_sq_sub_one :
    sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0 - 2)).toQuadraticMap = 1 ∧
      sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0 - 2)).toQuadraticMap = 3 := by
  have h := sigPos_sigNeg_traceFormOf_span_X_sq_sub_X_X_sq_sub_one (X 0 - 2)
  norm_num [Complex.ext_iff] at h
  exact h

/-- The trace form of `2x + 1` on `ℝ[x, y] ⧸ (x² − y, y² − 1)` has type `(2, 2)`. -/
theorem sigPos_sigNeg_traceFormOf_two_mul_X_zero_add_one_span_X_sq_sub_X_X_sq_sub_one :
    sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (2 * X 0 + 1)).toQuadraticMap = 2 ∧
      sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
        Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (2 * X 0 + 1)).toQuadraticMap = 2 := by
  have h := sigPos_sigNeg_traceFormOf_span_X_sq_sub_X_X_sq_sub_one (2 * X 0 + 1)
  norm_num [Complex.ext_iff] at h
  exact h

/-- The trace form of `ℝ[x, y] ⧸ (x² − y, y² − 1)` has type `(3, 1)`. -/
theorem sigPos_sigNeg_traceForm_span_X_sq_sub_X_X_sq_sub_one :
    sigPos (Algebra.traceForm ℝ (MvPolynomial (Fin 2) ℝ ⧸
        (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)))).toQuadraticMap = 3 ∧
      sigNeg (Algebra.traceForm ℝ (MvPolynomial (Fin 2) ℝ ⧸
        (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)))).toQuadraticMap = 1 := by
  have h := sigPos_sigNeg_traceFormOf_span_X_sq_sub_X_X_sq_sub_one 1
  rw [Ideal.traceFormOf_one] at h
  norm_num at h
  exact h

/-- The trace forms of `1`, `y`, `x`, `x − 2` and `2x + 1` on `ℝ[x, y] ⧸ (x² − y, y² − 1)` have
signatures `2, 2, 0, −2, 0`, read off from their types. Mathematically these are the numbers of
real points `(±1, 1)` at which `h` is positive minus the numbers at which it is negative, which is
what `Ideal.signature_traceFormOf` gives for this ideal. -/
theorem signature_traceFormOf_span_X_sq_sub_X_X_sq_sub_one :
    (sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf 1).toQuadraticMap : ℤ) -
        sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf 1).toQuadraticMap = 2 ∧
      (sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 1)).toQuadraticMap : ℤ) -
        sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 1)).toQuadraticMap = 2 ∧
      (sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0)).toQuadraticMap : ℤ) -
        sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0)).toQuadraticMap = 0 ∧
      (sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0 - 2)).toQuadraticMap : ℤ) -
        sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (X 0 - 2)).toQuadraticMap = -2 ∧
      (sigPos ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (2 * X 0 + 1)).toQuadraticMap : ℤ) -
        sigNeg ((Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} :
          Ideal (MvPolynomial (Fin 2) ℝ)).traceFormOf (2 * X 0 + 1)).toQuadraticMap = 0 := by
  obtain ⟨h₁, h₁'⟩ := sigPos_sigNeg_traceForm_span_X_sq_sub_X_X_sq_sub_one
  obtain ⟨hy, hy'⟩ := sigPos_sigNeg_traceFormOf_X_one_span_X_sq_sub_X_X_sq_sub_one
  obtain ⟨hx, hx'⟩ := sigPos_sigNeg_traceFormOf_X_zero_span_X_sq_sub_X_X_sq_sub_one
  obtain ⟨hx₂, hx₂'⟩ := sigPos_sigNeg_traceFormOf_X_zero_sub_two_span_X_sq_sub_X_X_sq_sub_one
  obtain ⟨hx₁, hx₁'⟩ :=
    sigPos_sigNeg_traceFormOf_two_mul_X_zero_add_one_span_X_sq_sub_X_X_sq_sub_one
  rw [Ideal.traceFormOf_one, h₁, h₁', hy, hy', hx, hx', hx₂, hx₂', hx₁, hx₁']
  norm_num

/-- `ℝ[x, y] ⧸ (x² − y, y² − 1)` has two maximal ideals with residue field `ℝ`, the real points
`(±1, 1)`. This is read off from the type `(3, 1)` of its trace form by
`TauCeti.sigPos_sigNeg_traceForm`. -/
theorem card_maximalSpectrum_finrank_eq_one_span_X_sq_sub_X_X_sq_sub_one :
    Nat.card {𝔪 : MaximalSpectrum (MvPolynomial (Fin 2) ℝ ⧸
        (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ))) //
        Module.finrank ℝ (_ ⧸ 𝔪.asIdeal) = 1} = 2 := by
  obtain ⟨hpos, hneg⟩ := sigPos_sigNeg_traceForm_span_X_sq_sub_X_X_sq_sub_one
  obtain ⟨hpos', hneg'⟩ := sigPos_sigNeg_traceForm (MvPolynomial (Fin 2) ℝ ⧸
    (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ)))
  omega

/-- `ℝ[x, y] ⧸ (x² − y, y² − 1)` has one maximal ideal with residue field of dimension `2`, the
conjugate pair `(±i, −1)`. This is read off from the type `(3, 1)` of its trace form by
`TauCeti.sigPos_sigNeg_traceForm`. -/
theorem card_maximalSpectrum_finrank_eq_two_span_X_sq_sub_X_X_sq_sub_one :
    Nat.card {𝔪 : MaximalSpectrum (MvPolynomial (Fin 2) ℝ ⧸
        (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ))) //
        Module.finrank ℝ (_ ⧸ 𝔪.asIdeal) = 2} = 1 := by
  obtain ⟨-, hneg⟩ := sigPos_sigNeg_traceForm_span_X_sq_sub_X_X_sq_sub_one
  obtain ⟨-, hneg'⟩ := sigPos_sigNeg_traceForm (MvPolynomial (Fin 2) ℝ ⧸
    (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) ℝ)))
  omega

end TauCeti
