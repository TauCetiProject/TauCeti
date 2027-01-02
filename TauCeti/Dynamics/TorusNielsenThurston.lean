/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.HyperbolicSet.Toral
public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo.UnitCircle
public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
public import TauCeti.Topology.Circle.MatrixAction
import Mathlib.Tactic

/-!
# The Nielsen–Thurston classification of `GL₂(ℤ)` and toral automorphisms

An element `A` of `GL₂(ℤ)`, equivalently an integer `2 × 2` matrix with determinant `±1`,
induces a homeomorphism `A.torusHomeomorph` of the two-torus `S¹ × S¹` and an Anosov
diffeomorphism `Diffeomorph.constSmul A` of `(ℝ / ℤ)²`. On the torus, the Nielsen–Thurston
trichotomy distinguishes three kinds of mapping classes, and for `GL₂(ℤ)` they are read off from
the trace `τ` and determinant `δ = ±1`:

* **periodic:** finite order. These are `δ = 1`, `|τ| < 2` (orders `3`, `4`, `6` for
  `τ = -1, 0, 1`), the central elements `±1`, and `δ = -1`, `τ = 0` (order `2`);
* **reducible:** the matrix fixes a primitive vector up to sign, i.e. preserves an essential
  simple closed curve. Equivalently `|τ| = 1 + δ` (`|τ| = 2` for `δ = 1`, `τ = 0` for
  `δ = -1`);
* **Anosov:** no eigenvalue lies on the unit circle, equivalently `1 + δ < |τ|`
  (`|τ| > 2` for `δ = 1`, `τ ≠ 0` for `δ = -1`).

The main results are:

* `TauCeti.Torus.isReducible_iff_abs_trace_eq`:
  `IsReducible A ↔ |trace A| = 1 + det A`;
* `TauCeti.Torus.isAnosov_iff_abs_trace` and
  `TauCeti.Torus.isAnosov_iff_spectrallyHyperbolic`: the Anosov criterion for the integer
  matrix, and its equivalence with the spectral criterion of Mathlib;
* `TauCeti.Torus.isPeriodic_iff`: the complete trace/determinant description of finite-order
  elements of `GL₂(ℤ)`, with explicit powers `A ^ 2 = 1`, `A ^ 3 = 1`, `A ^ 4 = 1` or
  `A ^ 6 = 1` in the elliptic cases;
* `TauCeti.Torus.isPeriodic_det_cases` and
  `TauCeti.Torus.isPeriodic_of_det_eq_neg_one_iff_trace_eq_zero`: the trace/determinant
  restrictions satisfied by every periodic element;
* `TauCeti.Torus.isPeriodic_or_isReducible_or_isAnosov`: every element of `GL₂(ℤ)` is periodic,
  reducible or Anosov;
* `TauCeti.Torus.isAnosov_iff_not_isPeriodic_and_not_isReducible`: Anosov elements are exactly
  the elements which are neither periodic nor reducible;
* `TauCeti.Torus.isAnosov_constSmul_iff_fin_two`: for every continuous Riemannian metric on the
  two-torus, `Diffeomorph.constSmul A` is Anosov exactly when `A` is Anosov (reusing
  `TauCeti.isAnosov_constSmul_iff_fin_two`);
* `TauCeti.Torus.isPeriodic_torusHomeomorph`, `TauCeti.Torus.isReducible_preserves_torusCurve`,
  `TauCeti.Torus.torusHomeomorph_torusCurve_apply`: periodic matrices give finite-order torus
  homeomorphisms and reducible matrices preserve the corresponding primitive `(p, q)`-curve.

The matrix core is purely algebraic. The torus interface uses the monomial homeomorphism
`Matrix.GeneralLinearGroup.torusHomeomorph` and the `(p, q)`-curves `TauCeti.torusCurve`.

## References

* W. P. Thurston, *On the geometry and dynamics of diffeomorphisms of surfaces*, Bull. Amer.
  Math. Soc. 19 (1988), 417–431.
* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446.
-/

public section

noncomputable section

open Bundle Function Matrix
open scoped Manifold

namespace TauCeti.Torus

/-! ### The three types -/

/-- A matrix `A ∈ GL₂(ℤ)` is **periodic** when it has finite order. -/
def IsPeriodic (A : GL (Fin 2) ℤ) : Prop := IsOfFinOrder A

/-- A matrix `A ∈ GL₂(ℤ)` is **reducible** when it fixes a primitive vector up to sign, that
is, when it preserves an essential simple closed curve of the torus. -/
def IsReducible (A : GL (Fin 2) ℤ) : Prop :=
  ∃ v : Fin 2 → ℤ, TauCeti.IsPrimitive v ∧
    ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = v ∨ (A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = -v)

/-- A matrix `A ∈ GL₂(ℤ)` is **Anosov** (equivalently, pseudo-Anosov for the torus) when its
trace and determinant satisfy the hyperbolic trace criterion `1 + det A < |trace A|`. -/
def IsAnosov (A : GL (Fin 2) ℤ) : Prop :=
  1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace|

/-- A matrix is periodic exactly when it is of finite order. -/
theorem isPeriodic_iff_isOfFinOrder (A : GL (Fin 2) ℤ) : IsPeriodic A ↔ IsOfFinOrder A :=
  Iff.rfl

/-! ### Trace and determinant of an integer matrix in `GL₂(ℤ)` -/

/-- The determinant of an element of `GL₂(ℤ)` is `±1`. -/
theorem det_eq_one_or_neg_one (A : GL (Fin 2) ℤ) :
    (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨ (A : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  have h : |(A : Matrix (Fin 2) (Fin 2) ℤ).det| = 1 :=
    Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 A.isUnit)
  exact (abs_eq zero_le_one).1 h

/-- The underlying matrix of a power is the power of the underlying matrix. -/
private theorem coe_pow_eq (A : GL (Fin 2) ℤ) (n : ℕ) :
    ((A ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n :=
  Units.val_pow_eq_pow_val (a := A) n

/-- The determinant of `A ^ n` is the `n`-th power of the determinant of `A`. -/
theorem det_pow_eq (A : GL (Fin 2) ℤ) (n : ℕ) :
    ((A ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det =
      (A : Matrix (Fin 2) (Fin 2) ℤ).det ^ n := by
  rw [coe_pow_eq, Matrix.det_pow]

/-- The trace of a power of `A` is the trace of the same power of its underlying matrix. -/
theorem trace_pow_eq (A : GL (Fin 2) ℤ) (n : ℕ) :
    ((A ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).trace := by
  rw [coe_pow_eq]

/-- The trace of `A ^ 2` is `trace A ^ 2 - 2 * det A`. -/
theorem trace_sq_eq (A : GL (Fin 2) ℤ) :
    ((A ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 2 * (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
  rw [trace_pow_eq, Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two]
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
  ring

/-! ### Powers and Cayley–Hamilton -/

/-- A power of `A` is the identity in `GL₂(ℤ)` exactly when the same power of its underlying
matrix is the identity matrix. -/
private theorem pow_eq_one_iff (A : GL (Fin 2) ℤ) {n : ℕ} :
    A ^ n = 1 ↔ (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n = 1 := by
  constructor
  · intro h
    rw [← coe_pow_eq, h, Matrix.GeneralLinearGroup.coe_one]
  · intro h
    apply Units.ext
    rw [coe_pow_eq, h, Matrix.GeneralLinearGroup.coe_one]

/-- The Cayley–Hamilton identity `A ^ 2 = trace A • A - det A • 1` for a `2 × 2` matrix. -/
private theorem sq_eq_trace_smul_sub_det_smul_one (A : GL (Fin 2) ℤ) :
    (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 =
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace • (A : Matrix (Fin 2) (Fin 2) ℤ) -
        (A : Matrix (Fin 2) (Fin 2) ℤ).det • 1 :=
  Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two _

/-- The identity matrix is periodic. -/
theorem isPeriodic_one : IsPeriodic (1 : GL (Fin 2) ℤ) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by simp⟩

/-- The central involution `-1` is periodic, of order two. -/
theorem isPeriodic_neg_one : IsPeriodic (-1 : GL (Fin 2) ℤ) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, ?_⟩
  apply Units.ext
  rw [coe_pow_eq]
  simp

/-- If `det A = 1` and `trace A = 0`, then `A ^ 2 = -1`, hence `A ^ 4 = 1`: `A` is periodic. -/
theorem isPeriodic_of_det_eq_one_trace_eq_zero (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0) : IsPeriodic A := by
  have h2 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = -1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one, hdet, htr]
    simp
  have h4 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
    norm_num
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, (pow_eq_one_iff A).mpr h4⟩

/-- If `det A = 1` and `trace A = 1`, then `A ^ 3 = -1`, hence `A ^ 6 = 1`: `A` is periodic. -/
theorem isPeriodic_of_det_eq_one_trace_eq_one (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 1) : IsPeriodic A := by
  have h2 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one, hdet, htr]
    simp
  have h3 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, h2, sub_mul, one_mul, ← sq, h2]
    abel
  have h6 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h3]
    norm_num
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, (pow_eq_one_iff A).mpr h6⟩

/-- If `det A = 1` and `trace A = -1`, then `A ^ 3 = 1`: `A` is periodic. -/
theorem isPeriodic_of_det_eq_one_trace_eq_neg_one (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -1) : IsPeriodic A := by
  have h2 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 =
      -(A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one, hdet, htr]
    simp
  have h3 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, h2, sub_mul, neg_mul, one_mul, ← sq, h2]
    abel
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, (pow_eq_one_iff A).mpr h3⟩

/-- If `det A = -1` and `trace A = 0`, then `A ^ 2 = 1`: `A` is periodic, of order two. -/
theorem isPeriodic_of_det_eq_neg_one_trace_eq_zero (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = -1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0) : IsPeriodic A := by
  have h2 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 1 := by
    rw [sq_eq_trace_smul_sub_det_smul_one, hdet, htr]
    simp
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, (pow_eq_one_iff A).mpr h2⟩

/-- **Periodic matrices of determinant one.** An element `A` of `GL₂(ℤ)` with determinant `1`
and `|trace A| < 2` has finite order (`3`, `4` or `6` according to `trace A = -1, 0, 1`). -/
theorem isPeriodic_of_det_eq_one_abs_trace_lt_two (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2) : IsPeriodic A := by
  have h := abs_lt.mp htr
  have hcases : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by omega
  rcases hcases with h | h | h
  · exact isPeriodic_of_det_eq_one_trace_eq_neg_one A hdet h
  · exact isPeriodic_of_det_eq_one_trace_eq_zero A hdet h
  · exact isPeriodic_of_det_eq_one_trace_eq_one A hdet h

/-- **Periodic matrices of determinant minus one.** An element `A` of `GL₂(ℤ)` with determinant
`-1` is periodic if and only if its trace is zero; then `A` has order two. -/
theorem isPeriodic_of_det_eq_neg_one_iff_trace_eq_zero (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = -1) :
    IsPeriodic A ↔ (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 := by
  constructor
  · intro hper
    by_contra htr
    -- `B = A ^ 2` is periodic of determinant `1` and trace `trace A ^ 2 + 2 > 2`.
    let B : GL (Fin 2) ℤ := A ^ 2
    have hpow : IsPeriodic B := hper.pow (n := 2)
    have hdet2 : (B : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [det_pow_eq, hdet]
      norm_num
    have htr2 : (B : Matrix (Fin 2) (Fin 2) ℤ).trace =
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 + 2 := by
      change ((A ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).trace = _
      rw [trace_sq_eq, hdet]
      ring
    have hgt : 2 < |(B : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
      rw [htr2]
      have hsq : 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 :=
        sq_pos_of_ne_zero htr
      have : 2 < (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 + 2 := by linarith
      simpa [abs_of_pos (by linarith : (0 : ℤ) < (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 + 2)]
        using this
    obtain ⟨n, hn, hpowB⟩ := isOfFinOrder_iff_pow_eq_one.mp hpow
    have htrn : (((B ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).trace = 2 := by
      rw [hpowB, Matrix.GeneralLinearGroup.coe_one, Matrix.trace_one]
      norm_num
    rw [trace_pow_eq] at htrn
    have hltn := Matrix.two_lt_abs_trace_pow (A := (B : Matrix (Fin 2) (Fin 2) ℤ))
      hdet2 hgt (n := n) (by omega)
    rw [htrn] at hltn
    norm_num at hltn
  · intro htr
    exact isPeriodic_of_det_eq_neg_one_trace_eq_zero A hdet htr

/-! ### Reducible matrices and the trace criterion -/

/-- If `A` fixes a nonzero vector, then `1 - A` is singular. -/
private theorem det_one_sub_eq_zero_of_mulVec_eq {A : Matrix (Fin 2) (Fin 2) ℤ} {v : Fin 2 → ℤ}
    (hv : v ≠ 0) (h : A *ᵥ v = v) : (1 - A).det = 0 := by
  by_contra hdet
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero (R := ℤ) hdet
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]

/-- If `A` negates a nonzero vector, then `1 + A` is singular. -/
private theorem det_one_add_eq_zero_of_mulVec_eq_neg {A : Matrix (Fin 2) (Fin 2) ℤ}
    {v : Fin 2 → ℤ} (hv : v ≠ 0) (h : A *ᵥ v = -v) : (1 + A).det = 0 := by
  by_contra hdet
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero (R := ℤ) hdet
  rw [Matrix.add_mulVec, Matrix.one_mulVec, h, add_neg_cancel]

/-- A singular `1 - A` fixes a primitive integer vector. -/
private theorem exists_primitive_mulVec_eq_of_det_one_sub_eq_zero {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (1 - A).det = 0) : ∃ v : Fin 2 → ℤ, TauCeti.IsPrimitive v ∧ A *ᵥ v = v := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hAv : A *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv
    exact (sub_eq_zero.mp hv).symm
  obtain ⟨d, w, hd, hw, rfl⟩ := TauCeti.exists_eq_zsmul_isPrimitive hv0
  have hdw : A *ᵥ w = w := by
    have hsm : d • (A *ᵥ w) = d • w := by
      rw [Matrix.mulVec_smul] at hAv
      exact hAv
    have hsub : d • ((A *ᵥ w) - w) = 0 := by
      rw [smul_sub, hsm, sub_self]
    have h0 : (A *ᵥ w) - w = 0 :=
      (smul_eq_zero.mp hsub).resolve_left (ne_of_gt hd)
    exact sub_eq_zero.mp h0
  exact ⟨w, hw, hdw⟩

/-- A singular `1 + A` negates a primitive integer vector. -/
private theorem exists_primitive_mulVec_eq_neg_of_det_one_add_eq_zero {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (1 + A).det = 0) : ∃ v : Fin 2 → ℤ, TauCeti.IsPrimitive v ∧ A *ᵥ v = -v := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hAv : A *ᵥ v = -v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
    exact eq_neg_of_add_eq_zero_right hv
  obtain ⟨d, w, hd, hw, rfl⟩ := TauCeti.exists_eq_zsmul_isPrimitive hv0
  have hdw : A *ᵥ w = -w := by
    have hsm : d • (A *ᵥ w) = d • (-w) := by
      rw [Matrix.mulVec_smul] at hAv
      rw [← smul_neg] at hAv
      exact hAv
    have hsub : d • ((A *ᵥ w) - (-w)) = 0 := by
      rw [smul_sub, hsm, sub_self]
    have h0 : (A *ᵥ w) - (-w) = 0 :=
      (smul_eq_zero.mp hsub).resolve_left (ne_of_gt hd)
    exact sub_eq_zero.mp h0
  exact ⟨w, hw, hdw⟩

/-- **Reducible matrices.** An element of `GL₂(ℤ)` fixes a primitive vector up to sign exactly
when `|trace A| = 1 + det A`: this reads `|trace A| = 2` for `det A = 1` and `trace A = 0` for
`det A = -1`. -/
theorem isReducible_iff_abs_trace_eq (A : GL (Fin 2) ℤ) :
    IsReducible A ↔ |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| =
      1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
  constructor
  · rintro ⟨v, hv, h | h⟩
    · have hv0 : v ≠ 0 := hv.ne_zero
      have hdet0 := det_one_sub_eq_zero_of_mulVec_eq hv0 h
      rw [Matrix.det_one_sub_fin_two] at hdet0
      have htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace =
          1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det := by linarith
      rw [htr]
      exact abs_of_nonneg (by
        rcases det_eq_one_or_neg_one A with hd | hd <;> rw [hd] <;> norm_num)
    · have hv0 : v ≠ 0 := hv.ne_zero
      have hdet0 := det_one_add_eq_zero_of_mulVec_eq_neg hv0 h
      rw [Matrix.det_one_add_fin_two] at hdet0
      have htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace =
          -(1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det) := by linarith
      rw [htr, abs_neg]
      exact abs_of_nonneg (by
        rcases det_eq_one_or_neg_one A with hd | hd <;> rw [hd] <;> norm_num)
  · intro htr
    have hcases : (A : Matrix (Fin 2) (Fin 2) ℤ).trace =
        1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det ∨
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace =
          -(1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det) := by
      have := (abs_eq (by
        rcases det_eq_one_or_neg_one A with hd | hd <;> rw [hd] <;> norm_num :
        (0 : ℤ) ≤ 1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det)).mp htr
      simpa [eq_comm] using this
    rcases hcases with h | h
    · have hdet0 : (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det = 0 := by
        rw [Matrix.det_one_sub_fin_two]; linarith
      obtain ⟨v, hv, hAv⟩ := exists_primitive_mulVec_eq_of_det_one_sub_eq_zero hdet0
      exact ⟨v, hv, Or.inl hAv⟩
    · have hdet0 : (1 + (A : Matrix (Fin 2) (Fin 2) ℤ)).det = 0 := by
        rw [Matrix.det_one_add_fin_two]; linarith
      obtain ⟨v, hv, hAv⟩ := exists_primitive_mulVec_eq_neg_of_det_one_add_eq_zero hdet0
      exact ⟨v, hv, Or.inr hAv⟩

/-- A reducible matrix is not Anosov. -/
theorem not_isAnosov_of_isReducible {A : GL (Fin 2) ℤ} (h : IsReducible A) : ¬ IsAnosov A := by
  rw [isReducible_iff_abs_trace_eq] at h
  unfold IsAnosov
  omega

/-! ### The Anosov criterion and its spectral form -/

/-- **Anosov matrices.** For `A ∈ GL₂(ℤ)`, the integer trace criterion `1 + det A < |trace A|`
is equivalent to the spectral statement that the real matrix of `A` is spectrally hyperbolic,
i.e. has no complex eigenvalue of modulus one. -/
theorem isAnosov_iff_spectrallyHyperbolic (A : GL (Fin 2) ℤ) :
    IsAnosov A ↔ ((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).IsSpectrallyHyperbolic := by
  have hdet : ((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).det =
      (((A : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ℝ) := (Int.cast_det _).symm
  have htr : ((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).trace =
      (((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ℝ) := by
    simp [Matrix.trace_fin_two]
  have habs : |((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).det| = 1 := by
    rw [hdet]
    rcases det_eq_one_or_neg_one A with hd | hd <;> rw [hd] <;> norm_num
  rw [Matrix.isSpectrallyHyperbolic_iff_fin_two habs, hdet, htr]
  unfold IsAnosov
  exact_mod_cast Iff.rfl

/-- A periodic matrix of determinant `-1` cannot be Anosov: its square has determinant `1` and
trace `trace A ^ 2 + 2 > 2`, contradicting the trace growth of hyperbolic matrices. -/
private theorem not_isAnosov_of_isPeriodic_of_det_eq_neg_one {A : GL (Fin 2) ℤ}
    (hper : IsPeriodic A) (hd : (A : Matrix (Fin 2) (Fin 2) ℤ).det = -1) : ¬ IsAnosov A := by
  intro hA
  have hgt : 0 < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
    unfold IsAnosov at hA; rw [hd] at hA; simpa using hA
  let B : GL (Fin 2) ℤ := A ^ 2
  have hpow : IsPeriodic B := hper.pow (n := 2)
  have hdet2 : (B : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [det_pow_eq, hd]; norm_num
  have htr2 : (B : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 + 2 := by
    change ((A ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).trace = _
    rw [trace_sq_eq, hd]; ring
  have hgt2 : 2 < |(B : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
    rw [htr2]
    have hsq : 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 :=
      sq_pos_of_ne_zero (abs_pos.mp hgt)
    have : 2 < (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 + 2 := by linarith
    simpa [abs_of_pos (by linarith : (0 : ℤ) < (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 + 2)]
      using this
  obtain ⟨n, hn, hpowB⟩ := isOfFinOrder_iff_pow_eq_one.mp hpow
  have htrn : (((B ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).trace = 2 := by
    rw [hpowB, Matrix.GeneralLinearGroup.coe_one, Matrix.trace_one]; norm_num
  rw [trace_pow_eq] at htrn
  have hlt := Matrix.two_lt_abs_trace_pow (A := (B : Matrix (Fin 2) (Fin 2) ℤ))
    hdet2 hgt2 (n := n) (by omega)
  rw [htrn] at hlt
  norm_num at hlt

/-- A periodic matrix cannot be Anosov. -/
theorem not_isAnosov_of_isPeriodic {A : GL (Fin 2) ℤ} (hper : IsPeriodic A) : ¬ IsAnosov A := by
  intro hA
  rcases det_eq_one_or_neg_one A with hd | hd
  · have hgt : 2 < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
      unfold IsAnosov at hA; rw [hd] at hA; simpa using hA
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hper
    have htr : (((A ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).trace = 2 := by
      rw [hpow, Matrix.GeneralLinearGroup.coe_one, Matrix.trace_one]
      norm_num
    rw [trace_pow_eq] at htr
    have hlt := Matrix.two_lt_abs_trace_pow (A := (A : Matrix (Fin 2) (Fin 2) ℤ)) hd hgt
      (n := n) (by omega)
    rw [htr] at hlt
    norm_num at hlt
  · exact not_isAnosov_of_isPeriodic_of_det_eq_neg_one hper hd hA

/-- A periodic element of `GL₂(ℤ)` has determinant `1` and `|trace| ≤ 2`, or determinant `-1`
and trace `0`. -/
theorem isPeriodic_det_cases {A : GL (Fin 2) ℤ} (hper : IsPeriodic A) :
    ((A : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
        |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 2) ∨
      ((A : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0) := by
  have hnot := not_isAnosov_of_isPeriodic hper
  rcases det_eq_one_or_neg_one A with hd | hd
  · refine Or.inl ⟨hd, ?_⟩
    unfold IsAnosov at hnot
    rw [hd] at hnot
    omega
  · refine Or.inr ⟨hd, ?_⟩
    unfold IsAnosov at hnot
    rw [hd] at hnot
    have hle : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 0 := by omega
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- For a nilpotent `N` (`N * N = 0`), `(1 + N) ^ n = 1 + n • N`. -/
private theorem one_add_pow_of_sq_eq_zero {R : Type*} [Ring R] {N : R} (hN : N * N = 0)
    (n : ℕ) : (1 + N) ^ n = 1 + (n : ℤ) • N := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      have h : (1 + (n : ℤ) • N) * (1 + N) = 1 + (n : ℤ) • N + N := by
        calc (1 + (n : ℤ) • N) * (1 + N)
            = (1 + (n : ℤ) • N) * 1 + (1 + (n : ℤ) • N) * N := by rw [mul_add]
          _ = (1 + (n : ℤ) • N) + (N + (n : ℤ) • (N * N)) := by
                rw [mul_one, add_mul, one_mul, smul_mul_assoc]
          _ = 1 + (n : ℤ) • N + N := by rw [hN, smul_zero, add_zero]
      rw [h]
      rw [show (1 : R) + (n : ℤ) • N + N = 1 + ((n + 1 : ℕ) : ℤ) • N by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel]

/-- A periodic determinant-one matrix of trace `2` is the identity. -/
private theorem eq_one_of_periodic_trace_two (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 2)
    (hper : IsPeriodic A) : A = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := A
  let N : Matrix (Fin 2) (Fin 2) ℤ := M - 1
  have hsq : M ^ 2 = (2 : ℤ) • M - 1 := by
    have h := sq_eq_trace_smul_sub_det_smul_one A
    rw [hdet, htr] at h
    simpa [M] using h
  have hN2 : N * N = 0 := by
    have h : (M - 1) * (M - 1) = M ^ 2 - (2 : ℤ) • M + 1 := by
      have h' : (M - 1) * (M - 1) = M * M - M - M + 1 := by noncomm_ring
      rw [h', sq, two_smul]
      abel
    change (M - 1) * (M - 1) = 0
    rw [h, hsq]
    simp
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hper
  have hpowM : M ^ n = 1 := by
    have := (pow_eq_one_iff A).mp hpow
    simpa [M] using this
  have hN : (n : ℤ) • N = 0 := by
    have hone : (1 + N) ^ n = 1 + (n : ℤ) • N := one_add_pow_of_sq_eq_zero hN2 n
    have hbase : 1 + N = M := by
      rw [show N = M - 1 from rfl]
      abel
    rw [hbase, hpowM] at hone
    simpa using hone.symm
  have hN0 : N = 0 := by
    have hn0 : (n : ℤ) ≠ 0 := by omega
    exact (smul_eq_zero.mp hN).resolve_left hn0
  have hM : M = 1 := by
    have h := sub_eq_zero.mp hN0
    simpa [N] using h
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_one]
  simpa [M] using hM

/-- A periodic determinant-one matrix of trace `-2` is the central involution `-1`. -/
private theorem eq_neg_one_of_periodic_trace_neg_two (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -2)
    (hper : IsPeriodic A) : A = -1 := by
  have hper2 : IsPeriodic (A ^ 2) := hper.pow (n := 2)
  have hdet2 : ((A ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [det_pow_eq, hdet]; norm_num
  have htr2 : ((A ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
    rw [trace_sq_eq, hdet, htr]; norm_num
  have hA2 : A ^ 2 = 1 := eq_one_of_periodic_trace_two (A ^ 2) hdet2 htr2 hper2
  let M : Matrix (Fin 2) (Fin 2) ℤ := A
  have hM2 : M ^ 2 = 1 := by
    have h := congrArg (fun B : GL (Fin 2) ℤ => (B : Matrix (Fin 2) (Fin 2) ℤ)) hA2
    simpa [M, coe_pow_eq, Matrix.GeneralLinearGroup.coe_one] using h
  have hCH : M ^ 2 = (-2 : ℤ) • M - 1 := by
    have h := sq_eq_trace_smul_sub_det_smul_one A
    rw [hdet, htr] at h
    simpa [M] using h
  rw [hM2] at hCH
  have h2 : (-2 : ℤ) • M = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h' : (-2 : ℤ) • M - 1 = 1 := hCH.symm
    have h'' : (-2 : ℤ) • M = 1 + 1 := by
      calc (-2 : ℤ) • M = (-2 : ℤ) • M - 1 + 1 := by abel
        _ = 1 + 1 := by rw [h']
    rw [h'', two_smul]
  have h3 : (-2 : ℤ) • M = (-2 : ℤ) • (-1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [h2]; norm_num
  have hMneg : M = -1 := by
    have hsub : (-2 : ℤ) • (M - (-1 : Matrix (Fin 2) (Fin 2) ℤ)) = 0 := by
      rw [smul_sub, h3, sub_self]
    have := (smul_eq_zero.mp hsub).resolve_left (by norm_num : (-2 : ℤ) ≠ 0)
    simpa using sub_eq_zero.mp this
  apply Units.ext
  rw [show (A : Matrix (Fin 2) (Fin 2) ℤ) = -1 from by simpa [M] using hMneg]
  rw [Units.val_neg, Matrix.GeneralLinearGroup.coe_one]

/-- **Complete trace/determinant classification of periodic elements of `GL₂(ℤ)`.** An element
`A` of `GL₂(ℤ)` has finite order exactly when one of the following holds: `det A = 1` and
`|trace A| < 2`; `A = 1`; `A = -1`; or `det A = -1` and `trace A = 0`. -/
theorem isPeriodic_iff (A : GL (Fin 2) ℤ) :
    IsPeriodic A ↔
      ((A : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
          |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2) ∨
        A = 1 ∨ A = -1 ∨
          ((A : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧
            (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0) := by
  constructor
  · intro hper
    rcases isPeriodic_det_cases hper with ⟨hd, hle⟩ | ⟨hd, htr⟩
    · by_cases hlt : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2
      · exact Or.inl ⟨hd, hlt⟩
      · have habs : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2 :=
          le_antisymm hle (le_of_not_gt hlt)
        have hcases : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 ∨
            (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 :=
          (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp habs
        rcases hcases with htr2 | htr2
        · exact Or.inr (Or.inl (eq_one_of_periodic_trace_two A hd htr2 hper))
        · exact Or.inr (Or.inr (Or.inl (eq_neg_one_of_periodic_trace_neg_two A hd htr2 hper)))
    · exact Or.inr (Or.inr (Or.inr ⟨hd, htr⟩))
  · rintro (⟨hd, hlt⟩ | rfl | rfl | ⟨hd, htr⟩)
    · exact isPeriodic_of_det_eq_one_abs_trace_lt_two A hd hlt
    · exact isPeriodic_one
    · exact isPeriodic_neg_one
    · exact isPeriodic_of_det_eq_neg_one_trace_eq_zero A hd htr

/-- **Anosov matrices are exactly the non-periodic, non-reducible matrices.** -/
theorem isAnosov_iff_not_isPeriodic_and_not_isReducible (A : GL (Fin 2) ℤ) :
    IsAnosov A ↔ ¬ IsPeriodic A ∧ ¬ IsReducible A := by
  constructor
  · intro hA
    exact ⟨fun hper => not_isAnosov_of_isPeriodic hper hA,
      fun hred => (not_isAnosov_of_isReducible hred) hA⟩
  · rintro ⟨hper, hred⟩
    -- If `A` is neither Anosov nor reducible, then `det A = 1` and `|trace A| < 2`,
    -- which is the elliptic (periodic) case.
    by_contra hA
    have htr_ne : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| ≠
        1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
      intro htr
      exact hred ((isReducible_iff_abs_trace_eq A).mpr htr)
    have hle : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤
        1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
      unfold IsAnosov at hA
      omega
    have hlt : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| <
        1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det := lt_of_le_of_ne hle htr_ne
    rcases det_eq_one_or_neg_one A with hd | hd
    · have htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2 := by
        rw [hd] at hlt; linarith
      exact hper (isPeriodic_of_det_eq_one_abs_trace_lt_two A hd htr)
    · rw [hd] at hlt
      exact absurd hlt (not_lt.mpr (abs_nonneg _))

/-- **The Nielsen–Thurston trichotomy for `GL₂(ℤ)`.** Every integer `2 × 2` matrix of
determinant `±1` is periodic, reducible or Anosov. -/
theorem isPeriodic_or_isReducible_or_isAnosov (A : GL (Fin 2) ℤ) :
    IsPeriodic A ∨ IsReducible A ∨ IsAnosov A := by
  by_cases hA : IsAnosov A
  · exact Or.inr (Or.inr hA)
  · by_cases hR : IsReducible A
    · exact Or.inr (Or.inl hR)
    · have hP : IsPeriodic A := by
        by_contra hP
        exact hA ((isAnosov_iff_not_isPeriodic_and_not_isReducible A).mpr ⟨hP, hR⟩)
      exact Or.inl hP

/-! ### Torus interfaces -/

/-- **The trace criterion for Anosov toral automorphisms.** For any continuous Riemannian
metric on the two-torus `(ℝ / ℤ)²`, the diffeomorphism `Diffeomorph.constSmul A` induced by
`A ∈ GL₂(ℤ)` is Anosov exactly when `A` is Anosov in the matrix sense. -/
theorem isAnosov_constSmul_iff_fin_two {p : ℝ} [Fact (0 < p)] (A : GL (Fin 2) ℤ)
    [RiemannianBundle
      (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) : (Fin 2 → AddCircle p) → Type _)]
    [IsContinuousRiemannianBundle (Fin 2 → ℝ)
      (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) : (Fin 2 → AddCircle p) → Type _)] :
    TauCeti.IsAnosov (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (Diffeomorph.constSmul (M := Fin 2 → AddCircle p)
          (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 A) ↔
      IsAnosov A := by
  rw [TauCeti.isAnosov_constSmul_iff_fin_two]
  unfold IsAnosov
  rfl

/-- A periodic matrix induces a periodic (finite-order) homeomorphism of the torus. -/
theorem isPeriodic_torusHomeomorph {A : GL (Fin 2) ℤ} (h : IsPeriodic A) :
    IsOfFinOrder A.torusHomeomorph := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← Matrix.GeneralLinearGroup.torusHomeomorphHom_apply A, ← map_pow, hpow, map_one]

/-- **The action of `A` on the `(p, q)`-curve.** The monomial torus homeomorphism of `A` sends
`torusCurve (v 0) (v 1)` to `torusCurve` of the vector `A *ᵥ v`. -/
theorem torusHomeomorph_torusCurve_apply (A : GL (Fin 2) ℤ) (v : Fin 2 → ℤ) (t : unitInterval) :
    A.torusHomeomorph (TauCeti.torusCurve (v 0) (v 1) t) =
      TauCeti.torusCurve (((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0)
        (((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1) t := by
  rw [Matrix.GeneralLinearGroup.torusHomeomorph_torusCurve]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Reducible matrices preserve the corresponding torus curve up to sign.** If `A` fixes a
primitive vector `v` up to sign, then `A.torusHomeomorph` preserves the image of the primitive
curve `torusCurve (v 0) (v 1)` up to orientation. -/
theorem isReducible_preserves_torusCurve {A : GL (Fin 2) ℤ} (h : IsReducible A) :
    ∃ v : Fin 2 → ℤ, TauCeti.IsPrimitive v ∧
      ∀ t : unitInterval,
        A.torusHomeomorph (TauCeti.torusCurve (v 0) (v 1) t) =
            TauCeti.torusCurve (v 0) (v 1) t ∨
          A.torusHomeomorph (TauCeti.torusCurve (v 0) (v 1) t) =
            TauCeti.torusCurve (-(v 0)) (-(v 1)) t := by
  rcases h with ⟨v, hv, h | h⟩
  · refine ⟨v, hv, fun t => Or.inl ?_⟩
    rw [torusHomeomorph_torusCurve_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    rw [h0, h1]
  · refine ⟨v, hv, fun t => Or.inr ?_⟩
    rw [torusHomeomorph_torusCurve_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply] at h0 h1
    rw [h0, h1]

/-! ### Examples -/

/-- Arnold's cat map is Anosov. -/
theorem isAnosov_catMapUnit : IsAnosov catMapUnit := by
  unfold IsAnosov
  rw [coe_catMapUnit, catMap_def]
  norm_num [Matrix.det_fin_two, Matrix.trace_fin_two]

/-- The cat map is neither periodic nor reducible. -/
theorem not_isPeriodic_and_not_isReducible_catMapUnit :
    ¬ IsPeriodic catMapUnit ∧ ¬ IsReducible catMapUnit :=
  (isAnosov_iff_not_isPeriodic_and_not_isReducible catMapUnit).mp isAnosov_catMapUnit

/-- The shear `!![1, 1; 0, 1]` is reducible and not Anosov: it fixes the horizontal curve. -/
theorem isReducible_of_shear {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) : IsReducible A := by
  rw [isReducible_iff_abs_trace_eq, hA]
  norm_num [Matrix.det_fin_two, Matrix.trace_fin_two]

/-- The shear is not Anosov. -/
theorem not_isAnosov_of_shear {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) : ¬ IsAnosov A := by
  unfold IsAnosov
  rw [hA]
  norm_num [Matrix.det_fin_two, Matrix.trace_fin_two]

/-- The quarter turn `!![0, -1; 1, 0]` is periodic of order four, not Anosov, and not
reducible. -/
theorem isPeriodic_of_rotation {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0]) : IsPeriodic A := by
  apply isPeriodic_of_det_eq_one_abs_trace_lt_two
  · rw [hA]; norm_num [Matrix.det_fin_two]
  · rw [hA]; norm_num [Matrix.trace_fin_two]

/-- The quarter turn is neither Anosov nor reducible. -/
theorem not_isAnosov_and_not_isReducible_of_rotation {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0]) :
    ¬ IsAnosov A ∧ ¬ IsReducible A := by
  have hper := isPeriodic_of_rotation hA
  constructor
  · intro hAn
    exact ((isAnosov_iff_not_isPeriodic_and_not_isReducible A).mp hAn).1 hper
  · intro hR
    have htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2 := by
      rw [isReducible_iff_abs_trace_eq] at hR
      rw [hR, hA]; norm_num [Matrix.det_fin_two]
    rw [hA] at htr
    norm_num [Matrix.trace_fin_two] at htr

/-- The order-six matrix `!![0, 1; -1, 1]` is periodic; its cube is `-1`. -/
theorem isPeriodic_of_orderSix {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 1]) : IsPeriodic A := by
  apply isPeriodic_of_det_eq_one_abs_trace_lt_two
  · rw [hA]; norm_num [Matrix.det_fin_two]
  · rw [hA]; norm_num [Matrix.trace_fin_two]

end TauCeti.Torus
