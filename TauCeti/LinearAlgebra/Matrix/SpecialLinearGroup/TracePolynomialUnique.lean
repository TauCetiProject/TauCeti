/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Chebyshev

/-!
# Uniqueness of two-generator trace polynomials

Let `F₂ = FreeGroup (Fin 2)` and let `w ∈ F₂`. A polynomial `P ∈ ℤ[x, y, z]` represents the trace
of `w` if for every commutative ring `R` and every pair `A, B ∈ SL(2, R)`,

`tr (ρ_w(A, B)) = P(tr A, tr B, tr (A B))`.

This file proves that such a `P` is **unique** if it exists: the evaluation map which assigns to
`w` and `P` the function `(A, B) ↦ P(tr A, tr B, tr (A B))` is injective in `P`. This is the
uniqueness half of `SurfaceGroupCharacterVarieties` §0.5's `existsUnique_tracePolynomial_two`; the
existence half (constructing `P_w` for every reduced word) is separate.

The proof uses a **generic pair** over a quadratic extension of `ℤ[x, y, z]`: in
`T = AdjoinRoot (X^2 + z X + 1)` (over `MvPolynomial (Fin 3) ℤ`) with root `q`, the matrices
`A = [[x, 1], [-1, 0]]` and `B = [[0, q], [q + z, y]]` have determinant one and
`tr A = x`, `tr B = y`, `tr (A B) = z`. Evaluating two representing polynomials at this pair gives
`P(x, y, z) = Q(x, y, z)` in `T`; the map `MvPolynomial (Fin 3) ℤ → T` is injective because it is
the inclusion `x, y, z ↦ traceX, traceY, traceZ` into an extension ring of the polynomial ring
(`AdjoinRoot.of` is injective for a monic polynomial of positive degree).

## Main result

* `TauCeti.tracePolynomial_two_unique`: two integer polynomials representing the trace of the same
  word `w ∈ F₂` on all pairs in `SL(2, R)` are equal.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped MatrixGroups

namespace TauCeti

universe u

/-- The polynomial ring in three variables over `ℤ` for the trace coordinates `(x, y, z)`. -/
private abbrev TraceBase := MvPolynomial (Fin 3) ℤ

/-- The quadratic `X² + z X + 1` over `ℤ[x, y, z]` used to construct a generic pair. -/
private noncomputable def traceQuadratic : Polynomial TraceBase :=
  X ^ 2 + C (MvPolynomial.X 2) * X + 1

private lemma traceQuadratic_monic : traceQuadratic.Monic := by
  rw [traceQuadratic]
  monicity!

private lemma traceQuadratic_degree_pos : 0 < traceQuadratic.degree := by
  rw [traceQuadratic]
  have h : (X ^ 2 + C (MvPolynomial.X 2) * X + 1 : Polynomial TraceBase).degree = 2 := by
    compute_degree!
  rw [h]
  norm_num

/-- The quadratic extension `T` of `ℤ[x, y, z]` in which the generic pair lives. -/
private abbrev TraceRing := AdjoinRoot traceQuadratic

/-- The root `q` of `X² + z X + 1` in the generic extension. -/
private noncomputable def traceRoot : TraceRing := AdjoinRoot.root traceQuadratic

/-- The image of `x = X 0` in the generic extension. -/
private noncomputable def traceX : TraceRing :=
  AdjoinRoot.of traceQuadratic (MvPolynomial.X 0)

/-- The image of `y = X 1` in the generic extension. -/
private noncomputable def traceY : TraceRing :=
  AdjoinRoot.of traceQuadratic (MvPolynomial.X 1)

/-- The image of `z = X 2` in the generic extension. -/
private noncomputable def traceZ : TraceRing :=
  AdjoinRoot.of traceQuadratic (MvPolynomial.X 2)

private lemma traceRoot_sq_add_mul_add_one : traceRoot ^ 2 + traceZ * traceRoot + 1 = 0 := by
  have h := AdjoinRoot.aeval_eq (f := traceQuadratic) traceQuadratic
  rw [AdjoinRoot.mk_self] at h
  rw [traceQuadratic] at h
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    AdjoinRoot.algebraMap_eq] at h
  rw [← traceQuadratic] at h
  simpa [traceRoot, traceZ] using h

private def uliftRingHom : TraceRing →+* ULift.{u} TraceRing where
  toFun := ULift.up
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_zero' := rfl

private noncomputable def genericAULift : SL(2, ULift.{u} TraceRing) :=
  ⟨!![ULift.up traceX, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private noncomputable def genericBULift : SL(2, ULift.{u} TraceRing) :=
  ⟨!![0, ULift.up traceRoot; ULift.up traceRoot + ULift.up traceZ, ULift.up traceY], by
    have h' : (ULift.up traceRoot : ULift.{u} TraceRing) ^ 2 +
        ULift.up traceZ * ULift.up traceRoot + 1 = 0 := by
      change (ULift.up (traceRoot ^ 2 + traceZ * traceRoot + 1) : ULift.{u} TraceRing) =
        ULift.up 0
      rw [traceRoot_sq_add_mul_add_one]
    simp [Matrix.det_fin_two]
    linear_combination -h'⟩

private lemma genericAULift_trace :
    (genericAULift : Matrix (Fin 2) (Fin 2) (ULift.{u} TraceRing)).trace =
      ULift.up traceX := by
  simp [genericAULift, Matrix.trace_fin_two]

private lemma genericBULift_trace :
    (genericBULift : Matrix (Fin 2) (Fin 2) (ULift.{u} TraceRing)).trace =
      ULift.up traceY := by
  simp [genericBULift, Matrix.trace_fin_two]

private lemma genericABULift_trace :
    ((genericAULift * genericBULift : SL(2, ULift.{u} TraceRing)) :
        Matrix (Fin 2) (Fin 2) (ULift.{u} TraceRing)).trace = ULift.up traceZ := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [genericAULift, genericBULift, Matrix.trace_fin_two]

/-- **Uniqueness of two-generator trace polynomials.** If two integer polynomials `P`, `Q` in
`x = X 0`, `y = X 1`, `z = X 2` both represent the trace of the same word `w ∈ F₂` on every pair
of matrices in `SL(2, R)` over every commutative ring `R`, then `P = Q`. -/
theorem tracePolynomial_two_unique (w : FreeGroup (Fin 2)) (P Q : MvPolynomial (Fin 3) ℤ)
    (hP : ∀ {R : Type u} [CommRing R] (A B : SL(2, R)),
      (((FreeGroup.lift ![A, B] w : SL(2, R)) :
          Matrix (Fin 2) (Fin 2) R).trace) =
        MvPolynomial.aeval
          ![(A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
            ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] P)
    (hQ : ∀ {R : Type u} [CommRing R] (A B : SL(2, R)),
      (((FreeGroup.lift ![A, B] w : SL(2, R)) :
          Matrix (Fin 2) (Fin 2) R).trace) =
        MvPolynomial.aeval
          ![(A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
            ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] Q) :
    P = Q := by
  have hP' := @hP (ULift.{u} TraceRing) _ genericAULift genericBULift
  have hQ' := @hQ (ULift.{u} TraceRing) _ genericAULift genericBULift
  simp only [genericAULift_trace, genericBULift_trace, genericABULift_trace] at hP' hQ'
  have hEq : MvPolynomial.aeval ![ULift.up traceX, ULift.up traceY, ULift.up traceZ] P =
      MvPolynomial.aeval ![ULift.up traceX, ULift.up traceY, ULift.up traceZ] Q :=
    hP'.symm.trans hQ'
  have h_of_eval : ∀ R' : MvPolynomial (Fin 3) ℤ,
      MvPolynomial.aeval ![ULift.up traceX, ULift.up traceY, ULift.up traceZ] R' =
        ULift.up (AdjoinRoot.of traceQuadratic R') := by
    intro R'
    have hv : (![ULift.up traceX, ULift.up traceY, ULift.up traceZ] :
        Fin 3 → ULift.{u} TraceRing) =
        fun i => uliftRingHom (AdjoinRoot.of traceQuadratic (MvPolynomial.X i)) := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    have hmap := MvPolynomial.map_aeval
      (g := (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ))
      (φ := uliftRingHom.comp (AdjoinRoot.of traceQuadratic)) R'
    rw [MvPolynomial.aeval_X_left_apply] at hmap
    have hcomp : (uliftRingHom.comp (AdjoinRoot.of traceQuadratic)).comp
        (algebraMap ℤ (MvPolynomial (Fin 3) ℤ)) =
        algebraMap ℤ (ULift.{u} TraceRing) := by
      ext z
      simp
    rw [hcomp] at hmap
    exact hmap.symm
  have h_of_inj : Function.Injective (AdjoinRoot.of traceQuadratic) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos traceQuadratic_monic traceQuadratic_degree_pos
  have h_up_inj : Function.Injective uliftRingHom := fun _ _ h => ULift.up_injective h
  refine h_of_inj (h_up_inj ?_)
  change ULift.up (AdjoinRoot.of traceQuadratic P) =
    ULift.up (AdjoinRoot.of traceQuadratic Q)
  rw [← h_of_eval P, ← h_of_eval Q]
  exact hEq

end TauCeti
