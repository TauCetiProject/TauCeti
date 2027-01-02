/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The Fricke–Klein relation for triples in `SL₂`

For a triple `A, B, C ∈ SL₂(R)` over a commutative ring `R`, let
`x = tr A`, `y = tr B`, `z = tr C`, `u = tr (A B)`, `v = tr (B C)`, `w = tr (A C)`,
`t = tr (A B C)` and `t' = tr (A C B)`. The two three-generator Fricke identities give

* `t + t' = x v + y w + z u − x y z`, and
* `t t' = x² + y² + z² + u² + v² + w² − x y u − y z v − x z w + u v w − 4`,

so `t` and `t'` are the roots of the monic quadratic `T² − P T + Q`, the **Fricke–Klein
relation** `x₆² − P x₆ + Q` in the seven trace coordinates
`(x, y, z, u, w, v, t) = (tr A, tr B, tr C, tr AB, tr AC, tr BC, tr ABC)`.

This file defines the seven coordinates (`tripleTraceCoords`) and the Fricke–Klein polynomial
(`frickeKlein`) exactly as in
`SurfaceGroupCharacterVarieties/Suggested.lean`, proves that `frickeKlein` vanishes at the trace
coordinates of every triple, and records the root and discriminant forms. The deeper statements
that `frickeKlein` generates all relations among the seven coordinates
(`frickeKlein_dvd_iff`, `ker_tripleTracePolys_eq_span_frickeKlein`) are not proved here.

## Main results

* `TauCeti.tripleTraceCoords`, `TauCeti.frickeKlein`.
* `TauCeti.frickeKlein_eval_tripleTraceCoords`: the Fricke–Klein relation on `SL₂(R)³`.
* `TauCeti.frickeKlein_eval_tripleTraceCoords_otherRoot`: the relation for `tr (A C B)`.
* `TauCeti.trace_mul_mul_add_eq_frickeKleinP`,
  `TauCeti.trace_mul_mul_mul_eq_frickeKleinQ`: the sum and product of `tr (A B C)` and
  `tr (A C B)` in terms of `P` and `Q`.
* `TauCeti.trace_mul_mul_quadratic`, `TauCeti.trace_mul_mul_quadratic'` and
  `TauCeti.trace_mul_mul_discriminant`: the root and discriminant identities.
-/

public section

noncomputable section

open Matrix
open scoped MatrixGroups

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The six-trace linear coefficient `P = x v + y w + z u − x y z` of the Fricke–Klein
quadratic, where `u = tr (A B)`, `v = tr (B C)`, `w = tr (A C)`. -/
def frickeKleinP (x y z u v w : R) : R := x * v + y * w + z * u - x * y * z

/-- The six-trace constant coefficient
`Q = x² + y² + z² + u² + v² + w² − x y u − y z v − x z w + u v w − 4` of the Fricke–Klein
quadratic. -/
def frickeKleinQ (x y z u v w : R) : R :=
  x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 - x * y * u - y * z * v - x * z * w +
    u * w * v - 4

/-- The seven trace coordinates
`(x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, x₁₂₃) = (tr A, tr B, tr C, tr AB, tr AC, tr BC, tr ABC)` of a
triple in `SL₂(R)`. -/
def tripleTraceCoords (A B C : SL(2, R)) : Fin 7 → R :=
  ![ (A : Matrix (Fin 2) (Fin 2) R).trace,
     (B : Matrix (Fin 2) (Fin 2) R).trace,
     (C : Matrix (Fin 2) (Fin 2) R).trace,
     ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace,
     ((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace,
     ((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace,
     ((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ]

/-- The **Fricke–Klein polynomial** `x₁₂₃² − P x₁₂₃ + Q` in the seven coordinates, with `P` and
`Q` as in `frickeKleinP` and `frickeKleinQ`. -/
def frickeKlein (R : Type*) [CommRing R] : MvPolynomial (Fin 7) R :=
  let x : Fin 7 → MvPolynomial (Fin 7) R := MvPolynomial.X
  x 6 ^ 2 - (x 0 * x 5 + x 1 * x 4 + x 2 * x 3 - x 0 * x 1 * x 2) * x 6 +
    (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 - x 0 * x 1 * x 3 -
      x 1 * x 2 * x 5 - x 0 * x 2 * x 4 + x 3 * x 4 * x 5 - 4)

/-- The sum of the traces of `A B C` and `A C B` is the six-trace coefficient `P`. -/
theorem trace_mul_mul_add_eq_frickeKleinP (A B C : SL(2, R)) :
    ((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace +
        ((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      frickeKleinP ((A : Matrix (Fin 2) (Fin 2) R).trace)
        ((B : Matrix (Fin 2) (Fin 2) R).trace)
        ((C : Matrix (Fin 2) (Fin 2) R).trace)
        (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
        (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
        (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) := by
  simpa only [frickeKleinP, SpecialLinearGroup.coe_mul] using
    (Matrix.SpecialLinearGroup.trace_mul_mul_add_trace_mul_mul_fin_two A B C)

/-- The product of the traces of `A B C` and `A C B` is the six-trace coefficient `Q`. -/
theorem trace_mul_mul_mul_eq_frickeKleinQ (A B C : SL(2, R)) :
    ((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace *
        ((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      frickeKleinQ ((A : Matrix (Fin 2) (Fin 2) R).trace)
        ((B : Matrix (Fin 2) (Fin 2) R).trace)
        ((C : Matrix (Fin 2) (Fin 2) R).trace)
        (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
        (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
        (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) := by
  rw [Matrix.SpecialLinearGroup.trace_mul_mul_mul_trace_mul_mul_fin_two A B C]
  simp only [frickeKleinQ, SpecialLinearGroup.coe_mul]
  ring

/-- The trace `tr (A B C)` satisfies the Fricke–Klein quadratic
`T² − P T + Q = 0`. -/
theorem trace_mul_mul_quadratic (A B C : SL(2, R)) :
    (((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) ^ 2 -
        frickeKleinP ((A : Matrix (Fin 2) (Fin 2) R).trace)
            ((B : Matrix (Fin 2) (Fin 2) R).trace)
            ((C : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) *
          (((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) +
        frickeKleinQ ((A : Matrix (Fin 2) (Fin 2) R).trace)
            ((B : Matrix (Fin 2) (Fin 2) R).trace)
            ((C : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) = 0 := by
  have hsum := trace_mul_mul_add_eq_frickeKleinP A B C
  have hprod := trace_mul_mul_mul_eq_frickeKleinQ A B C
  linear_combination (((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) * hsum -
    hprod

/-- The trace `tr (A C B)` satisfies the same Fricke–Klein quadratic. -/
theorem trace_mul_mul_quadratic' (A B C : SL(2, R)) :
    (((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) ^ 2 -
        frickeKleinP ((A : Matrix (Fin 2) (Fin 2) R).trace)
            ((B : Matrix (Fin 2) (Fin 2) R).trace)
            ((C : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) *
          (((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) +
        frickeKleinQ ((A : Matrix (Fin 2) (Fin 2) R).trace)
            ((B : Matrix (Fin 2) (Fin 2) R).trace)
            ((C : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
            (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) = 0 := by
  have hsum := trace_mul_mul_add_eq_frickeKleinP A B C
  have hprod := trace_mul_mul_mul_eq_frickeKleinQ A B C
  linear_combination (((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) * hsum -
    hprod

/-- The discriminant of the Fricke–Klein quadratic is the square of the difference of its two
roots: `(t − t')² = P² − 4Q`. -/
theorem trace_mul_mul_discriminant (A B C : SL(2, R)) :
    ((((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) -
        (((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)) ^ 2 =
      (frickeKleinP ((A : Matrix (Fin 2) (Fin 2) R).trace)
          ((B : Matrix (Fin 2) (Fin 2) R).trace)
          ((C : Matrix (Fin 2) (Fin 2) R).trace)
          (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
          (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
          (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)) ^ 2 -
        4 * frickeKleinQ ((A : Matrix (Fin 2) (Fin 2) R).trace)
          ((B : Matrix (Fin 2) (Fin 2) R).trace)
          ((C : Matrix (Fin 2) (Fin 2) R).trace)
          (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
          (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
          (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) := by
  have hsum := trace_mul_mul_add_eq_frickeKleinP A B C
  have hq := trace_mul_mul_quadratic A B C
  have hq' := trace_mul_mul_quadratic' A B C
  have hprod := trace_mul_mul_mul_eq_frickeKleinQ A B C
  linear_combination hq + hq' - 2 * hprod +
    frickeKleinP ((A : Matrix (Fin 2) (Fin 2) R).trace)
      ((B : Matrix (Fin 2) (Fin 2) R).trace)
      ((C : Matrix (Fin 2) (Fin 2) R).trace)
      (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
      (((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace)
      (((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) * hsum

/-- **The Fricke–Klein relation on `SL₂(R)³`**: evaluating `frickeKlein R` at the seven trace
coordinates of any triple `A, B, C ∈ SL₂(R)` gives zero. -/
theorem frickeKlein_eval_tripleTraceCoords (A B C : SL(2, R)) :
    MvPolynomial.eval (tripleTraceCoords A B C) (frickeKlein R) = 0 := by
  have h := trace_mul_mul_quadratic A B C
  convert h using 1
  · simp [frickeKlein, tripleTraceCoords, frickeKleinP, frickeKleinQ]
    ring

/-- The Fricke–Klein relation also holds for the other root `tr (A C B)`, i.e. after updating the
seventh coordinate of `tripleTraceCoords`. -/
theorem frickeKlein_eval_tripleTraceCoords_otherRoot (A B C : SL(2, R)) :
    MvPolynomial.eval
        (Function.update (tripleTraceCoords A B C) 6
          (((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace))
        (frickeKlein R) = 0 := by
  have h := trace_mul_mul_quadratic' A B C
  convert h using 1
  · simp [frickeKlein, tripleTraceCoords, frickeKleinP, frickeKleinQ, Function.update]
    ring

end TauCeti
