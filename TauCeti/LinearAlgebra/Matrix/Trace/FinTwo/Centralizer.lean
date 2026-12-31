/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Commutator traces in centralizers of `SL₂`

This file proves the trace identity of `SurfaceGroupCharacterVarieties` §0.8: for
`a, g, l ∈ SL₂(R)` with `l = α • 1 + β • g`, the trace of `⁅a, l⁆` is determined by the traces
of `a`, `g` and `a * g`:
`tr⁅a, l⁆ − 2 = β² (tr⁅a, g⁆ − 2)`.

The proof uses the identity `tr⁅A, B⁆ − 2 = −det(A B − B A)` from
`Matrix.SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two` and the Fricke identity
`trace_commutatorElement_fin_two`. It holds over an arbitrary commutative ring.

## Main results

* `TauCeti.trSL_commutatorElement_sub_two_of_eq_add_smul`: the compact form
  `trSL ⁅a, l⁆ − 2 = β² (trSL ⁅a, g⁆ − 2)`.
* `TauCeti.trSL_commutatorElement_of_eq_add_smul`: the expanded form
  `trSL ⁅a, l⁆ = 2 + β² (trSL a² + trSL (a g)² + trSL g² − trSL g · trSL a · trSL (a g) − 4)`.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), §7.1.
-/

public section

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace TauCeti

/-- The trace of an element of `SL(2, R)`, the trace of its underlying matrix. -/
abbrev trSL {R : Type*} [CommRing R] (A : SL(2, R)) : R :=
  (A : Matrix (Fin 2) (Fin 2) R).trace

/-- **Commutator traces in a centralizer, compact form.** If `l = α • 1 + β • g` in `SL₂(R)`,
then `tr⁅a, l⁆ − 2 = β² (tr⁅a, g⁆ − 2)`. No hypothesis on `α` is needed. -/
theorem trSL_commutatorElement_sub_two_of_eq_add_smul {R : Type*} [CommRing R]
    {a g l : SL(2, R)} {α β : R}
    (h : (l : Matrix (Fin 2) (Fin 2) R) = α • 1 + β • (g : Matrix (Fin 2) (Fin 2) R)) :
    trSL ⁅a, l⁆ - 2 = β ^ 2 * (trSL ⁅a, g⁆ - 2) := by
  have hcomm : (a : Matrix (Fin 2) (Fin 2) R) * (l : Matrix (Fin 2) (Fin 2) R) -
      (l : Matrix (Fin 2) (Fin 2) R) * (a : Matrix (Fin 2) (Fin 2) R) =
      β • ((a : Matrix (Fin 2) (Fin 2) R) * (g : Matrix (Fin 2) (Fin 2) R) -
        (g : Matrix (Fin 2) (Fin 2) R) * (a : Matrix (Fin 2) (Fin 2) R)) := by
    rw [h]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    module
  have hdet : ((a : Matrix (Fin 2) (Fin 2) R) * (l : Matrix (Fin 2) (Fin 2) R) -
      (l : Matrix (Fin 2) (Fin 2) R) * (a : Matrix (Fin 2) (Fin 2) R)).det =
      β ^ 2 * ((a : Matrix (Fin 2) (Fin 2) R) * (g : Matrix (Fin 2) (Fin 2) R) -
        (g : Matrix (Fin 2) (Fin 2) R) * (a : Matrix (Fin 2) (Fin 2) R)).det := by
    rw [hcomm, Matrix.det_smul, Fintype.card_fin]
  have htr1 : trSL ⁅a, l⁆ - 2 =
      -((a : Matrix (Fin 2) (Fin 2) R) * (l : Matrix (Fin 2) (Fin 2) R) -
        (l : Matrix (Fin 2) (Fin 2) R) * (a : Matrix (Fin 2) (Fin 2) R)).det := by
    simpa only [trSL] using
      (Matrix.SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two a l)
  have htr2 : trSL ⁅a, g⁆ - 2 =
      -((a : Matrix (Fin 2) (Fin 2) R) * (g : Matrix (Fin 2) (Fin 2) R) -
        (g : Matrix (Fin 2) (Fin 2) R) * (a : Matrix (Fin 2) (Fin 2) R)).det := by
    simpa only [trSL] using
      (Matrix.SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two a g)
  rw [htr1, hdet, htr2]
  ring

/-- **Commutator traces in a centralizer.** If `l = α • 1 + β • g` in `SL₂(R)`, then
`tr⁅a, l⁆ = 2 + β² (x² + y² + c² − c x y − 4)`, where `x = tr a`, `y = tr(a g)` and
`c = tr g`. -/
theorem trSL_commutatorElement_of_eq_add_smul {R : Type*} [CommRing R]
    {a g l : SL(2, R)} {α β : R}
    (h : (l : Matrix (Fin 2) (Fin 2) R) = α • 1 + β • (g : Matrix (Fin 2) (Fin 2) R)) :
    trSL ⁅a, l⁆ =
      2 + β ^ 2 * (trSL a ^ 2 + trSL (a * g) ^ 2 + trSL g ^ 2 -
        trSL g * trSL a * trSL (a * g) - 4) := by
  have hsub := trSL_commutatorElement_sub_two_of_eq_add_smul
    (a := a) (g := g) (l := l) (α := α) (β := β) h
  have hfricke := Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two a g
  have htr : trSL ⁅a, g⁆ =
      trSL a ^ 2 + trSL g ^ 2 + trSL (a * g) ^ 2 -
        trSL a * trSL g * trSL (a * g) - 2 := by
    simpa only [trSL] using hfricke
  have h1 : trSL ⁅a, l⁆ = 2 + β ^ 2 * (trSL ⁅a, g⁆ - 2) := by
    rw [← hsub]
    ring
  rw [h1, htr]
  ring

/-- A scalar matrix in `SL₂(R)` has trivial commutator traces: if `l = α • 1`, then
`tr⁅a, l⁆ = 2`. This is the `β = 0` case of `trSL_commutatorElement_of_eq_add_smul`. -/
theorem trSL_commutatorElement_of_eq_smul_one {R : Type*} [CommRing R]
    {a l : SL(2, R)} {α : R}
    (h : (l : Matrix (Fin 2) (Fin 2) R) = α • 1) :
    trSL ⁅a, l⁆ = 2 := by
  have h' : (l : Matrix (Fin 2) (Fin 2) R) =
      α • 1 + (0 : R) • ((1 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
    simpa using h
  have := trSL_commutatorElement_of_eq_add_smul (a := a) (g := 1) (l := l)
    (α := α) (β := 0) h'
  simpa using this

end TauCeti
