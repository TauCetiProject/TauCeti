/-
Copyright (c) 2026 Guu Jincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guu Jincheng
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Determinant events of affine paths in a coordinate module

Each point follows the native affine `lineMap` of its endpoints. The determinant
uses the chords based at the first point as rows. Its polynomial is constructed from
the actual endpoint coordinates. One actual nonzero determinant sample implies finitely
many zero-determinant times; this does not classify all projection events of a diagram.
-/

public section

namespace AffineMap

variable {R : Type*} [CommRing R] (n : ℕ)

/-- The chord determinant polynomial of `n + 1` actual affine point paths in `Rⁿ`. -/
noncomputable def lineMapChordDetPolynomial (a b : Fin (n + 1) → Fin n → R) : Polynomial R :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    Polynomial.C (a i.succ j - a 0 j) +
      Polynomial.C ((b i.succ j - a i.succ j) - (b 0 j - a 0 j)) * Polynomial.X)

/-- Polynomial evaluation is the determinant of the actual moving chords. -/
theorem eval_lineMapChordDetPolynomial (a b : Fin (n + 1) → Fin n → R) (t : R) :
    (lineMapChordDetPolynomial n a b).eval t =
      Matrix.det (Matrix.of fun i j : Fin n => lineMap (a i.succ) (b i.succ) t j -
        lineMap (a 0) (b 0) t j) := by
  unfold lineMapChordDetPolynomial
  change (Polynomial.evalRingHom t) _ = _
  rw [RingHom.map_det]
  congr 1
  funext i j
  change (Polynomial.C (a i.succ j - a 0 j) +
    Polynomial.C ((b i.succ j - a i.succ j) - (b 0 j - a 0 j)) * Polynomial.X).eval t =
      lineMap (a i.succ) (b i.succ) t j - lineMap (a 0) (b 0) t j
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable [IsDomain R]

/-- One actual nonzero chord determinant sample gives finitely many determinant events. -/
theorem finite_lineMap_chord_det_zero_times (a b : Fin (n + 1) → Fin n → R)
    (h : ∃ t : R, Matrix.det (Matrix.of fun i j : Fin n => lineMap (a i.succ) (b i.succ) t j -
      lineMap (a 0) (b 0) t j) ≠ 0) :
    Set.Finite {t : R | Matrix.det (Matrix.of fun i j : Fin n => lineMap (a i.succ) (b i.succ) t j -
      lineMap (a 0) (b 0) t j) = 0} := by
  obtain ⟨t, ht⟩ := h
  have hp : lineMapChordDetPolynomial n a b ≠ 0 := by
    intro hp
    apply ht
    rw [← eval_lineMapChordDetPolynomial, hp, Polynomial.eval_zero]
  simpa only [Polynomial.IsRoot, eval_lineMapChordDetPolynomial] using
    Polynomial.finite_setOfPred_isRoot hp

end AffineMap
