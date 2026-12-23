/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Matrix.Determinant.AddValuation
public import TauCeti.LinearAlgebra.Basis.AddValuation

/-!
# Valuation bounds for determinants of semilinear iterates

Assign each basis vector an initial weight `b i` and a slope `s i`. An entry in row `i`
and column `j` of a semilinear operator has weight at least `b i - b j + s i` if it
carries the initial filtration into the filtration shifted by the row slope.
If the scalar endomorphism never decreases valuations and the operator only sends
vectors towards weakly smaller slopes, the coordinates of the iterates of a vector
starting in the initial filtration have bounds `b i + m * s i` at step `m`.
In the determinant of the first `n` iterates, each pair of slopes contributes at least
its minimum, independently of row order. The bound also holds when leading terms cancel.
-/

public section

open Module

variable {R K V : Type*} [CommRing R] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module R V] {n : ℕ}

/-- Lower bound for the valuation of the determinant of the first `n` iterates of `x`,
starting at the zeroth iterate. No linear independence assumption is needed. -/
theorem Module.Basis.le_addValuation_det_iterate
    (B : Basis (Fin n) R V) (v : AddValuation R (WithTop K))
    (σ : R →+* R) (hv : ∀ z, v z ≤ v (σ z)) (D : V →ₛₗ[σ] V)
    (b s : Fin n → K)
    (hD : ∀ i j, B.repr (D (B j)) i ≠ 0 →
      ↑(b i - b j + s i) ≤ v (B.repr (D (B j)) i) ∧ s i ≤ s j)
    (x : V) (hx : ∀ i, ↑(b i) ≤ v (B.repr x i)) :
    ↑((∑ i, b i) + ((n : K) - 1) / 2 * ∑ i, s i - (∑ i, ∑ j, |s i - s j|) / 4) ≤
      v (B.det fun i ↦ D^[i.val] x) := by
  rw [Basis.det_apply]
  apply Matrix.le_addValuation_det_of_affine_le
  intro i j
  rw [Basis.toMatrix_apply]
  exact Module.Basis.le_addValuation_repr_iterate B v σ hv D b s hD x hx j.val i
