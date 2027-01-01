/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Matrix.Mul
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Vectors orthogonal to none of finitely many vectors

Over an infinite integral domain, finitely many hyperplanes `ν ⬝ᵥ x = 0` with `ν ≠ 0` do not cover
the space of coordinate vectors: the product of the linear forms `x ↦ ν ⬝ᵥ x` is a nonzero
polynomial, so it has a nonzero value. Over an infinite field this is
`Module.Dual.exists_forall_ne_zero_of_forall_exists`. Over `ℤ`, it gives an exponent of a Laurent
monomial whose weight is nonzero for each of finitely many nonzero weight vectors.
-/

public section

open Matrix

/-- Over an infinite integral domain, some vector is orthogonal to none of finitely many given
nonzero vectors. -/
theorem Set.Finite.exists_forall_dotProduct_ne_zero {n R : Type*} [Fintype n] [CommRing R]
    [IsDomain R] [Infinite R] {s : Set (n → R)} (hs : s.Finite) (h0 : (0 : n → R) ∉ s) :
    ∃ x : n → R, ∀ ν ∈ s, ν ⬝ᵥ x ≠ 0 := by
  classical
  have hp : ∏ ν ∈ hs.toFinset, ∑ i, MvPolynomial.C (ν i) * MvPolynomial.X i ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun ν hν h ↦ h0 ?_
    have hν0 : ν = 0 := funext fun i ↦ by
      simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single i (1 : R))) h
    exact hν0 ▸ hs.mem_toFinset.1 hν
  obtain ⟨x, hx⟩ := MvPolynomial.exists_eval_ne_zero hp
  refine ⟨x, fun ν hν ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  simpa [dotProduct] using hx ν (hs.mem_toFinset.2 hν)
