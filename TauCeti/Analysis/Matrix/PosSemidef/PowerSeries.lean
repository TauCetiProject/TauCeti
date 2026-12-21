/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Entrywise power series of positive-semidefinite matrices

A power series `∑ cₚ tᵖ` with nonnegative coefficients, applied to every entry of a positive
semidefinite matrix where it converges, gives a positive-semidefinite matrix. Each term `cₚ K⊙ᵖ`
is a nonnegative multiple of a Schur power of `K`, positive semidefinite by the Schur product
theorem, and positive-semidefinite matrices form a closed cone. The index type may be infinite.

## Main declarations

* `Matrix.PosSemidef.tsum_mul_pow`: the entrywise sum `∑' p, cₚ K a b ^ p` of a
  positive-semidefinite matrix `K` is positive semidefinite.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups* (GTM 100, 1984),
  Chapter 3, §1.
-/

public section

open scoped ComplexOrder

/-- **Power series with nonnegative coefficients preserve positive semidefiniteness.** If `K` is
positive semidefinite, the coefficients `c p` are nonnegative and the series `∑ c p K a b ^ p`
converges at every entry, then the matrix of its sums is positive semidefinite. -/
theorem Matrix.PosSemidef.tsum_mul_pow {α 𝕜 : Type*} [RCLike 𝕜] {K : Matrix α α 𝕜}
    (hK : K.PosSemidef) {c : ℕ → 𝕜} (hc : ∀ p, 0 ≤ c p)
    (hs : ∀ a b, Summable fun p ↦ c p * K a b ^ p) :
    (Matrix.of fun a b ↦ ∑' p, c p * K a b ^ p).PosSemidef :=
  PosSemidef.of_hasSum (f := fun p ↦ c p • Matrix.of fun a b ↦ K a b ^ p)
    (Pi.hasSum.2 fun a ↦ Pi.hasSum.2 fun b ↦ (hs a b).hasSum)
    fun p ↦ (hK.hadamard_pow p).smul (hc p)
