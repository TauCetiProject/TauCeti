/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.MultiplierMatrix
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial

/-!
# The modular equation at the norm of a lattice endomorphism

Let `α` preserve the lattice `ℤ τ + ℤ`. Its multiplication matrix gives a Möbius transformation
fixing `τ`, of determinant `|α|²` and denominator `α` at `τ`. At squarefree norm the matrix is
primitive, so the modular equation at that very level vanishes on the diagonal. For an
endomorphism of prime norm `p`, this gives the level required for subsequent reduction modulo `p`
in Cox, *Primes of the Form x² + ny²*, proof of Theorem 11.1(ii), p. 238.

## Provenance

The diagonal-root proof adapts Xiangmiao Yin’s `Cox.prime_norm_diagonal_root` from
[SmwYin/XYin](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L44-L77).
-/

public section

open UpperHalfPlane FixedDetMatrices

namespace TauCeti.ModularForm

/-- At a squarefree norm of a lattice multiplier, `j(τ)` is a root of the cyclic-isogeny
polynomial of that level. In particular, a multiplier of norm `p` gives the diagonal equation
at the specified prime `p`. -/
theorem isRoot_cyclicIsogenyPolynomial_j_of_mem_leftOrder {τ : ℍ} {α : ℂ} {n : ℕ}
    (hn : Squarefree n) (hα : α ∈ τ.periodPair.lattice.leftOrder) (hN : Complex.normSq α = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    (cyclicIsogenyPolynomial n j τ).IsRoot (j τ) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨A, hfix, -⟩ :=
    UpperHalfPlane.exists_smul_eq_and_denom_eq_of_mem_leftOrder hn.ne_zero hα hN
  simpa only [hfix] using isRoot_cyclicIsogenyPolynomial j_smul_SL2Z
    (isPrimitive_of_squarefree (Int.squarefree_natCast.mpr hn) A) τ

end TauCeti.ModularForm
