/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Riesz sums over unit classes as combinations of Dirichlet-character Riesz sums

The first Riesz sum of a coefficient function restricted to one unit class `u` modulo `q`, times
`φ(q)`, is a combination of the Riesz sums twisted by the Dirichlet characters modulo `q`, with
the coefficients `ψ(u⁻¹)`. This is the orthogonality relation
`DirichletCharacter.sum_char_inv_mul_char_eq` applied term by term.

## Main results

* `TauCeti.totient_mul_rieszSum_ite_eq_sum_mul_rieszSum`: for `q ≠ 0`, a unit `u` modulo `q`,
  `c : ℕ → ℂ` and `y : ℝ`,
  `φ(q) rieszSum(1_{n ≡ u} c, y) = ∑_ψ ψ(u⁻¹) rieszSum(ψ c, y)`.
-/

public section

open Finset

namespace TauCeti

/-- The first Riesz sum of `c` restricted to the integers in the unit class `u` modulo `q`,
times `φ(q)`, is `∑_ψ ψ(u⁻¹)` times the Riesz sum of `ψ c`, over the Dirichlet characters `ψ`
modulo `q`. -/
theorem totient_mul_rieszSum_ite_eq_sum_mul_rieszSum {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (c : ℕ → ℂ)
    (y : ℝ) :
    (q.totient : ℂ) * rieszSum (fun n ↦ if (n : ZMod q) = u then c n else 0) y =
      ∑ ψ : DirichletCharacter ℂ q, ψ ↑u⁻¹ * rieszSum (fun n ↦ ψ n * c n) y := by
  have hcoeff : (q.totient : ℂ) • (fun n : ℕ ↦ if (n : ZMod q) = u then c n else 0) =
      ∑ ψ : DirichletCharacter ℂ q, ψ ↑u⁻¹ • fun n : ℕ ↦ ψ n * c n := by
    funext n
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (n : ZMod q)
    rw [ZMod.inv_coe_unit] at h
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_assoc, ← sum_mul, h,
      eq_comm (a := (u : ZMod q)), mul_ite, ite_mul, mul_zero, zero_mul]
  rw [← rieszSum_smul, hcoeff, rieszSum_sum]
  simp_rw [rieszSum_smul]

end TauCeti
