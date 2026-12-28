/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Unordered pairs in elementary symmetric coordinates

The elementary symmetric chart `Sym.coeffEquiv K 2` sends the pair `x ::ₛ y ::ₛ .nil` to the lower
coefficients `(x y, -(x + y))` of `(X - x) (X - y)` (`Sym.coeffEquiv_pair`), and the monic
polynomial of `s : Sym K 2` is `X² + w₁ X + w₀` in the coordinates `w` of `s`
(`Sym.eval_toMonic_two`). Along two curves `a` and `b`, the derivative of the coordinates of the
pair `a t ::ₛ b t ::ₛ .nil` is `a' (b, -1) + b' (a, -1)` (`Sym.hasDerivAt_coeffEquiv_pair`).
-/

public section

open Polynomial

namespace Sym

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- The elementary symmetric coordinates of the pair `x ::ₛ y ::ₛ .nil` are `(x y, -(x + y))`. -/
theorem coeffEquiv_pair (x y : K) :
    coeffEquiv K 2 (x ::ₛ y ::ₛ .nil) = ![x * y, -(x + y)] :=
  coeffEquiv_two_apply rfl

/-- The monic polynomial of an unordered pair, in its elementary symmetric coordinates `w`, is
`X² + w₁ X + w₀`. -/
theorem eval_toMonic_two (s : Sym K 2) (x : K) :
    (toMonic s : K[X]).eval x = x ^ 2 + coeffEquiv K 2 s 1 * x + coeffEquiv K 2 s 0 := by
  rw [toMonic_eq_monicOfCoeff_coeffEquiv, TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_two]
  simp
  ring

/-- The derivative of the elementary symmetric coordinates of the pair `a t ::ₛ b t ::ₛ .nil` along
two curves `a` and `b` with derivatives `a'` and `b'` is `a' (b t, -1) + b' (a t, -1)`. -/
theorem hasDerivAt_coeffEquiv_pair {𝕜 K : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField K] [IsAlgClosed K] [NormedAlgebra 𝕜 K] {a b : 𝕜 → K} {a' b' : K}
    {t : 𝕜} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t ↦ coeffEquiv K 2 (a t ::ₛ b t ::ₛ .nil))
      (a' • ![b t, -1] + b' • ![a t, -1]) t := by
  simp only [coeffEquiv_pair]
  refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine (ha.mul hb).congr_deriv ?_
    simp
    ring
  · refine (ha.add hb).neg.congr_deriv ?_
    simp
    ring

end Sym
