/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.MarkedIdeal.Companion

/-!
# Examples of companions of marked ideals

These examples compute `TauCeti.MarkedIdeal.companion` for a marked monomial ideal and its
factorization in `ℚ[x, y]` with `x = X 0` and `y = X 1`, in the two branches `c < b` and `b ≤ c`
of the definition, and for the trivial factorization with empty boundary:

* for `(x³ y², 4)` with monomial factor `(x³)`, residual factor `(y²)` and residual maximum
  `c = 2 < 4`, the companion is the marked sum `(y², 2) + (x³, 2) = ((y⁴, x⁶), 4)`;
* for `(x³ y², 2)` with the same factors, `c = 2 ≥ 2` and the companion is just `(y², 2)`, with no
  mark `b - c = 0`;
* with no boundary, the monomial factor is the unit ideal and the residual factor is the whole
  ideal; when `c = b` the companion is the marked ideal itself.

## References

* J. Włodarczyk, *Simple Hironaka resolution in characteristic zero*, J. Amer. Math. Soc. 18
  (2005), Definition 3.0.10 and Step 2a, for the definition of the companion.
-/

public section

open MvPolynomial TauCeti TauCeti.MarkedIdeal

namespace TauCeti.Examples.MarkedIdeal.Companion

/-- The coordinate `x` of `ℚ[x, y]`. -/
noncomputable abbrev x : MvPolynomial (Fin 2) ℚ := X 0

/-- The coordinate `y` of `ℚ[x, y]`. -/
noncomputable abbrev y : MvPolynomial (Fin 2) ℚ := X 1

-- With residual maximum `c = 2` below the mark `4`, the companion of `(x³ y², 4)` relative to
-- `M = (x³)` and `N = (y²)` is `((y⁴, x⁶), 4)`.
example :
    (⟨Ideal.span {x ^ 3 * y ^ 2}, 4, by norm_num⟩ : MarkedIdeal (MvPolynomial (Fin 2) ℚ)).companion
      (Ideal.span {x ^ 3}) (Ideal.span {y ^ 2}) 2 =
      ⟨Ideal.span {y ^ 4, x ^ 6}, 4, by norm_num⟩ := by
  rw [companion_of_lt _ _ _ _ (by norm_num)]
  refine (sum_span_singleton _ _ _ _).trans (MarkedIdeal.ext ?_ rfl)
  simp only [← pow_mul]

-- With residual maximum `c = 2` equal to the mark `2`, the companion of `(x³ y², 2)` is `(y², 2)`.
example :
    (⟨Ideal.span {x ^ 3 * y ^ 2}, 2, by norm_num⟩ : MarkedIdeal (MvPolynomial (Fin 2) ℚ)).companion
      (Ideal.span {x ^ 3}) (Ideal.span {y ^ 2}) 2 =
      ⟨Ideal.span {y ^ 2}, 2, by norm_num⟩ :=
  companion_of_le _ _ _ _ le_rfl

-- With empty boundary, `M = 1` and `N = I`; for `c = b` the companion of `(I, b)` is `(I, b)`.
example {R : Type*} [CommRing R] (P : MarkedIdeal R) : P.companion ⊤ P.ideal P.mark = P :=
  companion_of_le _ _ _ _ le_rfl

end TauCeti.Examples.MarkedIdeal.Companion
