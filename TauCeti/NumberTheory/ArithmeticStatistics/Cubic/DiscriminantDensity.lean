/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
import TauCeti.Algebra.Polynomial.Cubic.DiscriminantLocus
import TauCeti.NumberTheory.GeometricSieve.SquareDensity

/-!
# Local density of binary cubic forms with discriminant divisible by `p²`

For every prime `p`, the binary cubic forms over `ℤ ⧸ p²` whose discriminant vanishes make up a
proportion `O(p⁻²)` of all forms, uniformly in `p`. This is the case `n = 4` of the local density of
values divisible by `p²` (`TauCeti.GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le`), applied
to the discriminant polynomial `TauCeti.Cubic.discrPoly`, which is coprime over `ℚ` to its
derivative in the last coefficient (`TauCeti.Cubic.isRelPrime_discrPoly_pderiv`).

## Main results

* `TauCeti.Cubic.exists_sq_mul_ncard_discr_eq_zero_le`: the bound
  `p² · #{(a, b, c, d) : discr = 0} ≤ C · p ^ 8` over `ℤ ⧸ p²`, for every prime `p`.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, Lemma 3.6.
-/

public section

open MvPolynomial

namespace TauCeti.Cubic

/-- **Binary cubic forms with discriminant divisible by `p²`.** There is a constant `C` such
that for every prime `p`, the binary cubic forms `a x³ + b x² y + c x y² + d y³` over `ℤ ⧸ p²`
with vanishing discriminant satisfy `p² · #{(a, b, c, d)} ≤ C · p ^ 8`: they make up a proportion
at most `C / p²` of all forms. -/
theorem exists_sq_mul_ncard_discr_eq_zero_le :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime →
      p ^ 2 * {v : Fin 4 → ZMod (p ^ 2) | Cubic.discr ⟨v 0, v 1, v 2, v 3⟩ = 0}.ncard ≤
        C * p ^ 8 := by
  obtain ⟨C, hC⟩ := GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le (discrPoly ℤ)
    (Fin.last 3) (by
      rw [map_discrPoly]
      exact isRelPrime_discrPoly_pderiv (by norm_num) (by norm_num))
  refine ⟨C, fun p hp ↦ ?_⟩
  have h := hC p hp
  simp only [aeval_def, ← eval_map, map_discrPoly, eval_discrPoly, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact h

end TauCeti.Cubic
