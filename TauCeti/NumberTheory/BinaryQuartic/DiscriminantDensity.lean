/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import TauCeti.NumberTheory.BinaryQuartic.Basic
import TauCeti.NumberTheory.BinaryQuartic.DiscriminantLocus
import TauCeti.NumberTheory.GeometricSieve.SquareDensity

/-!
# Local density of binary quartic forms with discriminant divisible by `p²`

For every prime `p`, the binary quartic forms over `ℤ ⧸ p²` whose discriminant vanishes make up a
proportion `O(p⁻²)` of all forms, uniformly in `p`. This is the case `n = 5` of the local density of
values divisible by `p²` (`TauCeti.GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le`), applied
to the discriminant polynomial `TauCeti.BinaryQuartic.discPoly`, which is coprime over `ℚ` to its
derivative in the last coefficient (`TauCeti.BinaryQuartic.isRelPrime_discPoly_pderiv`).

## Main results

* `TauCeti.BinaryQuartic.exists_sq_mul_ncard_disc_eq_zero_le`: the bound
  `p² · #{f : disc f = 0} ≤ C · p ^ 10` over `ℤ ⧸ p²`, for every prime `p`.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), 191–242, proof of
  Theorem 2.21, display (43).
-/

public section

open MvPolynomial

namespace TauCeti.BinaryQuartic

/-- **Binary quartic forms with discriminant divisible by `p²`.** There is a constant `C` such
that for every prime `p`, the binary quartic forms over `ℤ ⧸ p²` with vanishing discriminant
satisfy `p² · #{f} ≤ C · p ^ 10`: they make up a proportion at most `C / p²` of all forms. -/
theorem exists_sq_mul_ncard_disc_eq_zero_le :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime →
      p ^ 2 * {f : BinaryQuartic (ZMod (p ^ 2)) | disc f = 0}.ncard ≤ C * p ^ 10 := by
  obtain ⟨C, hC⟩ := GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le (discPoly ℤ)
    (Fin.last 4) (by
      rw [map_discPoly]
      exact isRelPrime_discPoly_pderiv (by norm_num) (by norm_num))
  refine ⟨C, fun p hp ↦ ?_⟩
  have h := hC p hp
  simp only [aeval_def, ← eval_map, map_discPoly, eval_discPoly, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact h

end TauCeti.BinaryQuartic
