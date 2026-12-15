/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum

/-!
# Plethysm with multiples of `p₁`

Checks of the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction` on the symmetric functions
over a pre-λ ring `A`, through the plethysm of `pₙ` with multiples of `p₁`:

* A line element `q` of `A` is a letter: `pₙ[q p₁] = qⁿ pₙ`.
* An integer `c` counts letters: `pₙ[c p₁] = c pₙ`, if `1` is a line element of `A`. So
  `p₂[2 p₁] = 2 p₂` and not `4 p₂`.

## References

* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

namespace TauCeti.Examples

open TauCeti.SymmetricFunction TauCeti.PreLambdaStructure

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- `pₙ[q p₁] = qⁿ pₙ` for a line element `q` and `n ≠ 0`. -/
example {q : A} (hq : Λ.IsLine q) (n : ℕ) [NeZero n] :
    plethysm A (symmetricFunction Λ) (q • DirectSum.of _ 1 (stablePsum A one_ne_zero))
        (DirectSum.of _ n (stablePsum A (NeZero.ne n))) =
      q ^ n • DirectSum.of _ n (stablePsum A (NeZero.ne n)) := by
  have h := symmetricFunction_adams_smul_map (Λ := Λ) n q
    (DirectSum.of _ 1 (stablePsum ℤ one_ne_zero))
  rw [hq.adams_eq_pow (NeZero.ne n), map_of, stableSymmetricMap_stablePsum,
    adams_of_stablePsum_one] at h
  rw [plethysm_of_stablePsum, h]

/-- `pₙ[c p₁] = c pₙ` for an integer `c` and `n ≠ 0`. -/
example (h : Λ.IsLine 1) (c : ℤ) (n : ℕ) [NeZero n] :
    plethysm A (symmetricFunction Λ) (c • DirectSum.of _ 1 (stablePsum A one_ne_zero))
        (DirectSum.of _ n (stablePsum A (NeZero.ne n))) =
      c • DirectSum.of _ n (stablePsum A (NeZero.ne n)) := by
  rw [plethysm_zsmul_of_stablePsum, plethysm_stablePsum_one h, AlgHom.id_apply]

end TauCeti.Examples
