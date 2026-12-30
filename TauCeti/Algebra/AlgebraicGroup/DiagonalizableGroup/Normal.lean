/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Normal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Connected

/-!
# Normal diagonalizable subgroups are central

A normal diagonalizable closed subgroup of a connected affine group is central. The base is any
commutative ring, and neither group has to be reduced: the conclusion concerns the full scheme
structure of the diagonalizable subgroup, including infinitesimal subgroups.

The normalizer of a normal subgroup is the whole group. By
`BialgHom.centralizerHopfIdeal_le_ker_of_normalizerHopfIdeal_le_ker`, applied to the identity, the
centralizer of the diagonalizable subgroup is then also the whole group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 12.38.
-/

public section

open TauCeti

namespace BialgHom

universe u

variable {R H X : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [ConnectedSpace (PrimeSpectrum H)]

/-- A normal diagonalizable closed subgroup of an affine group with connected coordinate spectrum
over a commutative ring is central as a subgroup scheme. Neither group is assumed to be smooth or
reduced. -/
theorem isCentral_kerOfSurjective_of_isNormal
    (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)
    (hN : (HopfIdeal.kerOfSurjective π hπ).IsNormal) :
    (HopfIdeal.kerOfSurjective π hπ).IsCentral := by
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentral π hπ, eq_bot_iff]
  have h := centralizerHopfIdeal_le_ker_of_normalizerHopfIdeal_le_ker π hπ (.id R H) <| by
    rw [(normalizerHopfIdeal_eq_bot_iff_isNormal π hπ).2 hN, HopfIdeal.bot_toIdeal]
    exact bot_le
  exact fun x hx ↦ HopfIdeal.mem_bot.2 (h (HopfIdeal.mem_toIdeal.2 hx))

end BialgHom
