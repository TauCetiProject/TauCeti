/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Normal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.PointCharacter
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Normal diagonalizable subgroups are central

A normal diagonalizable closed subgroup of a connected affine group is central. The base is any
commutative ring, and neither group has to be reduced: the conclusion concerns the full scheme
structure of the diagonalizable subgroup, including infinitesimal subgroups.

Let `D(X)` be normal in `G = Spec H`. Then every point of `G` normalizes `D(X)`, in particular the
universal point, with values in `H`. Since the spectrum of `H` is connected, this point acts on
`D(X)` through an automorphism of the character group `X`
(`BialgHom.universalNormalizerCharacterHom`). The action is natural in the ring of values. The
counit of `H` sends the universal point to `1`, so the automorphism is trivial. Hence the universal
point centralizes `D(X)`, and so does every point of `G`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 12.38.
-/

public section

open TauCeti WithConv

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
  have : ConnectedSpace (PrimeSpectrum R) :=
    RingHom.connectedSpace_primeSpectrum_of_ker_le_nilradical (algebraMap R H) <| by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (Bialgebra.algebraMap_injective H)]
      exact bot_le
  -- The universal point of `G` is a point of the normalizer.
  let n : π.universalNormalizerPoints (.of R H) := ⟨toConv (AlgHom.id R H), by
    rw [← normalizerHopfIdeal_le_ker_iff π hπ, (normalizerHopfIdeal_eq_bot_iff_isNormal π hπ).2 hN,
      HopfIdeal.bot_toIdeal]
    exact bot_le⟩
  have hn : universalNormalizerCharacterHom hπ (.of R H) n = 1 := by
    have h : π.universalNormalizerPointsMap (B := .of R R) (Bialgebra.counitAlgHom R H) n = 1 := by
      ext x
      rw [coe_universalNormalizerPointsMap]
      simp [n]
    rw [← universalNormalizerCharacterHom_universalNormalizerPointsMap hπ (C := .of R R)
      (Bialgebra.counitAlgHom R H) n, h, map_one]
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentral π hπ, eq_bot_iff]
  rw [universalNormalizerCharacterHom_eq_one_iff,
    ← conjugatesBy_id_iff_mem_centralizerPointsSubgroup,
    conjugatesBy_id_iff_centralizerHopfIdeal_le_ker] at hn
  exact fun x hx ↦ HopfIdeal.mem_bot.2 (hn (HopfIdeal.mem_toIdeal.2 hx))

end BialgHom
