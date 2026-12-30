/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Normal
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.PointCharacter
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Connected subgroups of a diagonalizable subgroup's normalizer

A morphism from a connected affine group into the normalizer of a closed diagonalizable subgroup
`D(X)` factors through its centralizer. The base is any commutative ring, and none of the groups has
to be reduced or of finite type. The conclusion is scheme-theoretic and controls every value
algebra.

Let `G' = Spec K` be connected, and let `G' → G` be a morphism into the normalizer of `D(X)`. The
universal point of `G'`, with values in `K`, acts on `D(X)` through an automorphism of the character
group `X` (`BialgHom.universalNormalizerCharacterHom`), because the spectrum of `K` is connected.
The action is natural in the ring of values. The counit of `K` sends the universal point to `1`, so
the automorphism is trivial, and the universal point centralizes `D(X)`.

This is the connectedness step in comparing normalizer quotients with Weyl groups. For the whole
group, `TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normal` deduces that normal
diagonalizable subgroups are central. The final results, over a field, compare the centralizer with
the identity component of the normalizer and identify the tangent Lie algebras of the normalizer and
the centralizer.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and §21.1.
* T. A. Springer, *Linear Algebraic Groups*, §7.1.
-/

public section

open TauCeti WithConv

namespace BialgHom

universe u

section CommRing

variable {R H X : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- A morphism from an affine group with connected coordinate spectrum to the normalizer of a closed
diagonalizable subgroup factors through the scheme-theoretic centralizer. -/
theorem centralizerHopfIdeal_le_ker_of_normalizerHopfIdeal_le_ker {K : Type u} [CommRing K]
    [Bialgebra R K] [ConnectedSpace (PrimeSpectrum K)] (φ : H →ₐc[R] K)
    (hφ : (normalizerHopfIdeal π hπ).toIdeal ≤ RingHom.ker (φ : H →+* K)) :
    (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (φ : H →+* K) := by
  have : ConnectedSpace (PrimeSpectrum R) :=
    (algebraMap R K).connectedSpace_primeSpectrum_of_injective (Bialgebra.algebraMap_injective K)
  -- The universal point of the connected group, as a point of the normalizer.
  let n : π.universalNormalizerPoints (.of R K) :=
    ⟨toConv φ.toAlgHom, (normalizerHopfIdeal_le_ker_iff π hπ (.of R K) _).1 hφ⟩
  have h : π.universalNormalizerPointsMap (B := .of R R) (Bialgebra.counitAlgHom R K) n = 1 := by
    ext x
    rw [coe_universalNormalizerPointsMap]
    simp [n]
  have hn : universalNormalizerCharacterHom hπ (.of R K) n = 1 := by
    rw [← universalNormalizerCharacterHom_universalNormalizerPointsMap hπ (C := .of R R)
      (Bialgebra.counitAlgHom R K) n, h, map_one]
  rwa [universalNormalizerCharacterHom_eq_one_iff,
    ← conjugatesBy_id_iff_mem_centralizerPointsSubgroup,
    conjugatesBy_id_iff_centralizerHopfIdeal_le_ker] at hn

/-- A connected closed subgroup of the scheme-theoretic normalizer of a closed diagonalizable
subgroup lies in its scheme-theoretic centralizer. Ideal inclusions reverse the inclusions of
subgroup schemes. -/
theorem centralizerHopfIdeal_le_of_le_normalizerHopfIdeal (I : HopfIdeal R H)
    [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))] (hI : normalizerHopfIdeal π hπ ≤ I) :
    centralizerHopfIdeal π ≤ I := by
  let q : H →ₐc[R] H ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom I.toIdeal
  have hq : RingHom.ker (q : H →+* H ⧸ I.toIdeal) = I.toIdeal := Ideal.mk_ker
  have h := centralizerHopfIdeal_le_ker_of_normalizerHopfIdeal_le_ker π hπ q
  rw [hq] at h
  exact fun x hx ↦ HopfIdeal.mem_toIdeal.1 <|
    h (fun y hy ↦ HopfIdeal.mem_toIdeal.2 (hI (HopfIdeal.mem_toIdeal.1 hy)))
      (HopfIdeal.mem_toIdeal.2 hx)

end CommRing

section Field

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {X : Type u} [CommGroup X]
  (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

/-- The identity component of the scheme normalizer centralizes the entire diagonalizable subgroup,
including any infinitesimal structure in that subgroup. -/
theorem centralizerHopfIdeal_le_identityComponent_normalizerHopfIdeal :
    centralizerHopfIdeal π ≤ (normalizerHopfIdeal π hπ).identityComponent := by
  let N := normalizerHopfIdeal π hπ
  have : ConnectedSpace (PrimeSpectrum (H ⧸ N.identityComponent.toIdeal)) :=
    N.geometricallyConnected_identityComponent.connectedSpace
  exact centralizerHopfIdeal_le_of_le_normalizerHopfIdeal π hπ _ N.le_identityComponent

/-- The scheme normalizer and the scheme centralizer of a closed diagonalizable subgroup have the
same tangent Lie algebra, in every characteristic. -/
@[simp]
theorem lieSubalgebra_normalizerHopfIdeal_eq_centralizerHopfIdeal :
    (normalizerHopfIdeal π hπ).lieSubalgebra (B := k) =
      (centralizerHopfIdeal π).lieSubalgebra (B := k) := by
  have hC := centralizerHopfIdeal_le_identityComponent_normalizerHopfIdeal π hπ
  have hN := normalizerHopfIdeal_le_centralizerHopfIdeal π hπ
  apply le_antisymm
  · rw [← HopfIdeal.lieSubalgebra_identityComponent (normalizerHopfIdeal π hπ)]
    exact HopfIdeal.lieSubalgebra_antitone hC
  · exact HopfIdeal.lieSubalgebra_antitone hN

end Field

end BialgHom
