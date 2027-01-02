/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Torus.Over
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Torus

/-!
# The Cartan decomposition if the centralizer of the cocharacter is a torus

Let `R` be a henselian discrete valuation ring with finite residue field and fraction field `K`, let
`G` be a smooth affine group over `R` with connected fibres, and let `λ` be a cocharacter of `G`
such that `P(λ)` and `P(-λ)` are parabolic subgroups and the centralizer `Z(λ)` is a torus over `R`.
This happens if `G` is reductive and `P(λ)` is a Borel subgroup over `R`, so that `G` is
quasi-split. The torus need not be split.

Let `Z(λ)⁺` be the submonoid of `Z(λ)(K)` of positive elements for `G(R)`
(`Subgroup.positiveSubmonoid`). This file proves that `G(K) = G(R) T G(R)` for a finitely generated
submonoid `T` of `Z(λ)⁺`. If `R` is the valuation ring of a nonarchimedean local field, then `Z(λ)⁺`
itself is not finitely generated in general, since it contains the group `Z(λ)(R)`.

This follows from the Cartan decomposition `G(K) = G(R) Z(λ)⁺ G(R)` of
`TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic`, because `Z(λ)⁺` is finitely
generated modulo `Z(λ)(K) ∩ G(R)`
(`TauCeti.torusCommHopfAlgPropertyOver.exists_fg_le_positiveSubmonoid_range`).

## Main results

* `TauCeti.Cocharacter.exists_fg_range_mul_map_mul_range_eq_univ`: the Cartan decomposition with a
  finitely generated monoid.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3.
-/

public section

open IsLocalRing TensorProduct WithConv TauCeti.HopfAlgebra
open scoped Pointwise

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K]

namespace Cocharacter

variable {H : Type u} [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R}

/-- The map `G(R) → G(K)`. -/
local notation "ι" =>
  (AlgHom.mapValue (Algebra.ofId R K) : WithConv (H →ₐ[R] R) →* WithConv (H →ₐ[R] K))

variable [HenselianLocalRing R] [Finite (ResidueField R)]
  [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] H))]
  [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]

/-- **Cartan decomposition with a finitely generated monoid.** Let `R` be a henselian discrete
valuation ring with finite residue field and fraction field `K`, and let `G` be a smooth affine
group over `R` with connected fibres. Let `λ` be a cocharacter such that `P(λ)` and `P(-λ)` are
parabolic subgroups of `G` and the centralizer `Z(λ)` is a torus over `R`. Then
`G(K) = G(R) T G(R)` for a finitely generated monoid `T` of positive elements of `Z(λ)(K)`. -/
theorem exists_fg_range_mul_map_mul_range_eq_univ [Algebra.Smooth R H]
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver R (.of R H)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    (hT : torusCommHopfAlgPropertyOver R (.quotient (.of R H) (leviDefiningHopfIdeal l))) :
    ∃ T : Submonoid (levi K l), T.FG ∧
      T ≤ (ι).range.positiveSubmonoid (unipotent K l) (unipotent K l.oppositeCocharacter)
        (levi K l).subtype ∧
      ((ι).range : Set (WithConv (H →ₐ[R] K))) * (T.map (levi K l).subtype : Set _) *
        ((ι).range : Set _) = Set.univ := by
  obtain ⟨T, hT, hTle, h⟩ := hT.exists_fg_le_positiveSubmonoid_range (K := K)
    (quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R K)).ge
    (by simpa using BialgHom.range_subtype_levi_le_normalizer_unipotent (A := K) l)
    (by simpa using
      BialgHom.range_subtype_levi_le_normalizer_unipotent_oppositeCocharacter (A := K) l)
  refine ⟨T, hT, hTle, Set.eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨x, z, hz, y, rfl⟩ := exists_mapValue_ofId_mul_mul_mapValue_ofId_eq hl hl' g
  obtain ⟨t, ht, w, hw⟩ := h z hz
  refine ⟨ι x * t, ⟨ι x, ⟨x, rfl⟩, t, ⟨t, ht, rfl⟩, rfl⟩, ι (w * y), ⟨_, rfl⟩, ?_⟩
  simp only [map_mul, hw]
  simp [mul_assoc]

end Cocharacter

end TauCeti
