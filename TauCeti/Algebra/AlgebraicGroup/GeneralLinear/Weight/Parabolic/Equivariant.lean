/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Normalizer
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Equivariant morphisms between partial flag varieties of `GLₙ₊₁`

For a subset `J` of the adjacent coordinate pairs `Fin n`, let `P_J` be the standard block
parabolic of `GLₙ₊₁` over an algebraically closed field `k`, cut out by
`weightParabolicDefiningHopfIdeal k (standardWeight J)`, and let `X_J` be a scheme representing
the homogeneous quotient `GLₙ₊₁/P_J`, with an action of `GLₙ₊₁` making the projection from
`GLₙ₊₁` equivariant. Classically `X_J` is the variety of partial flags in `kⁿ⁺¹` whose dimensions
are the `j + 1` with `j ∉ J`. This file classifies the `GLₙ₊₁`-equivariant morphisms between
these schemes:

* a `GLₙ₊₁`-equivariant morphism `X_J ⟶ X_K` exists exactly when `J ⊆ K`, and it is then the
  projection `fppfHomogeneousQuotientSchemeMap` induced by the inclusion `P_J ⊆ P_K`;
* the only `GLₙ₊₁`-equivariant endomorphism of `X_J` is the identity;
* `X_J` and `X_K` are `GLₙ₊₁`-equivariantly isomorphic exactly when `J = K`.

For instance, for `n = 2` the labels `J = {1}` and `J = {0}` give the projective plane of lines
and the projective plane of planes in `k³`. These are isomorphic varieties by duality, but
neither label contains the other, so no `GL₃`-equivariant morphism relates them.

These are the general statements for overgroups of a self-normalizing Borel subgroup
(`HopfIdeal.IsBorelOverAlgClosed.isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap` and
its corollaries),
applied to the upper-triangular Borel subgroup, which is its own normalizer on rational points
(`GeneralLinear.UpperTriangular.conjugate_eq_self_iff`), together with the order embedding
`J ↦ P_J` (`GeneralLinear.weightParabolicDefiningHopfIdeal_standardWeight_le_iff`).

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `isModHom_iff_exists_subset_eq_fppfHomogeneousQuotientSchemeMap_standardWeight`: the
  equivariant morphisms `X_J ⟶ X_K` are the projections for `J ⊆ K`.
* `exists_isModHom_iff_subset_standardWeight`: an equivariant morphism `X_J ⟶ X_K` exists
  exactly when `J ⊆ K`.
* `isModHom_iff_eq_id_standardWeight`: the identity is the only equivariant endomorphism of
  `X_J`.
* `exists_iso_isModHom_iff_eq_standardWeight`: `X_J` and `X_K` are equivariantly isomorphic
  exactly when `J = K`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §30.1.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 5.22.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} {J K : Finset (Fin n)}
  {X Y : Over (Spec (CommRingCat.of k))}
  (eJ : fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 1))
    (weightParabolicDefiningHopfIdeal k (standardWeight J)) ≅ CommAlgCat.pointsSheaf X)
  (eK : fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 1))
    (weightParabolicDefiningHopfIdeal k (standardWeight K)) ≅ CommAlgCat.pointsSheaf Y)
  [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
    (Spec (CommRingCat.of k))) X]
  [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
    (Spec (CommRingCat.of k))) Y]
  [IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
    (Spec (CommRingCat.of k))) (representedQuotientProjection _ _ eJ)]
  [IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
    (Spec (CommRingCat.of k))) (representedQuotientProjection _ _ eK)]

/-- The upper-triangular Borel subgroup of `GLₙ₊₁` is its own normalizer on rational points. -/
private theorem mem_upperTriangular_of_conjugate_eq
    (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k))
    (hg : (UpperTriangular.definingHopfIdeal k (n + 1)).conjugate g =
      UpperTriangular.definingHopfIdeal k (n + 1)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k (n + 1))
      (UpperTriangular.definingHopfIdeal k (n + 1)) (CommAlgCat.of k k) :=
  (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp hg

/-- **Equivariant morphisms between partial flag varieties are projections.** A morphism
`f : GLₙ₊₁/P_J ⟶ GLₙ₊₁/P_K` of representing schemes is `GLₙ₊₁`-equivariant exactly when
`J ⊆ K` and `f` is the projection induced by the inclusion `P_J ⊆ P_K`. -/
theorem isModHom_iff_exists_subset_eq_fppfHomogeneousQuotientSchemeMap_standardWeight
    {f : X ⟶ Y} :
    IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
        (Spec (CommRingCat.of k))) f ↔
      ∃ h : J ⊆ K, f = fppfHomogeneousQuotientSchemeMap _
        (weightParabolicDefiningHopfIdeal_standardWeight_antitone k h) eJ eK := by
  rw [(UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1)
    ).isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap mem_upperTriangular_of_conjugate_eq
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k J)
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k K) eJ eK]
  exact ⟨fun ⟨h, hf⟩ ↦ ⟨(weightParabolicDefiningHopfIdeal_standardWeight_le_iff k J K).mp h, hf⟩,
    fun ⟨h, hf⟩ ↦ ⟨_, hf⟩⟩

include eJ eK in
/-- **Existence of equivariant morphisms between partial flag varieties.** There is a
`GLₙ₊₁`-equivariant morphism `GLₙ₊₁/P_J ⟶ GLₙ₊₁/P_K` of representing schemes exactly when
`J ⊆ K`. -/
theorem exists_isModHom_iff_subset_standardWeight :
    (∃ f : X ⟶ Y, IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
        (Spec (CommRingCat.of k))) f) ↔ J ⊆ K := by
  rw [← weightParabolicDefiningHopfIdeal_standardWeight_le_iff k J K]
  exact (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1)).exists_isModHom_iff_le
    mem_upperTriangular_of_conjugate_eq
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k J)
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k K) eJ eK

include eJ in
/-- **Equivariant endomorphisms of a partial flag variety are trivial.** The identity is the only
`GLₙ₊₁`-equivariant endomorphism of a scheme representing `GLₙ₊₁/P_J`. -/
theorem isModHom_iff_eq_id_standardWeight {f : X ⟶ X} :
    IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
      (Spec (CommRingCat.of k))) f ↔ f = 𝟙 X :=
  (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1)).isModHom_iff_eq_id
    mem_upperTriangular_of_conjugate_eq
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k J) eJ

include eJ eK in
/-- **Equivariant isomorphisms between partial flag varieties.** Schemes representing
`GLₙ₊₁/P_J` and `GLₙ₊₁/P_K` are `GLₙ₊₁`-equivariantly isomorphic exactly when `J = K`. -/
theorem exists_iso_isModHom_iff_eq_standardWeight :
    (∃ e : X ≅ Y, IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
        (Spec (CommRingCat.of k))) e.hom) ↔ J = K := by
  rw [(UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1)).exists_iso_isModHom_iff_eq
    mem_upperTriangular_of_conjugate_eq
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k J)
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k K) eJ eK]
  rw [le_antisymm_iff, weightParabolicDefiningHopfIdeal_standardWeight_le_iff,
    weightParabolicDefiningHopfIdeal_standardWeight_le_iff, Finset.Subset.antisymm_iff, and_comm]

end TauCeti.GeneralLinear
