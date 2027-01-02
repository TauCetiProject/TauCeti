/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Basic
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization

import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Contraction
import TauCeti.Algebra.AlgebraicGroup.Dynamic.IwahoriFactorization

/-!
# Iwahori factorizations and positive elements for a cocharacter

Let `λ : 𝔾ₘ → G` be a cocharacter of a smooth affine group `G = Spec H` over a commutative ring `R`,
with centralizer `Z(λ)` and opposite unipotent subgroups `U(λ)` and `U(-λ)`. Let `B` be an extension
of an `R`-algebra `A`, for instance the fraction field of a valuation ring, and let `I` be an ideal
in the Jacobson radical of `A`. Consider the images in `G(B)` of the congruence subgroup of level
`I` of `G(A)`, and of the preimage of the parabolic of the reduction modulo `I`.

* They have Iwahori factorizations with respect to `U(λ)`, `Z(λ)` and `U(-λ)`
  (`BialgHom.hasIwahoriFactorization_map_congruenceSubgroup`,
  `BialgHom.hasIwahoriFactorization_map_parabolicCongruenceSubgroup`). The same holds for the image
  of every subgroup of `G(A)` whose elements factor through `U(-λ)`, `Z(λ)` and `U(λ)` within it
  (`TauCeti.Cocharacter.hasIwahoriFactorization_map`).
* Let `t ∈ Bˣ` be the image of an element of `A`. Then `λ(t)` is positive for them
  (`BialgHom.pointsHom_mem_positiveSubmonoid_map_congruenceSubgroup`,
  `BialgHom.pointsHom_mem_positiveSubmonoid_map_parabolicCongruenceSubgroup`). This holds without
  smoothness and for every ideal `I`.

Together with `BialgHom.range_subtype_levi_le_normalizer_unipotent` and
`BialgHom.disjoint_unipotent_range_subtype_levi_sup`, these are the group-theoretic hypotheses of
`Subgroup.HasIwahoriFactorization.heckeRingHom`, which maps the Hecke ring of a monoid of positive
elements of `Z(λ)(B)` to the Hecke ring of a subgroup `K` of `G(B)`. That homomorphism also requires
that the two monoids form Hecke pairs with `K ∩ Z(λ)(B)` and `K`. If `B` is a nonarchimedean local
field, `G` is a smooth affine group over its valuation ring and `λ` is defined over the valuation
ring, then compact open subgroups `K` of `G(B)` with such a factorization are given by
`TauCeti.Cocharacter.exists_isCompact_isOpen_forall_exists_eq_mul_mul`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Subgroup WithConv TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra

variable {R H A B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]

/-- **The Iwahori factorization of the image of a subgroup.** Let every element of a subgroup `K` of
`G(A)` be a product of elements of `K ∩ U(-λ)`, `K ∩ Z(λ)` and `K ∩ U(λ)`. Then the image of `K` in
`G(B)` under a homomorphism `A → B` has an Iwahori factorization. -/
theorem TauCeti.Cocharacter.hasIwahoriFactorization_map {l : H →ₐc[R] LaurentPolynomial R}
    (φ : A →ₐ[R] B) {K : Subgroup (WithConv (H →ₐ[R] A))}
    (hK : ∀ x ∈ K, ∃ v ∈ K ⊓ unipotent A l.oppositeCocharacter, ∃ z ∈ K ⊓ levi A l,
      ∃ u ∈ K ⊓ unipotent A l, v * z * u = x) :
    (K.map (AlgHom.mapValue φ)).HasIwahoriFactorization (unipotent B l)
      (unipotent B l.oppositeCocharacter) (levi B l).subtype :=
  hasIwahoriFactorization_iff.2 fun _ ↦ exists_eq_mul_mul_of_mem_map φ hK

namespace BialgHom

/-- **The Iwahori factorization of the image of a congruence subgroup.** Let `G` be smooth, `I` an
ideal in the Jacobson radical of `A` and `A → B` a homomorphism. The image in `G(B)` of the
congruence subgroup of level `I` has an Iwahori factorization for every cocharacter `λ`. -/
theorem hasIwahoriFactorization_map_congruenceSubgroup [Algebra.Smooth R H]
    (l : H →ₐc[R] LaurentPolynomial R) (φ : A →ₐ[R] B) {I : Ideal A} (hI : I ≤ Ideal.jacobson ⊥) :
    ((congruenceSubgroup R H I).map (AlgHom.mapValue φ)).HasIwahoriFactorization (unipotent B l)
      (unipotent B l.oppositeCocharacter) (levi B l).subtype :=
  hasIwahoriFactorization_map φ fun _ ↦ exists_mul_mul_eq_of_mem_congruenceSubgroup l hI

/-- **The Iwahori factorization of the image of the preimage of a parabolic.** Let `G` be smooth,
`I` an ideal in the Jacobson radical of `A` and `A → B` a homomorphism. The image in `G(B)` of the
subgroup of the points of `G(A)` that reduce into `P(λ)(A ⧸ I)` has an Iwahori factorization. -/
theorem hasIwahoriFactorization_map_parabolicCongruenceSubgroup [Algebra.Smooth R H]
    (l : H →ₐc[R] LaurentPolynomial R) (φ : A →ₐ[R] B) {I : Ideal A} (hI : I ≤ Ideal.jacobson ⊥) :
    ((parabolicCongruenceSubgroup l I).map (AlgHom.mapValue φ)).HasIwahoriFactorization
      (unipotent B l) (unipotent B l.oppositeCocharacter) (levi B l).subtype :=
  hasIwahoriFactorization_map φ fun _ ↦ exists_mul_mul_eq_of_mem_parabolicCongruenceSubgroup hI

section Positive

variable [Algebra A B] [IsScalarTower R A B] {I : Ideal A} {a : A} {t : Bˣ}

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`. Then `λ(t)` is positive for the
image in `G(B)` of the congruence subgroup of level `I`. -/
theorem pointsHom_mem_positiveSubmonoid_map_congruenceSubgroup
    (l : H →ₐc[R] LaurentPolynomial R) (hAB : Function.Injective (algebraMap A B))
    (hat : algebraMap A B a = t) :
    (⟨pointsHom B l t, pointsHom_mem_levi t⟩ : levi B l) ∈
      ((congruenceSubgroup R H I).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom R A B))).positiveSubmonoid (unipotent B l)
          (unipotent B l.oppositeCocharacter) (levi B l).subtype := by
  have hI := congruenceSubgroup_mono R H A (Ideal.mul_le_right (I := Ideal.span {a}) (J := I))
  refine mem_positiveSubmonoid_iff.2 ⟨fun _ hn ↦ ?_, fun _ hn ↦ ?_⟩
  · have h := conj_mem_map_congruenceSubgroup_inf_unipotent hAB hat hn
    exact ⟨map_mono hI h.1, h.2⟩
  · have h := inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter hAB hat hn
    exact ⟨map_mono hI h.1, h.2⟩

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`. Then `λ(t)` is positive for the
image in `G(B)` of the subgroup of the points of `G(A)` that reduce into `P(λ)(A ⧸ I)`. -/
theorem pointsHom_mem_positiveSubmonoid_map_parabolicCongruenceSubgroup
    (l : H →ₐc[R] LaurentPolynomial R) (hAB : Function.Injective (algebraMap A B))
    (hat : algebraMap A B a = t) :
    (⟨pointsHom B l t, pointsHom_mem_levi t⟩ : levi B l) ∈
      ((parabolicCongruenceSubgroup l I).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom R A B))).positiveSubmonoid (unipotent B l)
          (unipotent B l.oppositeCocharacter) (levi B l).subtype := by
  have hI := congruenceSubgroup_mono R H A (Ideal.mul_le_right (I := Ideal.span {a}) (J := I))
  refine mem_positiveSubmonoid_iff.2
    ⟨fun _ hn ↦ conj_mem_map_parabolicCongruenceSubgroup_inf_unipotent hAB hat hn, fun _ hn ↦ ?_⟩
  have h := inv_conj_mem_map_congruenceSubgroup_of_mem_map_parabolicCongruenceSubgroup hAB hat hn
  exact ⟨map_mono (hI.trans congruenceSubgroup_le_parabolicCongruenceSubgroup) h.1, h.2⟩

end Positive

end BialgHom
