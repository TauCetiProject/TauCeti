/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Functor
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Filtration
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Unipotent

/-!
# Tannakian reconstruction of the dynamic parabolic, Levi and unipotent subgroups

A cocharacter `l` of an affine group `G = Spec H` over `R` filters and grades every finite
representation `M` of `G`. This makes the fibre functor `M ↦ A ⊗[R] M` a filtered functor, for every
commutative `R`-algebra `A`. Its tensor automorphisms contain the subgroups that preserve the
filtration (`BialgHom.filteredTensorAut`), preserve the grading (`BialgHom.gradedTensorAut`), or act
as the identity on the consecutive quotients (`BialgHom.trivialOnGradedTensorAut`). This file
compares them with the dynamic subgroups `P(l)`, `Z(l)` and `U(l)`.

* Suppose that `H` is flat over `R` and that each of its elements lies in a finite subcomodule. Then
  a point of `G` acts by an automorphism in one of the three subgroups exactly when it lies in
  `P(l)`, `Z(l)` or `U(l)` respectively. The supposition holds if `H` is projective over a
  commutative semiring `R`, and if `H` is flat over a noetherian commutative ring `R`.
* If `H` is flat over a noetherian commutative ring `R`, every tensor automorphism comes from a
  unique point. Hence the three subgroups are isomorphic to `P(l)(A)`, `Z(l)(A)` and `U(l)(A)`. If
  `H` is commutative, the isomorphisms are natural in `A`. All this applies when `R` is a field.

The isomorphisms for a fixed `A` are special cases of `TauCeti.Tannaka.subgroupEquivOfComapEq`, and
the natural ones of `TauCeti.Tannaka.subgroupFunctorIsoTensorAutSubgroupFunctor`. All six are
reducible, so the lemmas about `TauCeti.Tannaka.subgroupEquivOfComapEq` apply to the isomorphisms
for a fixed `A`.

## Main results

* `BialgHom.comap_fgPointTensorIsoHom_filteredTensorAut`,
  `BialgHom.comap_fgPointTensorIsoHom_gradedTensorAut` and
  `BialgHom.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut`: the points acting by automorphisms
  in each subgroup, for `H` projective. The versions with the suffix `_of_flat` are for `H` flat
  over a noetherian ring. Those with the suffix `_of_exists_mem` are for `H` flat with each of its
  elements in a finite subcomodule.
* `BialgHom.parabolicEquivFilteredTensorAut`, `BialgHom.leviEquivGradedTensorAut` and
  `BialgHom.unipotentEquivTrivialOnGradedTensorAut`: the isomorphisms for a fixed value algebra.
* `BialgHom.parabolicFunctorIsoFilteredTensorAutFunctor`,
  `BialgHom.leviFunctorIsoGradedTensorAutFunctor` and
  `BialgHom.unipotentFunctorIsoTrivialOnGradedTensorAutFunctor`: the isomorphisms of group functors.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, Definitions 4.7 and 4.8 for the groups of tensor automorphisms.
* C. Cornut, *Filtrations and Buildings*, arXiv:1411.5567v4, for the comparison when `G` is
  reductive over an arbitrary base.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Tannaka

namespace BialgHom

universe u v

section Points

variable {R H : Type u} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

section ExistsMem

variable [Module.Flat R H]
  (hH : ∀ h : H, ∃ N : Subcomodule R H H, Module.Finite R N.toSubmodule ∧ h ∈ N) (A : Type u)

include hH

/-- Suppose that `H` is flat over `R` and that each of its elements lies in a finite subcomodule.
Then a point of `Spec H` acts by a filtered tensor automorphism exactly when it lies in the dynamic
parabolic. -/
theorem comap_fgPointTensorIsoHom_filteredTensorAut_of_exists_mem [CommSemiring A] [Algebra R A] :
    (l.filteredTensorAut A).comap (fgPointTensorIsoHom R H A) = parabolic A l := by
  ext g
  simp only [Subgroup.mem_comap, mem_filteredTensorAut, ← map_inv,
    scalarExtensionComponent_fgPointTensorIsoHom, forall_and,
    ← l.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_exists_mem hH,
    inv_mem_iff, and_self]

/-- Suppose that `H` is flat over `R` and that each of its elements lies in a finite subcomodule.
Then a point of `Spec H` acts by a graded tensor automorphism exactly when it lies in the dynamic
Levi. -/
theorem comap_fgPointTensorIsoHom_gradedTensorAut_of_exists_mem [CommSemiring A] [Algebra R A] :
    (l.gradedTensorAut A).comap (fgPointTensorIsoHom R H A) = levi A l := by
  ext g
  simp only [Subgroup.mem_comap, mem_gradedTensorAut, ← map_inv,
    scalarExtensionComponent_fgPointTensorIsoHom, forall_and,
    ← l.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_of_exists_mem hH,
    inv_mem_iff, and_self]

/-- Suppose that `H` is flat over `R` and that each of its elements lies in a finite subcomodule.
Then a point of `Spec H` acts by a tensor automorphism that is the identity on the graded pieces
exactly when it lies in the dynamic unipotent subgroup. -/
theorem comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_exists_mem
    [CommRing A] [Algebra R A] :
    (l.trivialOnGradedTensorAut A).comap (fgPointTensorIsoHom R H A) = unipotent A l := by
  ext g
  simp only [Subgroup.mem_comap, mem_trivialOnGradedTensorAut, ← map_inv,
    scalarExtensionComponent_fgPointTensorIsoHom, forall_and,
    ← l.mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_of_exists_mem hH,
    inv_mem_iff, and_self]

end ExistsMem

variable (A : Type u)

/-- **The dynamic parabolic stabilizes the filtered fibre functor.** If `H` is projective over `R`,
a point of `Spec H` acts by a filtered tensor automorphism exactly when it lies in the dynamic
parabolic. -/
@[simp]
theorem comap_fgPointTensorIsoHom_filteredTensorAut
    [Module.Projective R H] [CommSemiring A] [Algebra R A] :
    (l.filteredTensorAut A).comap (fgPointTensorIsoHom R H A) = parabolic A l :=
  l.comap_fgPointTensorIsoHom_filteredTensorAut_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem A

/-- **The dynamic Levi stabilizes the graded fibre functor.** If `H` is projective over `R`, a point
of `Spec H` acts by a graded tensor automorphism exactly when it lies in the dynamic Levi. -/
@[simp]
theorem comap_fgPointTensorIsoHom_gradedTensorAut
    [Module.Projective R H] [CommSemiring A] [Algebra R A] :
    (l.gradedTensorAut A).comap (fgPointTensorIsoHom R H A) = levi A l :=
  l.comap_fgPointTensorIsoHom_gradedTensorAut_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem A

/-- **The dynamic unipotent subgroup is trivial on graded pieces.** If `H` is projective over `R`, a
point of `Spec H` acts by a tensor automorphism that is the identity on the graded pieces exactly
when it lies in the dynamic unipotent subgroup. -/
@[simp]
theorem comap_fgPointTensorIsoHom_trivialOnGradedTensorAut
    [Module.Projective R H] [CommRing A] [Algebra R A] :
    (l.trivialOnGradedTensorAut A).comap (fgPointTensorIsoHom R H A) = unipotent A l :=
  l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem A

end Points

section Reconstruction

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H]
  [Module.Flat k H] (l : H →ₐc[k] LaurentPolynomial k)

/-- If `H` is flat over a noetherian ring, a point of `Spec H` acts by a filtered tensor
automorphism exactly when it lies in the dynamic parabolic. -/
@[simp]
theorem comap_fgPointTensorIsoHom_filteredTensorAut_of_flat
    (A : Type u) [CommSemiring A] [Algebra k A] :
    (l.filteredTensorAut A).comap (fgPointTensorIsoHom k H A) = parabolic A l :=
  l.comap_fgPointTensorIsoHom_filteredTensorAut_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem_of_flat A

/-- If `H` is flat over a noetherian ring, a point of `Spec H` acts by a graded tensor automorphism
exactly when it lies in the dynamic Levi. -/
@[simp]
theorem comap_fgPointTensorIsoHom_gradedTensorAut_of_flat
    (A : Type u) [CommSemiring A] [Algebra k A] :
    (l.gradedTensorAut A).comap (fgPointTensorIsoHom k H A) = levi A l :=
  l.comap_fgPointTensorIsoHom_gradedTensorAut_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem_of_flat A

/-- If `H` is flat over a noetherian ring, a point of `Spec H` acts by a tensor automorphism that is
the identity on the graded pieces exactly when it lies in the dynamic unipotent subgroup. -/
@[simp]
theorem comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_flat
    (A : Type u) [CommRing A] [Algebra k A] :
    (l.trivialOnGradedTensorAut A).comap (fgPointTensorIsoHom k H A) = unipotent A l :=
  l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem_of_flat A

/-- **Tannakian reconstruction of the parabolic.** The dynamic parabolic is the group of filtered
tensor automorphisms of the fibre functor. -/
noncomputable abbrev parabolicEquivFilteredTensorAut (A : Type u) [CommSemiring A] [Algebra k A] :
    parabolic A l ≃* l.filteredTensorAut A :=
  subgroupEquivOfComapEq (l.comap_fgPointTensorIsoHom_filteredTensorAut_of_flat A)

/-- **Tannakian reconstruction of the Levi.** The dynamic Levi is the group of graded tensor
automorphisms of the fibre functor. -/
noncomputable abbrev leviEquivGradedTensorAut (A : Type u) [CommSemiring A] [Algebra k A] :
    levi A l ≃* l.gradedTensorAut A :=
  subgroupEquivOfComapEq (l.comap_fgPointTensorIsoHom_gradedTensorAut_of_flat A)

/-- **Tannakian reconstruction of the unipotent subgroup.** The dynamic unipotent subgroup is the
group of tensor automorphisms of the fibre functor that are trivial on graded pieces. -/
noncomputable abbrev unipotentEquivTrivialOnGradedTensorAut (A : Type u) [CommRing A]
    [Algebra k A] : unipotent A l ≃* l.trivialOnGradedTensorAut A :=
  subgroupEquivOfComapEq (l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_flat A)

end Reconstruction

section Functor

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [HopfAlgebra k H]
  [Module.Flat k H] (l : H →ₐc[k] LaurentPolynomial k)

/-- The reconstruction of the dynamic parabolic is natural in the value algebra. -/
noncomputable abbrev parabolicFunctorIsoFilteredTensorAutFunctor :
    parabolicFunctor l ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅ l.filteredTensorAutFunctor :=
  subgroupFunctorIsoTensorAutSubgroupFunctor (fun φ ↦ parabolic_le_comap φ.hom)
    (fun φ ↦ l.filteredTensorAut_le_comap φ.hom)
    fun A ↦ l.comap_fgPointTensorIsoHom_filteredTensorAut_of_flat A

/-- The components of the natural isomorphism for the parabolic. -/
@[simp]
theorem parabolicFunctorIsoFilteredTensorAutFunctor_hom_app (A : CommAlgCat.{u} k) :
    l.parabolicFunctorIsoFilteredTensorAutFunctor.hom.app A =
      GrpCat.ofHom (MulEquiv.ulift.trans (l.parabolicEquivFilteredTensorAut A)).toMonoidHom :=
  subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app
    (fun φ ↦ parabolic_le_comap φ.hom) (fun φ ↦ l.filteredTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_filteredTensorAut_of_flat A) A

/-- The components of the inverse natural isomorphism for the parabolic. -/
@[simp]
theorem parabolicFunctorIsoFilteredTensorAutFunctor_inv_app (A : CommAlgCat.{u} k) :
    l.parabolicFunctorIsoFilteredTensorAutFunctor.inv.app A =
      GrpCat.ofHom (MulEquiv.ulift.trans (l.parabolicEquivFilteredTensorAut A)).symm.toMonoidHom :=
  subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app
    (fun φ ↦ parabolic_le_comap φ.hom) (fun φ ↦ l.filteredTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_filteredTensorAut_of_flat A) A

/-- The reconstruction of the dynamic Levi is natural in the value algebra. -/
noncomputable abbrev leviFunctorIsoGradedTensorAutFunctor :
    leviFunctor l ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅ l.gradedTensorAutFunctor :=
  subgroupFunctorIsoTensorAutSubgroupFunctor (fun φ ↦ levi_le_comap φ.hom)
    (fun φ ↦ l.gradedTensorAut_le_comap φ.hom)
    fun A ↦ l.comap_fgPointTensorIsoHom_gradedTensorAut_of_flat A

/-- The components of the natural isomorphism for the Levi. -/
@[simp]
theorem leviFunctorIsoGradedTensorAutFunctor_hom_app (A : CommAlgCat.{u} k) :
    l.leviFunctorIsoGradedTensorAutFunctor.hom.app A =
      GrpCat.ofHom (MulEquiv.ulift.trans (l.leviEquivGradedTensorAut A)).toMonoidHom :=
  subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app
    (fun φ ↦ levi_le_comap φ.hom) (fun φ ↦ l.gradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_gradedTensorAut_of_flat A) A

/-- The components of the inverse natural isomorphism for the Levi. -/
@[simp]
theorem leviFunctorIsoGradedTensorAutFunctor_inv_app (A : CommAlgCat.{u} k) :
    l.leviFunctorIsoGradedTensorAutFunctor.inv.app A =
      GrpCat.ofHom (MulEquiv.ulift.trans (l.leviEquivGradedTensorAut A)).symm.toMonoidHom :=
  subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app
    (fun φ ↦ levi_le_comap φ.hom) (fun φ ↦ l.gradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_gradedTensorAut_of_flat A) A

/-- The reconstruction of the dynamic unipotent subgroup is natural in the value algebra. -/
noncomputable abbrev unipotentFunctorIsoTrivialOnGradedTensorAutFunctor :
    unipotentFunctor l ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅ l.trivialOnGradedTensorAutFunctor :=
  subgroupFunctorIsoTensorAutSubgroupFunctor (fun φ ↦ unipotent_le_comap φ.hom)
    (fun φ ↦ l.trivialOnGradedTensorAut_le_comap φ.hom)
    fun A ↦ l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_flat A

/-- The components of the natural isomorphism for the unipotent subgroup. -/
@[simp]
theorem unipotentFunctorIsoTrivialOnGradedTensorAutFunctor_hom_app (A : CommAlgCat.{u} k) :
    l.unipotentFunctorIsoTrivialOnGradedTensorAutFunctor.hom.app A =
      GrpCat.ofHom
        (MulEquiv.ulift.trans (l.unipotentEquivTrivialOnGradedTensorAut A)).toMonoidHom :=
  subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app
    (fun φ ↦ unipotent_le_comap φ.hom) (fun φ ↦ l.trivialOnGradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_flat A) A

/-- The components of the inverse natural isomorphism for the unipotent subgroup. -/
@[simp]
theorem unipotentFunctorIsoTrivialOnGradedTensorAutFunctor_inv_app (A : CommAlgCat.{u} k) :
    l.unipotentFunctorIsoTrivialOnGradedTensorAutFunctor.inv.app A =
      GrpCat.ofHom
        (MulEquiv.ulift.trans (l.unipotentEquivTrivialOnGradedTensorAut A)).symm.toMonoidHom :=
  subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app
    (fun φ ↦ unipotent_le_comap φ.hom) (fun φ ↦ l.trivialOnGradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_flat A) A

end Functor

end BialgHom
