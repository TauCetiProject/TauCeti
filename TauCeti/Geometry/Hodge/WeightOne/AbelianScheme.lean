/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeightOne.Uniformization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice

/-!
# The Hodge structures of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ` of relative dimension `g`, uniformised by
`ℂᵍ → A(ℂ)` with kernel the period lattice `Λ`
(`TauCeti.AlgebraicGeometry.AbelianScheme.periodLattice`). Multiplication by `i` on `ℂᵍ` gives

* the homological Hodge structure on `Λ`, of weight `-1` and types `(-1, 0)`, `(0, -1)`;
* the cohomological Hodge structure on `Hom(Λ, ℤ)`, its dual, of weight one and types
  `(1, 0)`, `(0, 1)`.

Both have Hodge numbers `(g, g)`, and both are functorial for homomorphisms of abelian schemes, the
first covariantly and the second contravariantly; a homomorphism is determined by the morphism of
homological Hodge structures it induces, and by the morphism of cohomological ones.

The period lattice is the kernel of a chosen uniformisation, but the Hodge structures do not depend
on the choice: for every uniformisation `e` of `A` by a finite-dimensional space, the comparison
morphisms with the Hodge structures of `e` are isomorphisms, natural in `A`.

The Hodge structures are taken in any model `ιℂ : Λ → Λℂ` of the complexification of `Λ`. The
identification of `Λ` with the first homology group of `A(ℂ)`, and of `Hom(Λ, ℤ)` with the first
cohomology group, is `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyEquivPeriodLattice` and
`TauCeti.AlgebraicGeometry.AbelianScheme.firstCohomologyEquivDual`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.homologicalHodgeStructure`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.cohomologicalHodgeStructure`: the Hodge structures on
  `Λ` and on `Hom(Λ, ℤ)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.homologicalHodgeMap`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.cohomologicalHodgeMap`: the morphisms of Hodge
  structures induced by a homomorphism.
* `TauCeti.AlgebraicGeometry.AbelianScheme.homologicalHodgeComparison`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.cohomologicalHodgeComparison`: the comparisons with the
  Hodge structures of any uniformisation, with their inverses.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.hodgeNumber_homologicalHodgeStructure`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.hodgeNumber_cohomologicalHodgeStructure`: the Hodge
  numbers.
* `TauCeti.AlgebraicGeometry.AbelianScheme.homologicalHodgeMap_injective`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.cohomologicalHodgeMap_injective`: faithfulness.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §1.1, for complex tori and their lattices.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B C : AbelianScheme (Spec (.of ℂ))}
  {Λℂ Λℂ' Λℂ'' : Type*} [AddCommGroup Λℂ] [Module ℂ Λℂ] [AddCommGroup Λℂ'] [Module ℂ Λℂ']
  [AddCommGroup Λℂ''] [Module ℂ Λℂ''] {ιℂ : A.periodLattice →ₗ[ℤ] Λℂ}
  {ιℂ' : B.periodLattice →ₗ[ℤ] Λℂ'} {ιℂ'' : C.periodLattice →ₗ[ℤ] Λℂ''}

section Structure

variable (A) (hℂ : IsBaseChange ℂ ιℂ)

/-- **The homological Hodge structure of a complex abelian scheme**: the Hodge structure of weight
`-1` and types `(-1, 0)`, `(0, -1)` on the period lattice. -/
noncomputable def homologicalHodgeStructure : Hodge.HodgeStructure hℂ (-1) :=
  A.isUniformization_uniformization.homologicalHodgeStructure hℂ

/-- The homological Hodge structure of an abelian scheme is that of its uniformisation. -/
theorem homologicalHodgeStructure_def :
    A.homologicalHodgeStructure hℂ =
      A.isUniformization_uniformization.homologicalHodgeStructure hℂ :=
  (rfl)

/-- The homological Hodge structure of an abelian scheme is that of the complex torus `ℂᵍ / Λ`. -/
theorem homologicalHodgeStructure_eq_homological :
    A.homologicalHodgeStructure hℂ = AlmostComplexStructure.RiemannForm.homological
      (ComplexTorus.almostComplexStructure A.periodLattice) hℂ := by
  rw [homologicalHodgeStructure_def, IsUniformization.homologicalHodgeStructure_def,
    IsUniformization.almostComplexStructure_def]

/-- **The cohomological Hodge structure of a complex abelian scheme**: the Hodge structure of
weight one and types `(1, 0)`, `(0, 1)` on the dual of the period lattice. -/
noncomputable def cohomologicalHodgeStructure :
    Hodge.HodgeStructure (Hodge.isBaseChange_dualLatticeMap hℂ) 1 :=
  A.isUniformization_uniformization.cohomologicalHodgeStructure hℂ

/-- The cohomological Hodge structure of an abelian scheme is that of its uniformisation. -/
theorem cohomologicalHodgeStructure_def :
    A.cohomologicalHodgeStructure hℂ =
      A.isUniformization_uniformization.cohomologicalHodgeStructure hℂ :=
  (rfl)

/-- The cohomological Hodge structure of an abelian scheme is that of the complex torus
`ℂᵍ / Λ`. -/
theorem cohomologicalHodgeStructure_eq_cohomological :
    A.cohomologicalHodgeStructure hℂ = AlmostComplexStructure.RiemannForm.cohomological
      (ComplexTorus.almostComplexStructure A.periodLattice) hℂ := by
  rw [cohomologicalHodgeStructure_def, IsUniformization.cohomologicalHodgeStructure_def,
    IsUniformization.almostComplexStructure_def]

/-- The cohomological Hodge structure is the dual of the homological one. -/
theorem cohomologicalHodgeStructure_eq_dual :
    A.cohomologicalHodgeStructure hℂ = (A.homologicalHodgeStructure hℂ).dual := by
  rw [cohomologicalHodgeStructure_def, homologicalHodgeStructure_def,
    IsUniformization.cohomologicalHodgeStructure_def,
    IsUniformization.homologicalHodgeStructure_def,
    AlmostComplexStructure.RiemannForm.cohomological_def]

/-- **The Hodge numbers of the period lattice are `(g, g)`**: `h^{-1,0}` and `h^{0,-1}` are the
relative dimension of `A`, and all other Hodge numbers vanish. -/
@[simp]
theorem hodgeNumber_homologicalHodgeStructure (p : ℤ) :
    (A.homologicalHodgeStructure hℂ).hodgeNumber p =
      if p = -1 ∨ p = 0 then A.relativeDimension (IsLocalRing.closedPoint ℂ) else 0 := by
  rw [homologicalHodgeStructure_def, IsUniformization.hodgeNumber_homologicalHodgeStructure,
    Module.finrank_fin_fun]

/-- **The Hodge numbers of the dual of the period lattice are `(g, g)`**: `h^{1,0}` and `h^{0,1}`
are the relative dimension of `A`, and all other Hodge numbers vanish. -/
@[simp]
theorem hodgeNumber_cohomologicalHodgeStructure (p : ℤ) :
    (A.cohomologicalHodgeStructure hℂ).hodgeNumber p =
      if p = 0 ∨ p = 1 then A.relativeDimension (IsLocalRing.closedPoint ℂ) else 0 := by
  rw [cohomologicalHodgeStructure_def, IsUniformization.hodgeNumber_cohomologicalHodgeStructure,
    Module.finrank_fin_fun]

end Structure

section Map

variable (hℂ : IsBaseChange ℂ ιℂ) (hℂ' : IsBaseChange ℂ ιℂ') (hℂ'' : IsBaseChange ℂ ιℂ'')

/-- **The morphism of homological Hodge structures** induced by a homomorphism of complex abelian
schemes. -/
noncomputable def homologicalHodgeMap (f : A ⟶ B) :
    Hodge.HodgeStructure.Hom (A.homologicalHodgeStructure hℂ)
      (B.homologicalHodgeStructure hℂ') :=
  A.isUniformization_uniformization.homologicalHodgeHom B.isUniformization_uniformization hℂ hℂ'
    (toOverHom f)

/-- The integral map underlying `homologicalHodgeMap` is the map of period lattices. -/
@[simp]
theorem homologicalHodgeMap_toIntLinearMap (f : A ⟶ B) :
    (homologicalHodgeMap hℂ hℂ' f).toIntLinearMap = periodLatticeMap f :=
  (IsUniformization.homologicalHodgeHom_toIntLinearMap ..).trans (periodLatticeMap_def f).symm

/-- The identity induces the identity of the homological Hodge structure. -/
@[simp]
theorem homologicalHodgeMap_id :
    homologicalHodgeMap hℂ hℂ (𝟙 A) = Hodge.HodgeStructure.Hom.id _ := by
  simp only [homologicalHodgeMap, toOverHom_id]
  exact IsUniformization.homologicalHodgeHom_id ..

/-- A composite induces the composite of the morphisms of homological Hodge structures. -/
theorem homologicalHodgeMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    homologicalHodgeMap hℂ hℂ'' (f ≫ g) =
      (homologicalHodgeMap hℂ' hℂ'' g).comp (homologicalHodgeMap hℂ hℂ' f) := by
  simp only [homologicalHodgeMap, toOverHom_comp]
  exact IsUniformization.homologicalHodgeHom_comp ..

/-- **A homomorphism of complex abelian schemes is determined by its morphism of homological Hodge
structures.** -/
theorem homologicalHodgeMap_injective :
    Function.Injective (homologicalHodgeMap (A := A) (B := B) hℂ hℂ') := fun f g h ↦
  periodLatticeMap_injective <| by
    simpa using congrArg Hodge.HodgeStructure.Hom.toIntLinearMap h

/-- **The morphism of cohomological Hodge structures** induced by a homomorphism of complex abelian
schemes. It goes in the opposite direction. -/
noncomputable def cohomologicalHodgeMap (f : A ⟶ B) :
    Hodge.HodgeStructure.Hom (B.cohomologicalHodgeStructure hℂ')
      (A.cohomologicalHodgeStructure hℂ) :=
  A.isUniformization_uniformization.cohomologicalHodgeHom B.isUniformization_uniformization hℂ hℂ'
    (toOverHom f)

/-- The integral map underlying `cohomologicalHodgeMap` is the transpose of the map of period
lattices. -/
@[simp]
theorem cohomologicalHodgeMap_toIntLinearMap (f : A ⟶ B) :
    (cohomologicalHodgeMap hℂ hℂ' f).toIntLinearMap = (periodLatticeMap f).dualMap :=
  (IsUniformization.cohomologicalHodgeHom_toIntLinearMap ..).trans
    (congrArg LinearMap.dualMap (periodLatticeMap_def f).symm)

/-- The identity induces the identity of the cohomological Hodge structure. -/
@[simp]
theorem cohomologicalHodgeMap_id :
    cohomologicalHodgeMap hℂ hℂ (𝟙 A) = Hodge.HodgeStructure.Hom.id _ := by
  simp only [cohomologicalHodgeMap, toOverHom_id]
  exact IsUniformization.cohomologicalHodgeHom_id ..

/-- A composite induces the composite, in the opposite order, of the morphisms of cohomological
Hodge structures. -/
theorem cohomologicalHodgeMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    cohomologicalHodgeMap hℂ hℂ'' (f ≫ g) =
      (cohomologicalHodgeMap hℂ hℂ' f).comp (cohomologicalHodgeMap hℂ' hℂ'' g) := by
  simp only [cohomologicalHodgeMap, toOverHom_comp]
  exact IsUniformization.cohomologicalHodgeHom_comp ..

/-- **A homomorphism of complex abelian schemes is determined by its morphism of cohomological
Hodge structures.** -/
theorem cohomologicalHodgeMap_injective :
    Function.Injective (cohomologicalHodgeMap (A := A) (B := B) hℂ hℂ') := fun f g h ↦
  periodLatticeMap_injective <| (Module.dualMap_dualMap_eq_iff ℤ _).1 <| congrArg _ <| by
    simpa using congrArg Hodge.HodgeStructure.Hom.toIntLinearMap h

end Map

section Independence

/- Uniformisations `e` of `A` and `e'` of `B`, by any finite-dimensional spaces. -/
variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
  {e' : V' →+ Additive (Points (R := ℂ) B.toOver.hom)}
  (h : IsUniformization e) (h' : IsUniformization e')
  {Lℂ Lℂ' : Type*} [AddCommGroup Lℂ] [Module ℂ Lℂ] [AddCommGroup Lℂ'] [Module ℂ Lℂ']
  {jℂ : e.ker.toIntSubmodule →ₗ[ℤ] Lℂ} {jℂ' : e'.ker.toIntSubmodule →ₗ[ℤ] Lℂ'}
  (hℂ : IsBaseChange ℂ ιℂ) (hℂ' : IsBaseChange ℂ ιℂ')
  (hj : IsBaseChange ℂ jℂ) (hj' : IsBaseChange ℂ jℂ')

/-- **Comparison of the homological Hodge structure with any uniformisation**: the morphism from
the homological Hodge structure of `A` to that of a uniformisation `e` of `A`, induced by the
identity of `A`. It is an isomorphism, with inverse `homologicalHodgeComparisonInv`. -/
noncomputable def homologicalHodgeComparison :
    Hodge.HodgeStructure.Hom (A.homologicalHodgeStructure hℂ) (h.homologicalHodgeStructure hj) :=
  A.isUniformization_uniformization.homologicalHodgeHom h hℂ hj (𝟙 A.toOver)

/-- The integral map underlying `homologicalHodgeComparison` is the canonical map of kernels. -/
@[simp]
theorem homologicalHodgeComparison_toIntLinearMap :
    (homologicalHodgeComparison h hℂ hj).toIntLinearMap =
      A.isUniformization_uniformization.latticeMap h (𝟙 A.toOver) :=
  IsUniformization.homologicalHodgeHom_toIntLinearMap ..

/-- The inverse of `homologicalHodgeComparison`. -/
noncomputable def homologicalHodgeComparisonInv :
    Hodge.HodgeStructure.Hom (h.homologicalHodgeStructure hj) (A.homologicalHodgeStructure hℂ) :=
  h.homologicalHodgeHom A.isUniformization_uniformization hj hℂ (𝟙 A.toOver)

/-- The integral map underlying `homologicalHodgeComparisonInv` is the canonical map of
kernels. -/
@[simp]
theorem homologicalHodgeComparisonInv_toIntLinearMap :
    (homologicalHodgeComparisonInv h hℂ hj).toIntLinearMap =
      h.latticeMap A.isUniformization_uniformization (𝟙 A.toOver) :=
  IsUniformization.homologicalHodgeHom_toIntLinearMap ..

/-- **The homological Hodge structure of `A` does not depend on the uniformisation**: the
comparison morphisms are inverse to each other. -/
@[simp]
theorem homologicalHodgeComparisonInv_comp_homologicalHodgeComparison :
    (homologicalHodgeComparisonInv h hℂ hj).comp (homologicalHodgeComparison h hℂ hj) =
      Hodge.HodgeStructure.Hom.id _ :=
  IsUniformization.homologicalHodgeHom_id_comp_homologicalHodgeHom_id ..

/-- The other composite of `homologicalHodgeComparisonInv_comp_homologicalHodgeComparison`. -/
@[simp]
theorem homologicalHodgeComparison_comp_homologicalHodgeComparisonInv :
    (homologicalHodgeComparison h hℂ hj).comp (homologicalHodgeComparisonInv h hℂ hj) =
      Hodge.HodgeStructure.Hom.id _ :=
  IsUniformization.homologicalHodgeHom_id_comp_homologicalHodgeHom_id ..

/-- **The comparison of homological Hodge structures is natural** in the abelian scheme. -/
theorem homologicalHodgeComparison_comp_homologicalHodgeMap (f : A ⟶ B) :
    (homologicalHodgeComparison h' hℂ' hj').comp (homologicalHodgeMap hℂ hℂ' f) =
      (h.homologicalHodgeHom h' hj hj' (toOverHom f)).comp
        (homologicalHodgeComparison h hℂ hj) := by
  unfold homologicalHodgeComparison homologicalHodgeMap homologicalHodgeStructure
  rw [← IsUniformization.homologicalHodgeHom_comp, ← IsUniformization.homologicalHodgeHom_comp]
  simp only [Category.comp_id, Category.id_comp]

/-- **Comparison of the cohomological Hodge structure with any uniformisation**: the morphism from
the cohomological Hodge structure of `A` to that of a uniformisation `e` of `A`, induced by the
identity of `A`. It is an isomorphism, with inverse `cohomologicalHodgeComparisonInv`. -/
noncomputable def cohomologicalHodgeComparison :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    Hodge.HodgeStructure.Hom (A.cohomologicalHodgeStructure hℂ)
      (h.cohomologicalHodgeStructure hj) :=
  h.cohomologicalHodgeHom A.isUniformization_uniformization hj hℂ (𝟙 A.toOver)

/-- The integral map underlying `cohomologicalHodgeComparison` is the transpose of the canonical
map of kernels. -/
@[simp]
theorem cohomologicalHodgeComparison_toIntLinearMap :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    (cohomologicalHodgeComparison h hℂ hj).toIntLinearMap =
      (h.latticeMap A.isUniformization_uniformization (𝟙 A.toOver)).dualMap :=
  IsUniformization.cohomologicalHodgeHom_toIntLinearMap ..

/-- The inverse of `cohomologicalHodgeComparison`. -/
noncomputable def cohomologicalHodgeComparisonInv :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    Hodge.HodgeStructure.Hom (h.cohomologicalHodgeStructure hj)
      (A.cohomologicalHodgeStructure hℂ) :=
  A.isUniformization_uniformization.cohomologicalHodgeHom h hℂ hj (𝟙 A.toOver)

/-- The integral map underlying `cohomologicalHodgeComparisonInv` is the transpose of the canonical
map of kernels. -/
@[simp]
theorem cohomologicalHodgeComparisonInv_toIntLinearMap :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    (cohomologicalHodgeComparisonInv h hℂ hj).toIntLinearMap =
      (A.isUniformization_uniformization.latticeMap h (𝟙 A.toOver)).dualMap :=
  IsUniformization.cohomologicalHodgeHom_toIntLinearMap ..

/-- **The cohomological Hodge structure of `A` does not depend on the uniformisation**: the
comparison morphisms are inverse to each other. -/
@[simp]
theorem cohomologicalHodgeComparisonInv_comp_cohomologicalHodgeComparison :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    (cohomologicalHodgeComparisonInv h hℂ hj).comp (cohomologicalHodgeComparison h hℂ hj) =
      Hodge.HodgeStructure.Hom.id _ :=
  IsUniformization.cohomologicalHodgeHom_id_comp_cohomologicalHodgeHom_id ..

/-- The other composite of
`cohomologicalHodgeComparisonInv_comp_cohomologicalHodgeComparison`. -/
@[simp]
theorem cohomologicalHodgeComparison_comp_cohomologicalHodgeComparisonInv :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    (cohomologicalHodgeComparison h hℂ hj).comp (cohomologicalHodgeComparisonInv h hℂ hj) =
      Hodge.HodgeStructure.Hom.id _ :=
  IsUniformization.cohomologicalHodgeHom_id_comp_cohomologicalHodgeHom_id ..

/-- **The comparison of cohomological Hodge structures is natural** in the abelian scheme. -/
theorem cohomologicalHodgeComparison_comp_cohomologicalHodgeMap (f : A ⟶ B) :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    haveI := h'.free_toIntSubmodule_ker
    haveI := h'.finite_toIntSubmodule_ker
    (cohomologicalHodgeComparison h hℂ hj).comp (cohomologicalHodgeMap hℂ hℂ' f) =
      (h.cohomologicalHodgeHom h' hj hj' (toOverHom f)).comp
        (cohomologicalHodgeComparison h' hℂ' hj') := by
  have := h.free_toIntSubmodule_ker
  have := h.finite_toIntSubmodule_ker
  have := h'.free_toIntSubmodule_ker
  have := h'.finite_toIntSubmodule_ker
  unfold cohomologicalHodgeComparison cohomologicalHodgeMap cohomologicalHodgeStructure
  rw [← IsUniformization.cohomologicalHodgeHom_comp, ← IsUniformization.cohomologicalHodgeHom_comp]
  simp only [Category.comp_id, Category.id_comp]

end Independence

end TauCeti.AlgebraicGeometry.AbelianScheme
