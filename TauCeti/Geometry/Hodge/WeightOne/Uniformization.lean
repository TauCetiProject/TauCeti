/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeightOne.Cohomological
public import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
import TauCeti.Algebra.Module.ZLattice.Rank

/-!
# The Hodge structures of a uniformised group scheme

Let `e : V → A(R)` be a uniformisation (`TauCeti.SchemePointTopology.IsUniformization`) of a group
scheme `A`, for instance of an abelian scheme over `Spec ℂ`, by a finite-dimensional complex vector
space `V`. Its kernel `Λ` is a full lattice in `V`, so `A(R) = V / Λ` is a complex torus and `Λ`
is its first homology group. Multiplication by `i` on `V` is a complex structure `J` on `ℝ ⊗ Λ`
(`TauCeti.ComplexTorus.almostComplexStructure`), and it gives

* the homological Hodge structure on `Λ = H₁`, of weight `-1` and types `(-1, 0)`, `(0, -1)`;
* the cohomological Hodge structure on `Hom(Λ, ℤ) = H¹`, its dual, of weight one and types
  `(1, 0)`, `(0, 1)`.

In both, the two nonzero Hodge numbers are the complex dimension of `V`.

A homomorphism `g : A ⟶ B` of group schemes lifts to a `ℂ`-linear map between uniformising spaces
(`TauCeti.SchemePointTopology.IsUniformization.linearLift`), whose restriction to the lattices is a
morphism of Hodge structures: covariant on `H₁`, contravariant on `H¹`. This is functorial, so an
isomorphism `A ≅ B` induces inverse isomorphisms of Hodge structures. For the identity of `A` and
two uniformisations `e`, `e'` of the same `A(R)` this says that the Hodge structures do not depend
on the uniformisation up to an isomorphism, which is canonical.

The Hodge structures are taken in any model `ιℂ : Λ → Λℂ` of the complexification of `Λ`.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.almostComplexStructure`: multiplication by `i` on
  the realification of the kernel.
* `TauCeti.SchemePointTopology.IsUniformization.homologicalHodgeStructure`,
  `TauCeti.SchemePointTopology.IsUniformization.cohomologicalHodgeStructure`: the Hodge structures
  on the kernel `Λ` and on `Hom(Λ, ℤ)`.
* `TauCeti.SchemePointTopology.IsUniformization.latticeMap`: the map of kernels induced by a
  homomorphism of group schemes.
* `TauCeti.SchemePointTopology.IsUniformization.homologicalHodgeHom`,
  `TauCeti.SchemePointTopology.IsUniformization.cohomologicalHodgeHom`: the morphisms of Hodge
  structures induced by a homomorphism of group schemes.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.hodgeNumber_homologicalHodgeStructure`,
  `TauCeti.SchemePointTopology.IsUniformization.hodgeNumber_cohomologicalHodgeStructure`: the Hodge
  numbers.
* `TauCeti.SchemePointTopology.IsUniformization.homologicalHodgeHom_id`,
  `TauCeti.SchemePointTopology.IsUniformization.homologicalHodgeHom_comp`, and their cohomological
  versions: functoriality.
* `TauCeti.SchemePointTopology.IsUniformization.homologicalHodgeHom_inv_comp_hom`,
  `TauCeti.SchemePointTopology.IsUniformization.homologicalHodgeHom_comp_of_same`: isomorphisms of
  group schemes, and changes of uniformisation, induce isomorphisms of Hodge structures; likewise
  `TauCeti.SchemePointTopology.IsUniformization.cohomologicalHodgeHom_hom_comp_inv` and
  `TauCeti.SchemePointTopology.IsUniformization.cohomologicalHodgeHom_comp_of_same`.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §1.1, for complex tori and their lattices.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.SchemePointTopology.IsUniformization

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ] [Algebra R ℂ]
  [IsScalarTower k R ℂ] {A B C : Over (Spec (.of k))} [GrpObj A] [GrpObj B] [GrpObj C]
  {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  [NormedAddCommGroup V''] [NormedSpace ℂ V''] [FiniteDimensional ℂ V'']
  {e : V →+ Additive (Points (R := R) A.hom)} {e' : V' →+ Additive (Points (R := R) B.hom)}
  {e'' : V'' →+ Additive (Points (R := R) C.hom)}

/-- The **complex structure of a uniformised group scheme** on the realification of the kernel of
the uniformisation: that of the complex torus `V / ker e`, multiplication by `i` on `V`. -/
noncomputable def almostComplexStructure (h : IsUniformization e) :
    AlmostComplexStructure (Hodge.Realification e.ker.toIntSubmodule) :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  ComplexTorus.almostComplexStructure e.ker.toIntSubmodule

/-- The complex structure of a uniformised group scheme is that of the torus `V / ker e`. -/
theorem almostComplexStructure_def (h : IsUniformization e) :
    haveI := h.discreteTopology_ker
    haveI := h.isZLattice_toIntSubmodule_ker
    h.almostComplexStructure = ComplexTorus.almostComplexStructure e.ker.toIntSubmodule :=
  (rfl)

/-- The kernel of a uniformisation is a free abelian group. -/
theorem free_ker (h : IsUniformization e) : Module.Free ℤ e.ker.toIntSubmodule :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  ZLattice.module_free ℝ _

/-- The kernel of a uniformisation is a finitely generated abelian group. -/
theorem finite_ker (h : IsUniformization e) : Module.Finite ℤ e.ker.toIntSubmodule :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  ZLattice.module_finite ℝ _

/-- The kernel of a uniformisation by `V` has rank twice the complex dimension of `V`. -/
theorem finrank_ker (h : IsUniformization e) :
    finrank ℤ e.ker.toIntSubmodule = 2 * finrank ℂ V :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  ZLattice.finrank_eq_two_mul_finrank_complex _

section LatticeMap

/-- The map of kernels induced by a homomorphism `g : A ⟶ B` of uniformised group schemes: the
restriction of its linear lift. -/
noncomputable def latticeMap (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] : e.ker.toIntSubmodule →ₗ[ℤ] e'.ker.toIntSubmodule :=
  ((h.linearLift h' g).restrictScalars ℤ).restrict fun _ hv ↦ h.linearLift_mem_ker h' g hv

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
/-- The map of kernels is the linear lift. -/
@[simp]
theorem coe_latticeMap_apply (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] (x : e.ker.toIntSubmodule) :
    (h.latticeMap h' g x : V') = h.linearLift h' g x :=
  (rfl)

omit [FiniteDimensional ℂ V] in
/-- The identity induces the identity of the kernel. -/
@[simp]
theorem latticeMap_id (h : IsUniformization e) : h.latticeMap h (𝟙 A) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ V''] in
/-- A composite induces the composite of the maps of kernels. -/
theorem latticeMap_comp (h : IsUniformization e) (h' : IsUniformization e')
    (h'' : IsUniformization e'') (g : A ⟶ B) [IsMonHom g] (g' : B ⟶ C) [IsMonHom g'] :
    h.latticeMap h'' (g ≫ g') = h'.latticeMap h'' g' ∘ₗ h.latticeMap h' g :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp [h.linearLift_comp h' h'' g g'])

/-- The real extension of the map of kernels is complex linear for the complex structures of the
two tori. -/
theorem isComplexLinearMap_baseChange_latticeMap (h : IsUniformization e)
    (h' : IsUniformization e') (g : A ⟶ B) [IsMonHom g] :
    IsComplexLinearMap h.almostComplexStructure h'.almostComplexStructure
      ((h.latticeMap h' g).baseChange ℝ) :=
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  have := h'.discreteTopology_ker
  have := h'.isZLattice_toIntSubmodule_ker
  ComplexTorus.isComplexLinearMap_baseChange _ _ (h.linearLift h' g) _

end LatticeMap

variable {Λℂ Λℂ' Λℂ'' : Type*} [AddCommGroup Λℂ] [Module ℂ Λℂ] [AddCommGroup Λℂ'] [Module ℂ Λℂ']
  [AddCommGroup Λℂ''] [Module ℂ Λℂ''] {ιℂ : e.ker.toIntSubmodule →ₗ[ℤ] Λℂ}
  {ιℂ' : e'.ker.toIntSubmodule →ₗ[ℤ] Λℂ'} {ιℂ'' : e''.ker.toIntSubmodule →ₗ[ℤ] Λℂ''}

open AlmostComplexStructure

/-- The **homological Hodge structure of a uniformised group scheme**: the Hodge structure of
weight `-1` and types `(-1, 0)`, `(0, -1)` on the kernel `Λ = H₁` of the uniformisation, with
`H^{-1,0}` the `+i`-eigenspace of the complex structure of `V`. -/
noncomputable def homologicalHodgeStructure (h : IsUniformization e) (hℂ : IsBaseChange ℂ ιℂ) :
    Hodge.HodgeStructure hℂ (-1) :=
  RiemannForm.homological h.almostComplexStructure hℂ

/-- The homological Hodge structure of a uniformised group scheme is that of its complex
structure. -/
theorem homologicalHodgeStructure_def (h : IsUniformization e) (hℂ : IsBaseChange ℂ ιℂ) :
    h.homologicalHodgeStructure hℂ = RiemannForm.homological h.almostComplexStructure hℂ :=
  (rfl)

/-- The **cohomological Hodge structure of a uniformised group scheme**: the Hodge structure of
weight one and types `(1, 0)`, `(0, 1)` on `Hom(Λ, ℤ) = H¹`, dual to the homological one. -/
noncomputable def cohomologicalHodgeStructure (h : IsUniformization e) (hℂ : IsBaseChange ℂ ιℂ) :
    haveI := h.free_ker
    haveI := h.finite_ker
    Hodge.HodgeStructure (Hodge.isBaseChange_dualLatticeMap hℂ) 1 :=
  haveI := h.free_ker
  haveI := h.finite_ker
  RiemannForm.cohomological h.almostComplexStructure hℂ

/-- The cohomological Hodge structure of a uniformised group scheme is that of its complex
structure. -/
theorem cohomologicalHodgeStructure_def (h : IsUniformization e) (hℂ : IsBaseChange ℂ ιℂ) :
    haveI := h.free_ker
    haveI := h.finite_ker
    h.cohomologicalHodgeStructure hℂ = RiemannForm.cohomological h.almostComplexStructure hℂ :=
  (rfl)

/-- **The Hodge numbers of `H₁`**: `h^{-1,0}` and `h^{0,-1}` are the complex dimension of the
uniformising space, and all other Hodge numbers vanish. -/
theorem hodgeNumber_homologicalHodgeStructure (h : IsUniformization e) (hℂ : IsBaseChange ℂ ιℂ)
    (p : ℤ) :
    (h.homologicalHodgeStructure hℂ).hodgeNumber p =
      if p = -1 ∨ p = 0 then finrank ℂ V else 0 := by
  have := h.free_ker
  have := h.finite_ker
  have h2 := RiemannForm.two_mul_homological_hodgeNumber h.almostComplexStructure hℂ p
  rw [h.finrank_ker] at h2
  rw [homologicalHodgeStructure_def]
  split_ifs at h2 ⊢ <;> omega

/-- **The Hodge numbers of `H¹`**: `h^{1,0}` and `h^{0,1}` are the complex dimension of the
uniformising space, and all other Hodge numbers vanish. -/
theorem hodgeNumber_cohomologicalHodgeStructure (h : IsUniformization e)
    (hℂ : IsBaseChange ℂ ιℂ) (p : ℤ) :
    (h.cohomologicalHodgeStructure hℂ).hodgeNumber p =
      if p = 0 ∨ p = 1 then finrank ℂ V else 0 := by
  have := h.free_ker
  have := h.finite_ker
  have h2 := RiemannForm.two_mul_cohomological_hodgeNumber h.almostComplexStructure hℂ p
  rw [h.finrank_ker] at h2
  rw [cohomologicalHodgeStructure_def]
  split_ifs at h2 ⊢ <;> omega

section Hom

variable (h : IsUniformization e) (h' : IsUniformization e') (h'' : IsUniformization e'')
  (hℂ : IsBaseChange ℂ ιℂ) (hℂ' : IsBaseChange ℂ ιℂ') (hℂ'' : IsBaseChange ℂ ιℂ'')

/-- **The morphism of homological Hodge structures of a homomorphism of group schemes**, given on
the kernels of the uniformisations by the linear lift of the homomorphism. -/
noncomputable def homologicalHodgeHom (g : A ⟶ B) [IsMonHom g] :
    Hodge.HodgeStructure.Hom (h.homologicalHodgeStructure hℂ)
      (h'.homologicalHodgeStructure hℂ') :=
  RiemannForm.homologicalHom hℂ hℂ' (h.latticeMap h' g)
    (h.isComplexLinearMap_baseChange_latticeMap h' g)

/-- The integral map underlying `homologicalHodgeHom` is the map of kernels. -/
@[simp]
theorem homologicalHodgeHom_toIntLinearMap (g : A ⟶ B) [IsMonHom g] :
    (h.homologicalHodgeHom h' hℂ hℂ' g).toIntLinearMap = h.latticeMap h' g :=
  RiemannForm.homologicalHom_toIntLinearMap ..

/-- The identity induces the identity of the homological Hodge structure. -/
@[simp]
theorem homologicalHodgeHom_id :
    h.homologicalHodgeHom h hℂ hℂ (𝟙 A) = Hodge.HodgeStructure.Hom.id _ :=
  Hodge.HodgeStructure.Hom.ext fun _ ↦ by simp

/-- A composite of homomorphisms induces the composite of the morphisms of homological Hodge
structures. -/
theorem homologicalHodgeHom_comp (g : A ⟶ B) [IsMonHom g] (g' : B ⟶ C) [IsMonHom g'] :
    h.homologicalHodgeHom h'' hℂ hℂ'' (g ≫ g') =
      (h'.homologicalHodgeHom h'' hℂ' hℂ'' g').comp (h.homologicalHodgeHom h' hℂ hℂ' g) :=
  Hodge.HodgeStructure.Hom.ext fun _ ↦ by simp [h.latticeMap_comp h' h'' g g']

/-- **Isomorphic group schemes have isomorphic homological Hodge structures**: the morphisms
induced by an isomorphism and by its inverse are inverse to each other. Exchanging the two group
schemes gives the other composite. -/
theorem homologicalHodgeHom_inv_comp_hom (g : A ≅ B) [IsMonHom g.hom] :
    (h'.homologicalHodgeHom h hℂ' hℂ g.inv).comp (h.homologicalHodgeHom h' hℂ hℂ' g.hom) =
      Hodge.HodgeStructure.Hom.id _ := by
  rw [← homologicalHodgeHom_comp]
  simp only [Iso.hom_inv_id, homologicalHodgeHom_id]

/-- **The morphism of cohomological Hodge structures of a homomorphism of group schemes**, given
by the transpose of the map of kernels. It goes in the opposite direction. -/
noncomputable def cohomologicalHodgeHom (g : A ⟶ B) [IsMonHom g] :
    haveI := h.free_ker
    haveI := h.finite_ker
    haveI := h'.free_ker
    haveI := h'.finite_ker
    Hodge.HodgeStructure.Hom (h'.cohomologicalHodgeStructure hℂ')
      (h.cohomologicalHodgeStructure hℂ) :=
  haveI := h.free_ker
  haveI := h.finite_ker
  haveI := h'.free_ker
  haveI := h'.finite_ker
  RiemannForm.cohomologicalHom hℂ hℂ' (h.latticeMap h' g)
    (h.isComplexLinearMap_baseChange_latticeMap h' g)

/-- The integral map underlying `cohomologicalHodgeHom` is the transpose of the map of kernels. -/
@[simp]
theorem cohomologicalHodgeHom_toIntLinearMap (g : A ⟶ B) [IsMonHom g] :
    haveI := h.free_ker
    haveI := h.finite_ker
    haveI := h'.free_ker
    haveI := h'.finite_ker
    (h.cohomologicalHodgeHom h' hℂ hℂ' g).toIntLinearMap = (h.latticeMap h' g).dualMap :=
  haveI := h.free_ker
  haveI := h.finite_ker
  haveI := h'.free_ker
  haveI := h'.finite_ker
  RiemannForm.cohomologicalHom_toIntLinearMap ..

/-- The identity induces the identity of the cohomological Hodge structure. -/
@[simp]
theorem cohomologicalHodgeHom_id :
    haveI := h.free_ker
    haveI := h.finite_ker
    h.cohomologicalHodgeHom h hℂ hℂ (𝟙 A) = Hodge.HodgeStructure.Hom.id _ :=
  haveI := h.free_ker
  haveI := h.finite_ker
  Hodge.HodgeStructure.Hom.ext fun _ ↦ by simp

/-- A composite of homomorphisms induces the composite, in the opposite order, of the morphisms of
cohomological Hodge structures. -/
theorem cohomologicalHodgeHom_comp (g : A ⟶ B) [IsMonHom g] (g' : B ⟶ C) [IsMonHom g'] :
    haveI := h.free_ker
    haveI := h.finite_ker
    haveI := h'.free_ker
    haveI := h'.finite_ker
    haveI := h''.free_ker
    haveI := h''.finite_ker
    h.cohomologicalHodgeHom h'' hℂ hℂ'' (g ≫ g') =
      (h.cohomologicalHodgeHom h' hℂ hℂ' g).comp (h'.cohomologicalHodgeHom h'' hℂ' hℂ'' g') :=
  haveI := h.free_ker
  haveI := h.finite_ker
  haveI := h'.free_ker
  haveI := h'.finite_ker
  haveI := h''.free_ker
  haveI := h''.finite_ker
  Hodge.HodgeStructure.Hom.ext fun _ ↦ by
    simp [h.latticeMap_comp h' h'' g g', LinearMap.dualMap_comp_dualMap]

/-- **Isomorphic group schemes have isomorphic cohomological Hodge structures**: the morphisms
induced by an isomorphism and by its inverse are inverse to each other. -/
theorem cohomologicalHodgeHom_hom_comp_inv (g : A ≅ B) [IsMonHom g.hom] :
    haveI := h.free_ker
    haveI := h.finite_ker
    haveI := h'.free_ker
    haveI := h'.finite_ker
    (h.cohomologicalHodgeHom h' hℂ hℂ' g.hom).comp (h'.cohomologicalHodgeHom h hℂ' hℂ g.inv) =
      Hodge.HodgeStructure.Hom.id _ := by
  rw [← cohomologicalHodgeHom_comp]
  simp only [Iso.hom_inv_id, cohomologicalHodgeHom_id]

end Hom

section Independence

variable {e₁ : V' →+ Additive (Points (R := R) A.hom)}
  {ι₁ : e₁.ker.toIntSubmodule →ₗ[ℤ] Λℂ'}
  (h : IsUniformization e) (h₁ : IsUniformization e₁)
  (hℂ : IsBaseChange ℂ ιℂ) (hℂ₁ : IsBaseChange ℂ ι₁)

/-- **The homological Hodge structure does not depend on the uniformisation**, up to isomorphism:
for two uniformisations of the same group scheme, the comparison morphisms induced by the identity
are inverse to each other. -/
theorem homologicalHodgeHom_comp_of_same :
    (h₁.homologicalHodgeHom h hℂ₁ hℂ (𝟙 A)).comp (h.homologicalHodgeHom h₁ hℂ hℂ₁ (𝟙 A)) =
      Hodge.HodgeStructure.Hom.id _ :=
  haveI : IsMonHom (Iso.refl A).hom := inferInstanceAs (IsMonHom (𝟙 A))
  h.homologicalHodgeHom_inv_comp_hom h₁ hℂ hℂ₁ (Iso.refl A)

/-- **The cohomological Hodge structure does not depend on the uniformisation**, up to
isomorphism: for two uniformisations of the same group scheme, the comparison morphisms induced by
the identity are inverse to each other. -/
theorem cohomologicalHodgeHom_comp_of_same :
    haveI := h.free_ker
    haveI := h.finite_ker
    haveI := h₁.free_ker
    haveI := h₁.finite_ker
    (h.cohomologicalHodgeHom h₁ hℂ hℂ₁ (𝟙 A)).comp (h₁.cohomologicalHodgeHom h hℂ₁ hℂ (𝟙 A)) =
      Hodge.HodgeStructure.Hom.id _ :=
  haveI : IsMonHom (Iso.refl A).hom := inferInstanceAs (IsMonHom (𝟙 A))
  h.cohomologicalHodgeHom_hom_comp_inv h₁ hℂ hℂ₁ (Iso.refl A)

end Independence

end TauCeti.SchemePointTopology.IsUniformization
