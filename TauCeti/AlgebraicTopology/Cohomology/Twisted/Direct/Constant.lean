/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# Cohomology with values in a constant system is singular cohomology

Let `M` be a module over a commutative ring `R`. A singular `n`-cochain of a space `X` with values
in the constant local system with fibre `M` (`TauCeti.LocalCoefficientSystem.cochainComplex` of
`(constantFunctor X).obj M`) assigns to every singular `n`-simplex an element of `M`, and since
transport in a constant system is the identity, its coboundary is the alternating sum of its values
on the faces (`TauCeti.LocalCoefficientSystem.cochainComplex_d_eval_constant`). Such a family is
the same as an `R`-linear map to `M` from the singular `n`-chains with coefficients in `R`, the
free module on the singular `n`-simplices
(`TauCeti.LocalCoefficientSystem.cochainComplexConstantXEquiv`). So the cochains with values in the
constant system are the singular cochain complex `Hom_R(C_*(X; R), M)` of
`TopCat.singularCochainComplex` (`TauCeti.LocalCoefficientSystem.cochainComplexConstantIso`), and

`Hⁿ(X; M) ≅ Hⁿ(X; R, M)`

(`TauCeti.LocalCoefficientSystem.cohomologyConstantIso`): cohomology with values in a constant
system is ordinary singular cohomology. The comparison is natural in the space, after identifying
the pullback of a constant system with the constant system on the source
(`TauCeti.LocalCoefficientSystem.cochainComplexConstantIso_hom_space_naturality`,
`TauCeti.LocalCoefficientSystem.cohomologyConstantIso_hom_space_naturality`), and in the fibre,
which acts on singular cochains by postcomposition
(`TauCeti.LocalCoefficientSystem.cochainComplexConstantIso_hom_coefficient_naturality`,
`TauCeti.LocalCoefficientSystem.cohomologyConstantIso_hom_coefficient_naturality`).

This is the counterpart, for cochains with values in the local system itself, of
`TauCeti.LocalCoefficientSystem.twistedCohomologyConstantIso`, which compares the complexes of
homomorphisms out of twisted chains.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexConstantXEquiv`: the degreewise identification.
* `TauCeti.LocalCoefficientSystem.cochainComplexConstantIso`: the isomorphism of cochain
  complexes `C^*(X; M) ≅ Hom_R(C_*(X; R), M)`.
* `TauCeti.LocalCoefficientSystem.cohomologyConstantIso`: the induced isomorphism on cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.1 and 3.H.
-/

public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] (X : TopCat.{u}) (M : ModuleCat.{u} R)

/-- The degree-`n` comparison: a cochain with values in the constant system with fibre `M`, a
family of elements of `M` indexed by the singular `n`-simplices, is a linear map to `M` from the
singular `n`-chains with coefficients in `R` (`TauCeti.cochainValuesLinearEquiv`). -/
def cochainComplexConstantXEquiv (n : ℕ) :
    ((constantFunctor X).obj M).cochainComplex.X n ≃ₗ[R]
      (X.singularCochainComplex (ModuleCat.of R R) R M).X n :=
  (cochainComplexXIso _ n).toLinearEquiv ≪≫ₗ
    (cochainValuesLinearEquiv R M (TopCat.toSSet.obj X) n).symm

/-- The value at a simplex `σ` of the linear map associated to a cochain with values in the
constant system is the value of the cochain at `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainValuesEquiv_cochainComplexConstantXEquiv (n : ℕ)
    (c : ((constantFunctor X).obj M).cochainComplex.X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainValuesEquiv R M (TopCat.toSSet.obj X) n (cochainComplexConstantXEquiv X M n c) σ =
      cochainComplexEval _ n σ c := by
  have h := congrFun ((cochainValuesLinearEquiv R M (TopCat.toSSet.obj X) n).apply_symm_apply
    ((cochainComplexXIso _ n).hom c)) σ
  rw [coe_cochainValuesLinearEquiv, cochainComplexXIso_hom_apply] at h
  exact h

/-- The linear map associated to a cochain with values in the constant system takes the chain of
a simplex `σ` to the value of the cochain at `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexConstantXEquiv_apply_simplexChain (n : ℕ)
    (c : ((constantFunctor X).obj M).cochainComplex.X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (a : R) :
    (cochainComplexConstantXEquiv X M n c).hom (simplexChain σ a) =
      a • cochainComplexEval _ n σ c := by
  have h := cochainValuesEquiv_symm_apply R M (TopCat.toSSet.obj X) n
    ((cochainComplexXIso _ n).hom c) σ a
  rw [← coe_cochainValuesLinearEquiv_symm, cochainComplexXIso_hom_apply] at h
  exact h

/-- The cochain with values in the constant system associated to a linear map on singular chains
takes at `σ` the value of the map on the chain of `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexEval_cochainComplexConstantXEquiv_symm_apply (n : ℕ)
    (g : (X.singularCochainComplex (ModuleCat.of R R) R M).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval _ n σ ((cochainComplexConstantXEquiv X M n).symm g) =
      g.hom (simplexChain σ 1) := by
  have h := cochainComplexXIso_inv_eval ((constantFunctor X).obj M) n
    (cochainValuesLinearEquiv R M (TopCat.toSSet.obj X) n g) σ
  refine h.trans ?_
  rw [coe_cochainValuesLinearEquiv]
  exact cochainValuesEquiv_apply R M (TopCat.toSSet.obj X) n g σ

/-- The degreewise identification commutes with the differentials: the linear map of the coboundary
of a cochain with values in the constant system is the linear map of the cochain precomposed with
the singular boundary. -/
lemma cochainComplexConstantXEquiv_d (n : ℕ)
    (c : ((constantFunctor X).obj M).cochainComplex.X n) :
    cochainComplexConstantXEquiv X M (n + 1)
        (((constantFunctor X).obj M).cochainComplex.d n (n + 1) c) =
      (X.singularCochainComplex (ModuleCat.of R R) R M).d n (n + 1)
        (cochainComplexConstantXEquiv X M n c) := by
  refine (cochainValuesEquiv R M (TopCat.toSSet.obj X) (n + 1)).injective (funext fun σ ↦ ?_)
  rw [cochainValuesEquiv_linearYonedaObj_d, cochainValuesEquiv_cochainComplexConstantXEquiv]
  simp only [cochainValuesEquiv_cochainComplexConstantXEquiv, SimplicialObject.δ]
  exact cochainComplex_d_eval_constant M n c σ

/-- **The constant-system comparison.** The singular cochains of `X` with values in the constant
local system with fibre `M` form the singular cochain complex `Hom_R(C_*(X; R), M)`. -/
def cochainComplexConstantIso :
    ((constantFunctor X).obj M).cochainComplex ≅ X.singularCochainComplex (ModuleCat.of R R) R M :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (cochainComplexConstantXEquiv X M n).toModuleIso)
    <| by
      rintro n _ rfl
      exact ModuleCat.hom_ext (LinearMap.ext fun c ↦ (cochainComplexConstantXEquiv_d X M n c).symm)

/-- In each degree, the isomorphism `C^*(X; M) ≅ Hom_R(C_*(X; R), M)` is the degreewise
identification. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexConstantIso_hom_f_apply (n : ℕ)
    (c : ((constantFunctor X).obj M).cochainComplex.X n) :
    (cochainComplexConstantIso X M).hom.f n c = cochainComplexConstantXEquiv X M n c :=
  (rfl)

/-- In each degree, the inverse of `C^*(X; M) ≅ Hom_R(C_*(X; R), M)` is the inverse of the
degreewise identification. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexConstantIso_inv_f_apply (n : ℕ)
    (g : (X.singularCochainComplex (ModuleCat.of R R) R M).X n) :
    (cochainComplexConstantIso X M).inv.f n g = (cochainComplexConstantXEquiv X M n).symm g :=
  (rfl)

/-- **Cohomology with values in a constant system is singular cohomology**:
`Hⁿ(X; M) ≅ Hⁿ(X; R, M)` for the constant local system with fibre `M`. -/
def cohomologyConstantIso (n : ℕ) :
    ((constantFunctor X).obj M).cohomology n ≅ X.singularCohomology (ModuleCat.of R R) R M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainComplexConstantIso X M)

/-- The isomorphism on cohomology is induced by the isomorphism of cochain complexes. -/
lemma cohomologyConstantIso_hom (n : ℕ) :
    (cohomologyConstantIso X M n).hom =
      HomologicalComplex.homologyMap (cochainComplexConstantIso X M).hom n :=
  (rfl)

variable {X} in
/-- The constant-system comparison commutes with pullback along a continuous map, after
identifying the pullback of a constant system with the constant system on the source. -/
@[reassoc]
lemma cochainComplexConstantIso_hom_space_naturality {Y : TopCat.{u}} (f : Y ⟶ X) :
    cochainComplexPullback f ((constantFunctor X).obj M) ≫
        cochainComplexCoefficientMap (pullbackConstantIso f.hom M).hom ≫
          (cochainComplexConstantIso Y M).hom =
      (cochainComplexConstantIso X M).hom ≫ TopCat.singularCochainComplexMap f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦
    (cochainValuesEquiv R M (TopCat.toSSet.obj Y) n).injective (funext fun σ ↦ ?_))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    cochainComplexConstantIso_hom_f_apply]
  rw [TopCat.singularCochainComplexMap_f_apply, cochainValuesEquiv_chainComplexMap,
    cochainValuesEquiv_cochainComplexConstantXEquiv,
    cochainValuesEquiv_cochainComplexConstantXEquiv, cochainComplexCoefficientMap_eval,
    cochainComplexPullback_eval, pullbackConstantIso_hom_app]
  -- The value lies in the fibre at the initial vertex of the constant system, which is `M`.
  exact CategoryTheory.id_apply (X := M) _

variable {M} in
/-- The constant-system comparison commutes with a morphism of fibres, acting on cochains with
values in the constant systems and by postcomposition on singular cochains. -/
@[reassoc]
lemma cochainComplexConstantIso_hom_coefficient_naturality {M' : ModuleCat.{u} R} (g : M ⟶ M') :
    cochainComplexCoefficientMap ((constantFunctor X).map g) ≫
        (cochainComplexConstantIso X M').hom =
      (cochainComplexConstantIso X M).hom ≫
        ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).linearYonedaObjMap R g := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦
    (cochainValuesEquiv R M' (TopCat.toSSet.obj X) n).injective (funext fun σ ↦ ?_))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ChainComplex.linearYonedaObjMap_f_hom_apply, cochainComplexConstantIso_hom_f_apply]
  rw [cochainValuesEquiv_comp, cochainValuesEquiv_cochainComplexConstantXEquiv,
    cochainValuesEquiv_cochainComplexConstantXEquiv, cochainComplexCoefficientMap_eval]
  exact ConcreteCategory.congr_hom (constantFunctor_map_app X g _) _

variable {X} in
/-- The constant-system comparison on cohomology commutes with pullback along a continuous map. -/
@[reassoc]
lemma cohomologyConstantIso_hom_space_naturality {Y : TopCat.{u}} (f : Y ⟶ X) (n : ℕ) :
    cohomologyPullback f ((constantFunctor X).obj M) n ≫
        cohomologyCoefficientMap (pullbackConstantIso f.hom M).hom n ≫
          (cohomologyConstantIso Y M n).hom =
      (cohomologyConstantIso X M n).hom ≫ TopCat.singularCohomologyMap f n := by
  simp only [cohomologyPullback_eq, cohomologyCoefficientMap_eq, cohomologyConstantIso_hom,
    TopCat.singularCohomologyMap, ← HomologicalComplex.homologyMap_comp,
    cochainComplexConstantIso_hom_space_naturality]

variable {M} in
/-- The constant-system comparison on cohomology commutes with a morphism of fibres, acting on
singular cohomology by the change of cochain values. -/
@[reassoc]
lemma cohomologyConstantIso_hom_coefficient_naturality {M' : ModuleCat.{u} R} (g : M ⟶ M')
    (n : ℕ) :
    cohomologyCoefficientMap ((constantFunctor X).map g) n ≫ (cohomologyConstantIso X M' n).hom =
      (cohomologyConstantIso X M n).hom ≫ X.singularCohomologyValueMap R g n := by
  simp only [cohomologyCoefficientMap_eq, cohomologyConstantIso_hom,
    TopCat.singularCohomologyValueMap, ← HomologicalComplex.homologyMap_comp,
    cochainComplexConstantIso_hom_coefficient_naturality]

end TauCeti.LocalCoefficientSystem
