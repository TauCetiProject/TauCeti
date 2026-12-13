/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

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

/-- Evaluation of a cochain with values in the constant system on a simplex, typed in the fibre
`M` itself rather than in the fibre of the system at the initial vertex. -/
private def constantEval (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ((constantFunctor X).obj M).cochainComplex.X n →ₗ[R] M :=
  cochainComplexEval _ n σ

/-- The degree-`n` comparison: a cochain with values in the constant system with fibre `M`, a
family of elements of `M` indexed by the singular `n`-simplices, is a linear map to `M` from the
singular `n`-chains with coefficients in `R`. -/
def cochainComplexConstantXEquiv (n : ℕ) :
    ((constantFunctor X).obj M).cochainComplex.X n ≃ₗ[R]
      (X.singularCochainComplex (ModuleCat.of R R) R M).X n where
  toFun c := ModuleCat.ofHom (chainsDesc fun σ ↦ constantEval X M n σ c)
  invFun g := (cochainComplexXIso _ n).inv fun σ ↦ g.hom (simplexChain σ 1)
  map_add' c d := by
    -- The sum on the right lives in the `linearYonedaObj` carrier; read it as a sum of morphisms
    -- out of the singular chains, where `singularChains_linearMap_ext` applies.
    change _ = (_ + _ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ M)
    refine ModuleCat.hom_ext (singularChains_linearMap_ext fun σ ↦ ?_)
    -- Unfold `ModuleCat.ofHom` and the sum of morphisms to `chainsDesc` on the chain of `σ`. The
    -- carriers `(singularChains R).obj X` and `TopCat.toSSet.obj X` of the chains differ only up to
    -- unfolding, so `ModuleCat.hom_ofHom` and `ModuleCat.hom_add` do not rewrite here.
    change chainsDesc (fun τ ↦ constantEval X M n τ (c + d)) (simplexChain σ (1 : R)) =
      chainsDesc (fun τ ↦ constantEval X M n τ c) (simplexChain σ (1 : R)) +
        chainsDesc (fun τ ↦ constantEval X M n τ d) (simplexChain σ (1 : R))
    simp only [chainsDesc_simplexChain_one, map_add]
  map_smul' r c := by
    -- As for `map_add'`, read the scalar multiple as one of morphisms out of the singular chains,
    -- then unfold both sides to `chainsDesc` on the chain of `σ`.
    change _ = (r • _ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ M)
    refine ModuleCat.hom_ext (singularChains_linearMap_ext fun σ ↦ ?_)
    change chainsDesc (fun τ ↦ constantEval X M n τ (r • c)) (simplexChain σ (1 : R)) =
      r • chainsDesc (fun τ ↦ constantEval X M n τ c) (simplexChain σ (1 : R))
    simp only [chainsDesc_simplexChain_one, map_smul]
  left_inv c := cochainComplex_ext _ fun σ ↦
    (cochainComplexXIso_inv_eval _ n _ σ).trans
      (chainsDesc_simplexChain_one (fun σ ↦ constantEval X M n σ c) σ)
  right_inv g := ModuleCat.hom_ext (singularChains_linearMap_ext fun σ ↦
    (chainsDesc_simplexChain_one _ σ).trans (cochainComplexXIso_inv_eval _ n _ σ))

/-- The linear map associated to a cochain with values in the constant system takes the chain of
a simplex `σ` to the value of the cochain at `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexConstantXEquiv_apply_simplexChain (n : ℕ)
    (c : ((constantFunctor X).obj M).cochainComplex.X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (a : R) :
    (cochainComplexConstantXEquiv X M n c).hom (simplexChain σ a) =
      a • cochainComplexEval _ n σ c :=
  chainsDesc_simplexChain (fun τ ↦ constantEval X M n τ c) σ a

/-- The cochain with values in the constant system associated to a linear map on singular chains
takes at `σ` the value of the map on the chain of `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexEval_cochainComplexConstantXEquiv_symm_apply (n : ℕ)
    (g : (X.singularCochainComplex (ModuleCat.of R R) R M).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval _ n σ ((cochainComplexConstantXEquiv X M n).symm g) =
      g.hom (simplexChain σ 1) :=
  cochainComplexXIso_inv_eval _ n _ σ

/-- The degreewise identification commutes with the differentials: the linear map of the coboundary
of a cochain with values in the constant system is the linear map of the cochain precomposed with
the singular boundary. -/
lemma cochainComplexConstantXEquiv_d (n : ℕ)
    (c : ((constantFunctor X).obj M).cochainComplex.X n) :
    cochainComplexConstantXEquiv X M (n + 1)
        (((constantFunctor X).obj M).cochainComplex.d n (n + 1) c) =
      (X.singularCochainComplex (ModuleCat.of R R) R M).d n (n + 1)
        (cochainComplexConstantXEquiv X M n c) := by
  rw [ChainComplex.linearYonedaObj_d_apply]
  refine ModuleCat.hom_ext (singularChains_linearMap_ext fun σ ↦ ?_)
  -- Unfold both sides to `chainsDesc`, the composite on the right to the singular boundary
  -- followed by `chainsDesc`; as in `map_add'`, the two carriers of the chains block a rewrite
  -- with `cochainComplexConstantXEquiv_apply_simplexChain` and `ModuleCat.hom_comp`.
  change chainsDesc (fun τ ↦ constantEval X M (n + 1) τ _) (simplexChain σ (1 : R)) =
    chainsDesc (fun τ ↦ constantEval X M n τ c)
      (((singularChains R).obj X).d (n + 1) n (simplexChain σ (1 : R)))
  rw [singularChains_d_simplexChain, map_sum, chainsDesc_simplexChain_one]
  simp only [map_zsmul, chainsDesc_simplexChain_one]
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
    ModuleCat.hom_ext (singularChains_linearMap_ext (k := R) fun σ ↦ ?_))
  -- Unfold the composites, `cochainComplexConstantIso` and `TopCat.singularCochainComplexMap`
  -- (precomposition with the chain map of `f`) to evaluations of the degreewise identification,
  -- which `simp` cannot reach through the `linearYonedaObj` carriers.
  change (cochainComplexConstantXEquiv Y M n
      ((cochainComplexCoefficientMap (pullbackConstantIso f.hom M).hom).f n
        ((cochainComplexPullback f ((constantFunctor X).obj M)).f n c))).hom (simplexChain σ 1) =
    (cochainComplexConstantXEquiv X M n c).hom (((singularChains R).map f).f n (simplexChain σ 1))
  rw [singularChains_map_f_simplexChain, cochainComplexConstantXEquiv_apply_simplexChain,
    cochainComplexConstantXEquiv_apply_simplexChain, cochainComplexCoefficientMap_eval,
    cochainComplexPullback_eval, pullbackConstantIso_hom_app]
  -- The value lies in the fibre at the initial vertex of the constant system, which is `M`.
  exact congrArg ((1 : R) • ·) (CategoryTheory.id_apply (X := M) _)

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
    ModuleCat.hom_ext (singularChains_linearMap_ext (k := R) fun σ ↦ ?_))
  simp only [HomologicalComplex.comp_f,
    ChainComplex.linearYonedaObjMap_f_hom_apply, cochainComplexConstantIso_hom_f_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Restate the goal with the chains of `(singularChains R).obj X`, on which
  -- `cochainComplexConstantXEquiv_apply_simplexChain` is stated.
  change (cochainComplexConstantXEquiv X M' n
      ((cochainComplexCoefficientMap ((constantFunctor X).map g)).f n c)).hom
        (simplexChain σ (1 : R)) =
    g.hom ((cochainComplexConstantXEquiv X M n c).hom (simplexChain σ (1 : R)))
  rw [cochainComplexConstantXEquiv_apply_simplexChain,
    cochainComplexConstantXEquiv_apply_simplexChain, one_smul, one_smul,
    cochainComplexCoefficientMap_eval, constantFunctor_map_app]
  -- `ConcreteCategory.hom` on `ModuleCat` is `ModuleCat.Hom.hom`.
  rfl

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
