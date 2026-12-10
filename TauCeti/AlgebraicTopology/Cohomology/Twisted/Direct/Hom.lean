/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.LocalCoefficient.Dual

/-!
# Direct cochains with values in a Hom system are cochains on twisted chains

Let `L` be a local coefficient system of modules over a commutative ring `R` on a space `X`, and
`M` an `R`-module. There are two cochain complexes of `X` built from `L` and `M`.

* The **direct** singular cochains with values in a local system `K`
  (`TauCeti.LocalCoefficientSystem.cochainComplex`) assign to every singular simplex `σ` an element
  of the fibre of `K` at the initial vertex of `σ`.
* The **twisted** singular cochains (`TauCeti.LocalCoefficientSystem.twistedCochainComplex`) are the
  morphisms from the singular chains twisted by `L` into `M`.

The twisted chains of degree `n` are the coproduct, over the singular `n`-simplices `σ`, of the
fibres `L(σ(0))`. So a twisted cochain is a family of morphisms `L(σ(0)) ⟶ M`, that is, a direct
cochain with values in the Hom system `Hom_R(L, M)` (`TauCeti.LocalCoefficientSystem.homSystem`),
whose fibre at `x` is the module of morphisms `L(x) ⟶ M`. The two differentials agree: the twisted
boundary transports a coefficient from the initial vertex of a simplex to that of its zeroth face,
and the direct coboundary transports the value on the face back along the inverse path, which in
the Hom system is precomposition with the forward transport in `L`. This identifies the two
complexes (`TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso`), naturally in `L`
(`TauCeti.LocalCoefficientSystem.cochainComplexCoefficientMap_homSystemMap_comp`), and hence their
cohomology (`TauCeti.LocalCoefficientSystem.cohomologyHomSystemIso`). For `M = R` the fibres of
the Hom system are the duals `Hom_R(L(x), R)`, so cochains with values in the dual of `L` are the
morphisms from `L`-twisted chains into `R`, as in Hatcher §3.H. Cochains with values in `L`
itself, with no reflexivity hypothesis on its fibres, are not of this form.

For a constant system with fibre `N`, the twisted chains are the singular chains with coefficients
in `N` (`TauCeti.LocalCoefficientSystem.twistedChainComplexConstantIso`) and the Hom system is
constant with fibre `N ⟶ M` (`TauCeti.LocalCoefficientSystem.homSystemConstantIso`). So the direct
cochains with values in the constant system with fibre `N ⟶ M` are the singular cochains
`Hom(C_*(X; N), M)` (`TauCeti.LocalCoefficientSystem.cochainComplexConstantIso`), a cochain being
sent to the morphism whose restriction to the summand of each simplex `σ` is its value at `σ`
(`TauCeti.LocalCoefficientSystem.ι_cochainComplexConstantIso_hom_f`). This is the comparison of
direct cochains of constant systems with ordinary singular cochains, and of their cohomology
(`TauCeti.LocalCoefficientSystem.cohomologyConstantIso`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso`: direct cochains with values in
  `Hom_R(L, M)` are the twisted cochains `Hom(C_*(X; L), M)`.
* `TauCeti.LocalCoefficientSystem.cochainComplexConstantIso`: direct cochains with values in the
  constant system with fibre `N ⟶ M` are the singular cochains `Hom(C_*(X; N), M)`.

## Main results

* `TauCeti.LocalCoefficientSystem.ι_cochainComplexHomSystemIso_hom_f`,
  `TauCeti.LocalCoefficientSystem.cochainComplexEval_cochainComplexHomSystemIso_inv_f`: the
  comparison on the summand of a simplex.
* `TauCeti.LocalCoefficientSystem.cochainComplexCoefficientMap_homSystemMap_comp`: the comparison
  is natural in the local coefficient system.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (cohomology with
  local coefficients, as cochains with values in the coefficient system).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

section HomSystem

variable (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R)

/-- An element of a fibre of the Hom system is a morphism out of the fibre of `L`. -/
private def homSystemObjEquiv (x : FundamentalGroupoid X) :
    (L.homSystem M).obj x ≃ₗ[R] (L.obj x ⟶ M) :=
  LinearEquiv.refl R (L.obj x ⟶ M)

/-- In each degree, a direct cochain with values in `Hom_R(L, M)` is the morphism out of the
twisted chains whose restriction to the summand of each simplex is its value at that simplex. -/
private def cochainComplexHomSystemLinearEquiv (n : ℕ) :
    (L.homSystem M).cochainComplex.X n ≃ₗ[R] (L.twistedCochainComplex R M).X n where
  toFun c := (twistedChainComplexDesc L fun σ ↦
    homSystemObjEquiv L M _ (cochainComplexEval (L.homSystem M) n σ c) :
    (twistedChainComplex L).X n ⟶ M)
  invFun f := (cochainComplexXIso (L.homSystem M) n).inv fun σ ↦
    (homSystemObjEquiv L M _).symm
      (ιTwistedChainComplex L n σ ≫ (f : (twistedChainComplex L).X n ⟶ M))
  map_add' c d := twistedChainComplex_hom_ext L fun σ ↦ by
    rw [Preadditive.comp_add, ιTwistedChainComplex_twistedChainComplexDesc,
      ιTwistedChainComplex_twistedChainComplexDesc, ιTwistedChainComplex_twistedChainComplexDesc]
    simp
  map_smul' r c := twistedChainComplex_hom_ext L fun σ ↦ by
    simp
  left_inv c := cochainComplex_ext _ fun σ ↦ by
    simp
  right_inv f := twistedChainComplex_hom_ext L fun σ ↦ by
    simp

private lemma ι_cochainComplexHomSystemLinearEquiv (n : ℕ)
    (c : (L.homSystem M).cochainComplex.X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ιTwistedChainComplex L n σ ≫
        (cochainComplexHomSystemLinearEquiv L M n c : (twistedChainComplex L).X n ⟶ M) =
      cochainComplexEval (L.homSystem M) n σ c :=
  ιTwistedChainComplex_twistedChainComplexDesc L _ σ

/-- **Direct cochains with values in a Hom system are cochains on twisted chains.** The direct
singular cochains of `X` with values in `Hom_R(L, M)` are the twisted singular cochains, the
morphisms from the singular chains twisted by `L` into `M`. -/
def cochainComplexHomSystemIso :
    (L.homSystem M).cochainComplex ≅ L.twistedCochainComplex R M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (cochainComplexHomSystemLinearEquiv L M n).toModuleIso) <| by
    rintro n _ rfl
    ext c : 2
    refine twistedChainComplex_hom_ext L fun σ ↦ ?_
    simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
      TauCeti.ChainComplex.linearYonedaObj_d_apply, ι_cochainComplexHomSystemLinearEquiv,
      cochainComplex_d_eval]
    rw [ιTwistedChainComplex_d_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc, ι_cochainComplexHomSystemLinearEquiv]
    -- The Hom system transports along `γ` by precomposition with `L.map (inv γ)`, and here
    -- `γ` is itself the inverse of the vertex transport.
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      (congrArg (· ≫ _) (congrArg L.map IsIso.inv_inv)).symm

/-- The comparison sends a direct cochain `c` to the morphism out of the twisted chains whose
restriction to the summand of a simplex `σ` is the value of `c` at `σ`. -/
-- Not `@[simp]`: the left-hand side applies a morphism of `ModuleCat` whose source and target are
-- only definitionally the modules of morphisms, which `simp` re-elaborates, so it is not in simp
-- normal form; use `rw` or apply it as a term.
lemma ι_cochainComplexHomSystemIso_hom_f (n : ℕ) (c : (L.homSystem M).cochainComplex.X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    ιTwistedChainComplex L n σ ≫ (L.cochainComplexHomSystemIso M).hom.f n c =
      cochainComplexEval (L.homSystem M) n σ c :=
  ι_cochainComplexHomSystemLinearEquiv L M n c σ

/-- The inverse comparison sends a morphism `f` out of the twisted chains to the direct cochain
whose value at a simplex `σ` is the restriction of `f` to the summand of `σ`. -/
-- Not `@[simp]`, for the same reason as `ι_cochainComplexHomSystemIso_hom_f`.
lemma cochainComplexEval_cochainComplexHomSystemIso_inv_f (n : ℕ)
    (f : (L.twistedCochainComplex R M).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    cochainComplexEval (L.homSystem M) n σ ((L.cochainComplexHomSystemIso M).inv.f n f) =
      (ιTwistedChainComplex L n σ ≫ f : L.obj (initialVertex σ) ⟶ M) :=
  cochainComplexXIso_inv_eval (L.homSystem M) n _ σ

/-- The cohomology of `X` with values in `Hom_R(L, M)` is the twisted cohomology of `X` with
coefficients in `L` and values in `M`. -/
def cohomologyHomSystemIso (n : ℕ) :
    (L.homSystem M).cohomology n ≅ L.twistedCohomology R M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (L.cochainComplexHomSystemIso M)

@[simp]
lemma cohomologyHomSystemIso_hom (n : ℕ) :
    (L.cohomologyHomSystemIso M n).hom =
      HomologicalComplex.homologyMap (L.cochainComplexHomSystemIso M).hom n := (rfl)

@[simp]
lemma cohomologyHomSystemIso_inv (n : ℕ) :
    (L.cohomologyHomSystemIso M n).inv =
      HomologicalComplex.homologyMap (L.cochainComplexHomSystemIso M).inv n := (rfl)

variable {L} {K : LocalCoefficientSystem.{u, v, max v w} R X}

/-- **Naturality in the local coefficient system.** For `η : L ⟶ K`, the comparison carries the
map of direct cochains induced by precomposition with `η` on the Hom systems to the map of twisted
cochains induced by `η`. -/
@[reassoc]
lemma cochainComplexCoefficientMap_homSystemMap_comp (η : L ⟶ K) :
    cochainComplexCoefficientMap (homSystemMap M η) ≫ (L.cochainComplexHomSystemIso M).hom =
      (K.cochainComplexHomSystemIso M).hom ≫ twistedCochainComplexCoefficientMap R M η := by
  ext n c : 3
  refine twistedChainComplex_hom_ext L fun σ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ι_cochainComplexHomSystemIso_hom_f, twistedCochainComplexCoefficientMap_f_apply,
    ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc,
    ι_cochainComplexHomSystemIso_hom_f]
  exact cochainComplexCoefficientMap_eval (homSystemMap M η) n c σ

end HomSystem

section Constant

variable (X) (M N : ModuleCat.{max v w} R)

/-- **Direct cochains of a constant system are singular cochains.** The direct singular cochains
of `X` with values in the constant system with fibre `N ⟶ M` are the singular cochains
`Hom(C_*(X; N), M)`. -/
def cochainComplexConstantIso :
    ((constantFunctor X).obj (ModuleCat.of R (N ⟶ M))).cochainComplex ≅
      X.singularCochainComplex N R M :=
  (cochainComplexFunctor R X).mapIso (homSystemConstantIso X M N).symm ≪≫
    ((constantFunctor X).obj N).cochainComplexHomSystemIso M ≪≫
      twistedCochainComplexConstantIso R M X N

/-- The comparison sends a direct cochain `c` to the singular cochain whose restriction to the
summand of a simplex `σ` is the value of `c` at `σ`. -/
lemma ι_cochainComplexConstantIso_hom_f (n : ℕ)
    (c : ((constantFunctor X).obj (ModuleCat.of R (N ⟶ M))).cochainComplex.X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ N) σ ≫
        ((cochainComplexConstantIso X M N).hom.f n c :
          (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max v w} R)).obj N).obj
            X).X n ⟶ M) =
      cochainComplexEval _ n σ c := by
  rw [cochainComplexConstantIso, Iso.trans_hom, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, twistedCochainComplexConstantIso_hom]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The map induced on cochains by the comparison of chains is precomposition with it, and on the
  -- summand of `σ` the inverse comparison of chains is the inclusion of the twisted summand.
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((((constantFunctor X).obj N).cochainComplexHomSystemIso M).hom.f n
      ((cochainComplexCoefficientMap (homSystemConstantIso X M N).inv).f n c) :
        (twistedChainComplex ((constantFunctor X).obj N)).X n ⟶ M))
      (ι_twistedChainComplexConstantIso_inv_f X N n σ))).trans
    ((ι_cochainComplexHomSystemIso_hom_f _ M n _ σ).trans
      ((cochainComplexCoefficientMap_eval (homSystemConstantIso X M N).inv n c σ).trans
        (by rw [homSystemConstantIso_inv_app]; rfl)))

/-- The cohomology of `X` with values in the constant system with fibre `N ⟶ M` is the singular
cohomology `H^*(X; N, M)`. -/
def cohomologyConstantIso (n : ℕ) :
    ((constantFunctor X).obj (ModuleCat.of R (N ⟶ M))).cohomology n ≅
      X.singularCohomology N R M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainComplexConstantIso X M N)

@[simp]
lemma cohomologyConstantIso_hom (n : ℕ) :
    (cohomologyConstantIso X M N n).hom =
      HomologicalComplex.homologyMap (cochainComplexConstantIso X M N).hom n := (rfl)

@[simp]
lemma cohomologyConstantIso_inv (n : ℕ) :
    (cohomologyConstantIso X M N n).inv =
      HomologicalComplex.homologyMap (cochainComplexConstantIso X M N).inv n := (rfl)

end Constant

end TauCeti.LocalCoefficientSystem
