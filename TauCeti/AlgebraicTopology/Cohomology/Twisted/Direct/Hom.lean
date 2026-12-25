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
(`TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso_hom_coefficient_naturality`), and
hence their cohomology (`TauCeti.LocalCoefficientSystem.cohomologyHomSystemIso`). When the fibres
of `L` live in the universe of `R`, the Hom system with values in `R` is the dual system of `L`,
and this comparison specializes to the identification of cochains with values in the dual system
with linear forms on twisted chains (`TauCeti.LocalCoefficientSystem.cochainComplexDualIso`), as
in Hatcher §3.H. Cochains with values in `L` itself, with no reflexivity hypothesis on its fibres,
are not of this form.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso`: direct cochains with values in
  `Hom_R(L, M)` are the twisted cochains `Hom(C_*(X; L), M)`.

## Main results

* `TauCeti.LocalCoefficientSystem.ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply`,
  `TauCeti.LocalCoefficientSystem.cochainComplexEval_cochainComplexHomSystemIso_inv_f_apply`: the
  comparison on the summand of a simplex.
* `TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso_hom_coefficient_naturality`: the
  comparison is natural in the local coefficient system.
* `TauCeti.LocalCoefficientSystem.cochainComplexPullback_comp_cochainComplexHomSystemIso_hom`:
  the comparison carries pullback of direct cochains along a continuous map to the map of twisted
  cochains it induces.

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

private lemma ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv_apply (n : ℕ)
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
      TauCeti.ChainComplex.linearYonedaObj_d_apply,
      ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv_apply, cochainComplex_d_eval]
    rw [ιTwistedChainComplex_d_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc,
      ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv_apply]
    -- The Hom system transports along `γ` by precomposition with `L.map (inv γ)`, and here
    -- `γ` is itself the inverse of the vertex transport. The two sides then differ only in
    -- whether the value at the face is read as an element of the Hom system or as a morphism.
    rw [homSystem_map_hom_apply, IsIso.inv_inv]
    rfl

/-- The comparison sends a direct cochain `c` to the morphism out of the twisted chains whose
restriction to the summand of a simplex `σ` is the value of `c` at `σ`. -/
-- Not `@[simp]`: the left-hand side applies a morphism of `ModuleCat` whose source and target are
-- only definitionally the modules of morphisms, which `simp` re-elaborates, so it is not in simp
-- normal form; use `rw` or apply it as a term.
lemma ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply (n : ℕ)
    (c : (L.homSystem M).cochainComplex.X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    ιTwistedChainComplex L n σ ≫ (L.cochainComplexHomSystemIso M).hom.f n c =
      cochainComplexEval (L.homSystem M) n σ c :=
  ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv_apply L M n c σ

/-- The inverse comparison sends a morphism `f` out of the twisted chains to the direct cochain
whose value at a simplex `σ` is the restriction of `f` to the summand of `σ`. -/
-- Not `@[simp]`, for the same reason as
-- `ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply`.
lemma cochainComplexEval_cochainComplexHomSystemIso_inv_f_apply (n : ℕ)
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
lemma cochainComplexHomSystemIso_hom_coefficient_naturality (η : L ⟶ K) :
    cochainComplexCoefficientMap (homSystemMap M η) ≫ (L.cochainComplexHomSystemIso M).hom =
      (K.cochainComplexHomSystemIso M).hom ≫ twistedCochainComplexCoefficientMap R M η := by
  ext n c : 3
  refine twistedChainComplex_hom_ext L fun σ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply,
    twistedCochainComplexCoefficientMap_f_apply,
    ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc,
    ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply, cochainComplexCoefficientMap_eval,
    homSystemMap_app_hom_apply]

end HomSystem

section Pullback

variable {Y : TopCat.{v}} (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, max v w} R Y)
  (M : ModuleCat.{max v w} R)

/-- **Pullback of cochains with values in a Hom system is pullback of twisted cochains.** Under the
identification of cochains with values in `Hom_R(L, M)` with the cochains `Hom(C_*(Y; L), M)`,
pullback along `f` is precomposition with the map of twisted chains induced by `f`. -/
@[reassoc]
lemma cochainComplexPullback_comp_cochainComplexHomSystemIso_hom :
    cochainComplexPullback f (L.homSystem M) ≫
        cochainComplexCoefficientMap (pullbackHomSystemIso f.hom L M).hom ≫
          (((pullback f.hom).obj L).cochainComplexHomSystemIso M).hom =
      (L.cochainComplexHomSystemIso M).hom ≫ twistedCochainComplexMap R M f L := by
  ext n c : 3
  refine twistedChainComplex_hom_ext _ fun σ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedCochainComplexMap_f_apply, ιTwistedChainComplex_twistedChainComplexMap_f_assoc]
  -- Both sides are the value of `c` at the image of `σ`.
  refine (ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply _ M n _ σ).trans ?_
  rw [cochainComplexCoefficientMap_eval, pullbackHomSystemIso_hom_app_hom_apply,
    cochainComplexPullback_eval]
  exact (ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply L M n c _).symm

end Pullback

end TauCeti.LocalCoefficientSystem
