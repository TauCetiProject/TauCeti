/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.LocalCoefficient.Dual
import TauCeti.Algebra.Category.ModuleCat.ULift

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
cohomology (`TauCeti.LocalCoefficientSystem.cohomologyHomSystemIso`). When `M` is the ring `R`
viewed as a module in the universe of the fibres of `L` (through `ULift` in general), the fibres of
the Hom system are the duals `Hom_R(L(x), R)` of the fibres of `L`, as in Hatcher §3.H. This file
proves no comparison with `TauCeti.LocalCoefficientSystem.dual`, whose fibres live in another
universe. Cochains with values in `L` itself, with no reflexivity hypothesis on its fibres, are not
of this form.

For a constant system with fibre `N`, the twisted chains are the singular chains with coefficients
in `N` (`TauCeti.LocalCoefficientSystem.twistedChainComplexConstantIso`) and the Hom system is
constant with fibre `N ⟶ M` (`TauCeti.LocalCoefficientSystem.homSystemConstantIso`). So the direct
cochains with values in the constant system with fibre `N ⟶ M` are the singular cochains
`Hom(C_*(X; N), M)` (`TauCeti.LocalCoefficientSystem.cochainComplexConstantHomIso`), a cochain being
sent to the morphism whose restriction to the summand of each simplex `σ` is its value at `σ`
(`TauCeti.LocalCoefficientSystem.ι_cochainComplexConstantHomIso_hom_f`). Taking `N` to be `R`,
lifted to the universe of `M`, and reading a morphism out of `R` as its value at `1`, the direct
cochains with values in the constant system with fibre `M` are the singular cochains
`Hom(C_*(X; R), M)` (`TauCeti.LocalCoefficientSystem.cochainComplexConstantIso`). This is the
comparison of direct cochains of constant systems with ordinary singular cochains, and of their
cohomology (`TauCeti.LocalCoefficientSystem.cohomologyConstantIso`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso`: direct cochains with values in
  `Hom_R(L, M)` are the twisted cochains `Hom(C_*(X; L), M)`.
* `TauCeti.LocalCoefficientSystem.cochainComplexConstantHomIso`: direct cochains with values in the
  constant system with fibre `N ⟶ M` are the singular cochains `Hom(C_*(X; N), M)`.
* `TauCeti.LocalCoefficientSystem.cochainComplexConstantIso`: direct cochains with values in the
  constant system with fibre `M` are the singular cochains `Hom(C_*(X; R), M)`.

## Main results

* `TauCeti.LocalCoefficientSystem.ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f`,
  `TauCeti.LocalCoefficientSystem.cochainComplexEval_cochainComplexHomSystemIso_inv_f`: the
  comparison on the summand of a simplex.
* `TauCeti.LocalCoefficientSystem.cochainComplexCoefficientMap_homSystemMap_comp`: the comparison
  is natural in the local coefficient system.
* `TauCeti.LocalCoefficientSystem.ι_cochainComplexConstantIso_hom_f_apply`,
  `TauCeti.LocalCoefficientSystem.cochainComplexEval_cochainComplexConstantIso_inv_f`: the
  constant-system comparison on a simplex.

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

private lemma ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv (n : ℕ)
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
      ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv, cochainComplex_d_eval]
    rw [ιTwistedChainComplex_d_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc,
      ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv]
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
lemma ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f (n : ℕ)
    (c : (L.homSystem M).cochainComplex.X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    ιTwistedChainComplex L n σ ≫ (L.cochainComplexHomSystemIso M).hom.f n c =
      cochainComplexEval (L.homSystem M) n σ c :=
  ιTwistedChainComplex_cochainComplexHomSystemLinearEquiv L M n c σ

/-- The inverse comparison sends a morphism `f` out of the twisted chains to the direct cochain
whose value at a simplex `σ` is the restriction of `f` to the summand of `σ`. -/
-- Not `@[simp]`, for the same reason as `ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f`.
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
  rw [ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f,
    twistedCochainComplexCoefficientMap_f_apply,
    ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc,
    ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f, cochainComplexCoefficientMap_eval,
    homSystemMap_app_hom_apply]

end HomSystem

section ConstantHom

variable (X) (M N : ModuleCat.{max v w} R)

/-- **Direct cochains of a constant Hom system are singular cochains.** The direct singular
cochains of `X` with values in the constant system with fibre `N ⟶ M` are the singular cochains
`Hom(C_*(X; N), M)`. -/
def cochainComplexConstantHomIso :
    ((constantFunctor X).obj (ModuleCat.of R (N ⟶ M))).cochainComplex ≅
      X.singularCochainComplex N R M :=
  (cochainComplexFunctor R X).mapIso (homSystemConstantIso X M N).symm ≪≫
    ((constantFunctor X).obj N).cochainComplexHomSystemIso M ≪≫
      twistedCochainComplexConstantIso R M X N

/-- The comparison sends a direct cochain `c` to the singular cochain whose restriction to the
summand of a simplex `σ` is the value of `c` at `σ`. -/
lemma ι_cochainComplexConstantHomIso_hom_f (n : ℕ)
    (c : ((constantFunctor X).obj (ModuleCat.of R (N ⟶ M))).cochainComplex.X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ N) σ ≫
        ((cochainComplexConstantHomIso X M N).hom.f n c :
          (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max v w} R)).obj N).obj
            X).X n ⟶ M) =
      cochainComplexEval _ n σ c := by
  rw [cochainComplexConstantHomIso, Iso.trans_hom, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, twistedCochainComplexConstantIso_hom]
  -- The map induced on cochains by the comparison of chains is precomposition with it, and on the
  -- summand of `σ` the inverse comparison of chains is the inclusion of the twisted summand.
  -- `ChainComplex.linearYonedaFunctor_map_f_hom_apply` states this precomposition, but rewriting
  -- with it fails: `twistedCochainComplexConstantIso_hom` replaces the isomorphism by a map between
  -- `linearYonedaFunctor` objects, which are the twisted and singular cochain complexes only after
  -- unfolding, so the goal no longer typechecks at the transparency used by `rw` and `simp`
  -- (`erw` applies the lemma, but the reassociation after it then fails for the same reason).
  -- Hence the definitional unfolding by `change`, which also states the resulting goal.
  change (Sigma.ι _ σ ≫ (twistedChainComplexConstantIso X N).inv.f n) ≫ _ = _
  rw [ι_twistedChainComplexConstantIso_inv_f]
  refine (ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f _ M n _ σ).trans ?_
  refine (cochainComplexCoefficientMap_eval (homSystemConstantIso X M N).inv n c σ).trans ?_
  rw [homSystemConstantIso_inv_app]
  exact ModuleCat.id_apply _ _

/-- The inverse comparison sends a singular cochain `f` to the direct cochain whose value at a
simplex `σ` is the restriction of `f` to the summand of `σ`. -/
lemma cochainComplexEval_cochainComplexConstantHomIso_inv_f (n : ℕ)
    (f : (X.singularCochainComplex N R M).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval _ n σ ((cochainComplexConstantHomIso X M N).inv.f n f) =
      (Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ N) σ ≫
        (f : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max v w} R)).obj N).obj
          X).X n ⟶ M) : N ⟶ M) := by
  have h := ι_cochainComplexConstantHomIso_hom_f X M N n
    ((cochainComplexConstantHomIso X M N).inv.f n f) σ
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] at h
  exact h.symm

/-- The cohomology of `X` with values in the constant system with fibre `N ⟶ M` is the singular
cohomology `H^*(X; N, M)`. -/
def cohomologyConstantHomIso (n : ℕ) :
    ((constantFunctor X).obj (ModuleCat.of R (N ⟶ M))).cohomology n ≅
      X.singularCohomology N R M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainComplexConstantHomIso X M N)

@[simp]
lemma cohomologyConstantHomIso_hom (n : ℕ) :
    (cohomologyConstantHomIso X M N n).hom =
      HomologicalComplex.homologyMap (cochainComplexConstantHomIso X M N).hom n := (rfl)

@[simp]
lemma cohomologyConstantHomIso_inv (n : ℕ) :
    (cohomologyConstantHomIso X M N n).inv =
      HomologicalComplex.homologyMap (cochainComplexConstantHomIso X M N).inv n := (rfl)

end ConstantHom

section Constant

variable (X) (M : ModuleCat.{max u v w} R)

/-- The constant system with fibre `M` is the constant system with fibre the morphisms from `R`
into `M`. -/
private def constantUliftHomIso :
    (constantFunctor X).obj (ModuleCat.of R (ModuleCat.of R (ULift.{max v w} R) ⟶ M)) ≅
      (constantFunctor X).obj M :=
  (constantFunctor X).mapIso (ModuleCat.homULiftSelfLinearEquiv.{u, max v w} M).toModuleIso

/-- **Direct cochains of a constant system are singular cochains.** The direct singular cochains
of `X` with values in the constant system with fibre `M` are the singular cochains
`Hom(C_*(X; R), M)`, with `R` lifted to the universe of `M`. -/
def cochainComplexConstantIso :
    ((constantFunctor X).obj M).cochainComplex ≅
      X.singularCochainComplex (ModuleCat.of R (ULift.{max v w} R)) R M :=
  (cochainComplexFunctor R X).mapIso (constantUliftHomIso X M).symm ≪≫
    cochainComplexConstantHomIso.{u, v, max u w} X M (ModuleCat.of R (ULift.{max v w} R))

/-- The comparison sends a direct cochain `c` to the singular cochain whose value on the simplex
`σ` is the value of `c` at `σ`. -/
lemma ι_cochainComplexConstantIso_hom_f_apply (n : ℕ)
    (c : ((constantFunctor X).obj M).cochainComplex.X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ ModuleCat.of R (ULift.{max v w} R)) σ ≫
        ((cochainComplexConstantIso X M).hom.f n c :
          (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max u v w} R)).obj
            (ModuleCat.of R (ULift.{max v w} R))).obj X).X n ⟶ M)).hom ⟨1⟩ =
      cochainComplexEval _ n σ c := by
  -- Restricted to `σ`, the cochain is the value at `σ` of `c` read with values in the morphisms
  -- from `R` into `M`, and evaluating such a morphism at `1` recovers the value of `c`.
  have h := ι_cochainComplexConstantHomIso_hom_f.{u, v, max u w} X M
    (ModuleCat.of R (ULift.{max v w} R)) n
    ((cochainComplexCoefficientMap (constantUliftHomIso X M).inv).f n c) σ
  rw [cochainComplexCoefficientMap_eval] at h
  exact (congrArg (fun φ ↦ φ.hom ⟨1⟩) h).trans
    ((ModuleCat.homULiftSelfLinearEquiv_symm_apply.{u, max v w} M _ ⟨1⟩).trans (one_smul R _))

/-- The inverse comparison sends a singular cochain `f` to the direct cochain whose value at a
simplex `σ` is the value of `f` on `σ`. -/
lemma cochainComplexEval_cochainComplexConstantIso_inv_f (n : ℕ)
    (f : (X.singularCochainComplex (ModuleCat.of R (ULift.{max v w} R)) R M).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval _ n σ ((cochainComplexConstantIso X M).inv.f n f) =
      (Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ ModuleCat.of R (ULift.{max v w} R)) σ ≫
        (f : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max u v w} R)).obj
          (ModuleCat.of R (ULift.{max v w} R))).obj X).X n ⟶ M)).hom ⟨1⟩ := by
  have h := ι_cochainComplexConstantIso_hom_f_apply X M n
    ((cochainComplexConstantIso X M).inv.f n f) σ
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] at h
  exact h.symm

/-- The cohomology of `X` with values in the constant system with fibre `M` is the singular
cohomology `H^*(X; R, M)`. -/
def cohomologyConstantIso (n : ℕ) :
    ((constantFunctor X).obj M).cohomology n ≅
      X.singularCohomology (ModuleCat.of R (ULift.{max v w} R)) R M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainComplexConstantIso X M)

@[simp]
lemma cohomologyConstantIso_hom (n : ℕ) :
    (cohomologyConstantIso X M n).hom =
      HomologicalComplex.homologyMap (cochainComplexConstantIso X M).hom n := (rfl)

@[simp]
lemma cohomologyConstantIso_inv (n : ℕ) :
    (cohomologyConstantIso X M n).inv =
      HomologicalComplex.homologyMap (cochainComplexConstantIso X M).inv n := (rfl)

end Constant

end TauCeti.LocalCoefficientSystem
