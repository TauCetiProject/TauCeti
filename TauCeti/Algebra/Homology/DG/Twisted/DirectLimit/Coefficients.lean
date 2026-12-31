/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Truncation
public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Hom
public import TauCeti.Algebra.Homology.DG.Twisted.DirectedUnion
public import TauCeti.Algebra.Homology.DG.Twisted.Functor
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Direct limits along continuation maps as functors of the coefficients

Let `S` be a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`): twisting
cocycles `m i` on finite sets of generators, connected by continuation cocycles which compose up
to homotopy. For a DG right module `M` the cohomology of the twisted complexes `M ⊗ ⟨P i⟩` forms a
functor on `ι` (`TauCeti.ContinuationSystem.homologyFunctor`), and its colimit is the direct limit
of the system, the algebraic shape of symplectic homology with DG coefficients.

This file makes the direct limit a functor of the coefficient module. A morphism `f : M ⟶ N` of DG
right modules, applied to every coefficient, commutes with the continuation maps, so it induces a
natural transformation of the cohomology functors
(`TauCeti.ContinuationSystem.homologyFunctorMap`); this makes the cohomology functors a functor of
the coefficients (`TauCeti.ContinuationSystem.coefficientHomologyFunctor`), and their colimit the
**direct-limit functor** `M ↦ colim_i H^n(M ⊗ ⟨P i⟩)`
(`TauCeti.ContinuationSystem.directLimitFunctor`).

The cohomology of every stage maps to the direct limit, naturally in the coefficients
(`TauCeti.ContinuationSystem.toDirectLimitFunctor`), and the direct limit has its universal property
both at one DG right module (`TauCeti.ContinuationSystem.directLimitFunctorDescApp`) and for natural
maps (`TauCeti.ContinuationSystem.directLimitFunctorDesc`).

A morphism `φ : S ⟶ S'` of continuation systems (`TauCeti.ContinuationSystem.Hom`) induces, for
each DG right module `M`, a map of the direct limits
`colim_i H^n(M ⊗ ⟨P i⟩) ⟶ colim_i H^n(M ⊗ ⟨P' i⟩)`
(`colimMap (TauCeti.ContinuationSystem.Hom.homologyMap φ hM n)`). These maps are natural in the
coefficients, since applying a morphism `f : M ⟶ N` to the coefficients of a twisted complex
commutes with every continuation map
(`TauCeti.ContinuationCocycle.continuationHom_twistedCochainComplexMap`). So `φ` induces natural
transformations of the cohomology functors and of the direct-limit functors
(`TauCeti.ContinuationSystem.Hom.coefficientHomologyNatTrans`,
`TauCeti.ContinuationSystem.Hom.directLimitNatTrans`), functorially in `φ`.

The direct limit commutes with directed unions of coefficient modules. Let `M` be the directed
union of injective morphisms `j k : N k ⟶ M`: every finite set of elements of `M` lies in the image
of one `j k`. The cohomology of the twisted complex of `M` is then the directed union of that of
the `N k` (`TauCeti.TwistingCocycle.exists_homologyMap_twistedCochainComplexMap_eq`,
`TauCeti.TwistingCocycle.exists_homologyMap_twistedCochainComplexMap_eq_zero`). Over a filtered
`ι`, colimits of modules commute with these unions too:

* every element of the direct limit for `M` comes from the direct limit for some `N k`
  (`TauCeti.ContinuationSystem.exists_directLimitFunctor_map_eq`);
* an element of the direct limit for `N k` which vanishes in the direct limit for `M` already
  vanishes in the direct limit for some `N k'` with `k ≤ k'`
  (`TauCeti.ContinuationSystem.exists_directLimitFunctor_map_eq_zero`).

Over a DG algebra concentrated in nonpositive cohomological degrees, such as the chains on Moore
loops, the canonical truncations `τ^{≤ k} M` (`TauCeti.DGRightModuleCat.truncLE`) are such a
directed union, and each has cohomology bounded above, that is, homology bounded below. Hence a
natural transformation between the direct-limit functors of two continuation systems which is an
isomorphism on every DG right module with cohomology bounded above is an isomorphism on every DG
right module (`TauCeti.ContinuationSystem.isIso_app_of_forall_cohomologyGrading_eq_bot`).

Barraud, Damian, Humilière and Oancea prove their Viterbo isomorphism with DG coefficients
(Theorem K) through convergent index spectral sequences for coefficients with homology bounded
below, and pass to arbitrary DG local systems in their Corollary 4.17 through the good truncations,
which have homology bounded below. This file supplies that passage for comparisons whose two sides
are direct-limit functors of continuation systems over the same DG algebra. A comparison whose
sides are not of this form, such as one with the Morse side over the finite approximations `𝓛ʳQ`,
which changes the algebra by restriction of scalars, needs the abstract
`TauCeti.DGRightModuleCat.isIso_app_of_forall_cohomologyGrading_eq_bot` instead, with the
exhaustion conditions proved for that side.

## Main definitions

* `TauCeti.ContinuationSystem.homologyFunctorMap`: the natural transformation of cohomology
  functors induced by a morphism of coefficients.
* `TauCeti.ContinuationSystem.coefficientHomologyFunctor`: the cohomology functors of a
  continuation system as a functor of the coefficients.
* `TauCeti.ContinuationSystem.directLimitFunctor`: the direct limit as a functor of the
  coefficients.
* `TauCeti.ContinuationSystem.toDirectLimitFunctor`: the natural map from the cohomology of a stage
  to the direct limit.
* `TauCeti.ContinuationSystem.directLimitFunctorDescApp`,
  `TauCeti.ContinuationSystem.directLimitFunctorDesc`: the maps out of the direct limit induced by
  compatible maps out of the cohomologies of the stages, at one DG right module and naturally in the
  coefficients.
* `TauCeti.ContinuationSystem.Hom.coefficientHomologyNatTrans`,
  `TauCeti.ContinuationSystem.Hom.directLimitNatTrans`: the maps of cohomology functors and of
  direct limits of a morphism of continuation systems, natural in the coefficients.

## Main results

* `TauCeti.ContinuationSystem.directLimitFunctor_obj_hom_ext`,
  `TauCeti.ContinuationSystem.directLimitFunctor_hom_ext`: maps out of the direct limit are
  determined by the stages.
* `TauCeti.ContinuationSystem.Hom.homologyMap_comp_homologyFunctorMap`: the maps of cohomology
  functors of a morphism of continuation systems commute with morphisms of coefficients.
* `TauCeti.ContinuationSystem.isIso_directLimitFunctor_map`: a quasi-isomorphism of coefficients
  induces an isomorphism of direct limits.
* `TauCeti.ContinuationSystem.exists_directLimitFunctor_map_eq`,
  `TauCeti.ContinuationSystem.exists_directLimitFunctor_map_eq_zero`: the direct limit along a
  continuation system over a filtered preorder of a directed union of coefficient modules is the
  directed union of the direct limits for the pieces.
* `TauCeti.ContinuationSystem.isIso_app_of_forall_cohomologyGrading_eq_bot`: a natural
  transformation between the direct-limit functors of two continuation systems extends from
  coefficients with cohomology bounded above to arbitrary coefficients.
* `TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_forall_cohomologyGrading_eq_bot`:
  the same for the maps of direct limits induced by a morphism of continuation systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem K and Corollary 4.17.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w w' uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

/-! ### The direct limit as a functor of the coefficients -/

namespace ContinuationSystem

variable {ι : Type w} [Preorder ι] (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι)

/-- **The maps of cohomology functors induced by the coefficients.** A morphism `f : M ⟶ N` of DG
right modules, applied to every coefficient of the twisted complexes of a continuation system,
commutes with the continuation maps, so it is a natural transformation between the cohomology
functors with coefficients in `M` and in `N`. -/
noncomputable def homologyFunctorMap {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N) (n : ℤ) :
    S.homologyFunctor M.isDGRightModule n ⟶ S.homologyFunctor N.isDGRightModule n where
  app i := HomologicalComplex.homologyMap (((S.m i).twistedCochainComplexFunctor h).map f) n
  -- The objects of the cohomology functors are the cohomology of the twisted complexes only up to
  -- unfolding, so `rw` and `simp` cannot rewrite with `homologyMap_comp` here; the composites are
  -- matched by unification instead.
  naturality _ _ g :=
    ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans (congrArg
      (HomologicalComplex.homologyMap · n)
      (ContinuationCocycle.continuationHom_twistedCochainComplexMap M.isDGRightModule
        N.isDGRightModule (S.ν (leOfHom g)) f))).trans (HomologicalComplex.homologyMap_comp _ _ n)

@[simp]
theorem homologyFunctorMap_app {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N) (n : ℤ)
    (i : ι) :
    (S.homologyFunctorMap f n).app i =
      HomologicalComplex.homologyMap (((S.m i).twistedCochainComplexFunctor h).map f) n :=
  (rfl)

@[simp]
theorem homologyFunctorMap_id (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    S.homologyFunctorMap (𝟙 M) n = 𝟙 _ := by
  ext i : 2
  simp only [homologyFunctorMap_app, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id, NatTrans.id_app]
  rfl

@[simp]
theorem homologyFunctorMap_comp {M N L : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N)
    (g : N ⟶ L) (n : ℤ) :
    S.homologyFunctorMap (f ≫ g) n = S.homologyFunctorMap f n ≫ S.homologyFunctorMap g n := by
  ext i : 2
  simp only [homologyFunctorMap_app, CategoryTheory.Functor.map_comp,
    HomologicalComplex.homologyMap_comp, NatTrans.comp_app]
  rfl

/-- **The cohomology functors of a continuation system as a functor of the coefficients**:
`M ↦ (i ↦ H^n(M ⊗ ⟨P i⟩))`. The body is exposed: its objects are the cohomology functors, which the
statements about its maps need to unfold. -/
@[expose]
noncomputable def coefficientHomologyFunctor (n : ℤ) :
    DGRightModuleCat.{uR, uA, uM} h ⥤ ι ⥤ ModuleCat.{max uP uM} R where
  obj M := S.homologyFunctor M.isDGRightModule n
  map f := S.homologyFunctorMap f n
  map_id M := S.homologyFunctorMap_id M n
  map_comp f g := S.homologyFunctorMap_comp f g n

@[simp]
theorem coefficientHomologyFunctor_obj (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (S.coefficientHomologyFunctor n).obj M = S.homologyFunctor M.isDGRightModule n :=
  (rfl)

@[simp]
theorem coefficientHomologyFunctor_map (n : ℤ) {M N : DGRightModuleCat.{uR, uA, uM} h}
    (f : M ⟶ N) : (S.coefficientHomologyFunctor n).map f = S.homologyFunctorMap f n :=
  (rfl)

/-- A quasi-isomorphism of coefficients induces an isomorphism of cohomology functors. -/
theorem isIso_homologyFunctorMap {M N : DGRightModuleCat.{uR, uA, uM} h} {f : M ⟶ N}
    (hf : DGRightModuleCat.IsQuasiIso f) (n : ℤ) : IsIso (S.homologyFunctorMap f n) := by
  have (i : ι) : IsIso ((S.homologyFunctorMap f n).app i) := by
    have : QuasiIso (((S.m i).twistedCochainComplexFunctor h).map f) := by
      rw [TwistingCocycle.twistedCochainComplexFunctor_map]
      exact (S.m i).quasiIso_twistedCochainComplexMap M.isDGRightModule N.isDGRightModule hf
    rw [homologyFunctorMap_app]
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  exact NatIso.isIso_of_isIso_app _

/-- The map in cohomology of the natural transformation of the continuation cocycle from `i` to `j`,
at a DG right module, is the map of the cohomology functor. -/
theorem homologyMap_continuationNatTrans_app (n : ℤ) {i j : ι} (hij : i ≤ j)
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    HomologicalComplex.homologyMap (((S.ν hij).continuationNatTrans h).app M) n =
      (S.homologyFunctor M.isDGRightModule n).map (homOfLE hij) := by
  rw [ContinuationCocycle.continuationNatTrans_app, homologyFunctor_map]
  -- Both sides are the map in cohomology of the continuation map; they differ only in how the
  -- twisted complexes are written (`twistedCochainComplexFunctor_obj`).
  rfl

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- **The direct limit of a continuation system as a functor of the coefficients**:
`M ↦ colim_i H^n(M ⊗ ⟨P i⟩)`, the colimit of the cohomology functor with coefficients in `M`. The
body is exposed: its objects are colimits, which the statements about its maps need to unfold. -/
@[expose]
noncomputable def directLimitFunctor (n : ℤ) :
    DGRightModuleCat.{uR, uA, uM} h ⥤ ModuleCat.{max uP uM} R :=
  S.coefficientHomologyFunctor n ⋙ colim

@[simp]
theorem directLimitFunctor_obj (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (S.directLimitFunctor n).obj M = colim.obj (S.homologyFunctor M.isDGRightModule n) :=
  (rfl)

@[simp]
theorem directLimitFunctor_map (n : ℤ) {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N) :
    (S.directLimitFunctor n).map f = colim.map (S.homologyFunctorMap f n) :=
  (rfl)

/-- **Quasi-isomorphism invariance of the direct limit**: a quasi-isomorphism of coefficients
induces an isomorphism of the direct limits. -/
theorem isIso_directLimitFunctor_map {M N : DGRightModuleCat.{uR, uA, uM} h} {f : M ⟶ N}
    (hf : DGRightModuleCat.IsQuasiIso f) (n : ℤ) : IsIso ((S.directLimitFunctor n).map f) := by
  have := S.isIso_homologyFunctorMap hf n
  rw [directLimitFunctor_map]
  exact Functor.map_isIso _ _

/-- The direct limit of a morphism of coefficients is induced by the maps of cohomology at each
stage: Mathlib's `colimit.ι_map`, read through `directLimitFunctor`. The colimit instances are
hypotheses: instance search for the colimits of `ModuleCat.{max uP uM} R` gets stuck on universe
constraints, so callers supply them by hand. -/
@[reassoc]
theorem ι_directLimitFunctor_map (n : ℤ) {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N)
    (i : ι) [HasColimit ((S.coefficientHomologyFunctor n).obj M)]
    [HasColimit ((S.coefficientHomologyFunctor n).obj N)] :
    colimit.ι ((S.coefficientHomologyFunctor n).obj M) i ≫ (S.directLimitFunctor n).map f =
      (S.homologyFunctorMap f n).app i ≫ colimit.ι ((S.coefficientHomologyFunctor n).obj N) i :=
  colimit.ι_map (S.homologyFunctorMap f n) i

/-- The direct limit of a morphism of coefficients is induced by the maps of cohomology at each
stage, on elements: Mathlib's `colimit.ι_map_apply`, read through `directLimitFunctor`. The colimit
instances are hypotheses: instance search for the colimits of `ModuleCat.{max uP uM} R` gets stuck
on universe constraints, so callers supply them by hand. -/
theorem directLimitFunctor_map_ι_apply (n : ℤ) {M N : DGRightModuleCat.{uR, uA, uM} h}
    (f : M ⟶ N) (i : ι) [HasColimit ((S.coefficientHomologyFunctor n).obj M)]
    [HasColimit ((S.coefficientHomologyFunctor n).obj N)]
    (y : ((S.coefficientHomologyFunctor n).obj M).obj i) :
    (S.directLimitFunctor n).map f (colimit.ι ((S.coefficientHomologyFunctor n).obj M) i y) =
      colimit.ι ((S.coefficientHomologyFunctor n).obj N) i
        (((S.coefficientHomologyFunctor n).map f).app i y) :=
  ConcreteCategory.congr_hom (S.ι_directLimitFunctor_map n f i) y

/-! ### The universal property of the direct limit -/

section UniversalProperty

variable (n : ℤ)

/-- The cohomology functor with coefficients in a DG right module has a colimit. This is an instance
of its own, as instance search for the colimits of `ModuleCat.{max uP uM} R` gets stuck on universe
constraints. -/
instance hasColimit_homologyFunctor (M : DGRightModuleCat.{uR, uA, uM} h) :
    HasColimit (S.homologyFunctor M.isDGRightModule n) :=
  HasColimitsOfShape.has_colimit _

/-- **The map from a stage to the direct limit**: the map from the cohomology of the twisted complex
of the cocycle `S.m i` to the direct limit of the continuation system, natural in the
coefficients. -/
noncomputable def toDirectLimitFunctor (i : ι) :
    (S.m i).twistedCochainComplexFunctor.{uR, uA, uM} h ⋙ HomologicalComplex.homologyFunctor _ _ n ⟶
      S.directLimitFunctor n where
  app M := colimit.ι (S.homologyFunctor M.isDGRightModule n) i
  naturality _ _ f := (colimit.ι_map (S.homologyFunctorMap f n) i).symm

/-- The map from a stage to the direct limit at a DG right module is the inclusion into the
colimit. -/
theorem toDirectLimitFunctor_app (i : ι) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (S.toDirectLimitFunctor n i).app M = colimit.ι (S.homologyFunctor M.isDGRightModule n) i :=
  (rfl)

/-- The maps to the direct limit at a DG right module are compatible with the maps of the cohomology
functor. -/
@[reassoc]
theorem homologyFunctor_map_comp_toDirectLimitFunctor_app {i j : ι} (g : i ⟶ j)
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    (S.homologyFunctor M.isDGRightModule n).map g ≫ (S.toDirectLimitFunctor n j).app M =
      (S.toDirectLimitFunctor n i).app M :=
  colimit.w (S.homologyFunctor M.isDGRightModule n) g

/-- The maps to the direct limit are compatible with the continuation maps. -/
@[reassoc (attr := simp)]
theorem whiskerRight_continuationNatTrans_comp_toDirectLimitFunctor {i j : ι} (hij : i ≤ j) :
    Functor.whiskerRight ((S.ν hij).continuationNatTrans.{uR, uA, uM} h)
        (HomologicalComplex.homologyFunctor _ _ n) ≫ S.toDirectLimitFunctor n j =
      S.toDirectLimitFunctor n i :=
  NatTrans.ext <| funext fun M ↦
    (eq_whisker (S.homologyMap_continuationNatTrans_app n hij M) _).trans
      (S.homologyFunctor_map_comp_toDirectLimitFunctor_app n (homOfLE hij) M)

section App

variable {S n} {M : DGRightModuleCat.{uR, uA, uM} h} {N : ModuleCat.{max uP uM} R}

/-- **The universal property of the direct limit at a DG right module** `M`: maps out of the
cohomologies of the twisted complexes with coefficients in `M`, compatible with the continuation
maps, induce a map out of the direct limit at `M`. -/
noncomputable def directLimitFunctorDescApp
    (f : ∀ i, (((S.m i).twistedCochainComplexFunctor h).obj M).homology n ⟶ N)
    (hf : ∀ ⦃i j⦄ (hij : i ≤ j), HomologicalComplex.homologyMap
      (((S.ν hij).continuationNatTrans h).app M) n ≫ f j = f i) :
    (S.directLimitFunctor n).obj M ⟶ N :=
  colimit.desc (S.homologyFunctor M.isDGRightModule n)
    { pt := N
      ι :=
        { app := f
          naturality := fun _ _ g ↦
            -- The maps of the cohomology functor are those of the continuation maps, with the
            -- twisted complexes written as in `twistedCochainComplexFunctor_obj`.
            (eq_whisker (S.homologyMap_continuationNatTrans_app n (leOfHom g) M).symm _).trans
              ((hf (leOfHom g)).trans (Category.comp_id _).symm) } }

/-- The map induced by compatible maps at a DG right module restricts to each of them. -/
@[reassoc (attr := simp)]
theorem toDirectLimitFunctor_app_descApp
    (f : ∀ i, (((S.m i).twistedCochainComplexFunctor h).obj M).homology n ⟶ N)
    (hf : ∀ ⦃i j⦄ (hij : i ≤ j), HomologicalComplex.homologyMap
      (((S.ν hij).continuationNatTrans h).app M) n ≫ f j = f i) (i : ι) :
    (S.toDirectLimitFunctor n i).app M ≫ directLimitFunctorDescApp f hf = f i :=
  colimit.ι_desc (F := S.homologyFunctor M.isDGRightModule n) _ i

/-- Maps out of the direct limit at a DG right module are determined by the stages. -/
theorem directLimitFunctor_obj_hom_ext {g g' : (S.directLimitFunctor n).obj M ⟶ N}
    (H : ∀ i, (S.toDirectLimitFunctor n i).app M ≫ g = (S.toDirectLimitFunctor n i).app M ≫ g') :
    g = g' :=
  colimit.hom_ext (F := S.homologyFunctor M.isDGRightModule n) H

end App

section Natural

variable {S n} {G : DGRightModuleCat.{uR, uA, uM} h ⥤ ModuleCat.{max uP uM} R}

/-- **The universal property of the direct limit of a continuation system**: natural maps out of the
cohomologies of the twisted complexes, compatible with the continuation maps, induce a natural map
out of the direct limit. -/
noncomputable def directLimitFunctorDesc
    (f : ∀ i, (S.m i).twistedCochainComplexFunctor.{uR, uA, uM} h ⋙
      HomologicalComplex.homologyFunctor _ _ n ⟶ G)
    (hf : ∀ ⦃i j⦄ (hij : i ≤ j), Functor.whiskerRight ((S.ν hij).continuationNatTrans h)
      (HomologicalComplex.homologyFunctor _ _ n) ≫ f j = f i) :
    S.directLimitFunctor n ⟶ G where
  app M := directLimitFunctorDescApp (fun i ↦ (f i).app M) fun _ _ hij ↦
    NatTrans.congr_app (hf hij) M
  naturality M N u := directLimitFunctor_obj_hom_ext fun i ↦ by
    rw [← (S.toDirectLimitFunctor n i).naturality_assoc, toDirectLimitFunctor_app_descApp,
      toDirectLimitFunctor_app_descApp_assoc]
    exact (f i).naturality u

/-- The natural map induced by compatible natural maps restricts to each of them. -/
@[reassoc (attr := simp)]
theorem toDirectLimitFunctor_desc
    (f : ∀ i, (S.m i).twistedCochainComplexFunctor.{uR, uA, uM} h ⋙
      HomologicalComplex.homologyFunctor _ _ n ⟶ G)
    (hf : ∀ ⦃i j⦄ (hij : i ≤ j), Functor.whiskerRight ((S.ν hij).continuationNatTrans h)
      (HomologicalComplex.homologyFunctor _ _ n) ≫ f j = f i) (i : ι) :
    S.toDirectLimitFunctor n i ≫ directLimitFunctorDesc f hf = f i :=
  NatTrans.ext <| funext fun M ↦
    toDirectLimitFunctor_app_descApp _ (fun _ _ hij ↦ NatTrans.congr_app (hf hij) M) i

/-- Natural maps out of the direct limit of a continuation system are determined by the stages. -/
theorem directLimitFunctor_hom_ext {g g' : S.directLimitFunctor n ⟶ G}
    (H : ∀ i, S.toDirectLimitFunctor n i ≫ g = S.toDirectLimitFunctor n i ≫ g') : g = g' :=
  NatTrans.ext <| funext fun M ↦
    directLimitFunctor_obj_hom_ext fun i ↦ NatTrans.congr_app (H i) M

end Natural

end UniversalProperty

/-! ### Directed unions of coefficients -/

section DirectedUnion

variable [PreservesColimitsOfShape ι (forget (ModuleCat.{max uP uM} R))]
  {κ : Type*} {M : DGRightModuleCat.{uR, uA, uM} h} {N : κ → DGRightModuleCat.{uR, uA, uM} h}
  {j : ∀ k, N k ⟶ M} (hj : ∀ k, Function.Injective (j k))
  (hN : ∀ s : Finset M, ∃ k, ∀ x ∈ s, x ∈ Set.range (j k))

include hj hN in
/-- **Every element of the direct limit for a directed union comes from a piece.** Let `M` be the
directed union of injective morphisms `j k : N k ⟶ M` of DG right modules. Then every element of
the direct limit `colim_i H^n(M ⊗ ⟨P i⟩)` is the image of an element of the direct limit for some
`N k`. -/
theorem exists_directLimitFunctor_map_eq (n : ℤ) (x : (S.directLimitFunctor n).obj M) :
    ∃ k, ∃ y : (S.directLimitFunctor n).obj (N k), (S.directLimitFunctor n).map (j k) y = x := by
  -- Instance search for the colimits of `ModuleCat.{max uP uM} R` gets stuck on universe
  -- constraints, so the instances are supplied by hand.
  have (L : DGRightModuleCat.{uR, uA, uM} h) :
      HasColimit ((S.coefficientHomologyFunctor n).obj L) := HasColimitsOfShape.has_colimit _
  have : PreservesColimit ((S.coefficientHomologyFunctor n).obj M) (forget _) :=
    PreservesColimitsOfShape.preservesColimit
  obtain ⟨i, z, rfl⟩ := Concrete.colimit_exists_rep ((S.coefficientHomologyFunctor n).obj M) x
  obtain ⟨k, y, rfl⟩ := (S.m i).exists_homologyMap_twistedCochainComplexMap_eq hj hN n z
  exact ⟨k, colimit.ι ((S.coefficientHomologyFunctor n).obj (N k)) i y,
    S.directLimitFunctor_map_ι_apply n (j k) i y⟩

include hj hN in
/-- **An element of the direct limit for a piece which dies in a directed union dies in a later
piece.** Let `M` be the directed union of injective morphisms `j k : N k ⟶ M` of DG right
modules, indexed by a directed preorder and compatible with morphisms `t : N k ⟶ N k'` for
`k ≤ k'`, and let the continuation system be indexed by a filtered preorder. If an element of the
direct limit for `N k` maps to zero in the direct limit for `M`, then it maps to zero in the direct
limit for some `N k'` with `k ≤ k'`: it vanishes in the cohomology of some stage `i'` of the
system, and there in the cohomology of some `N k' ⊗ ⟨P i'⟩`. -/
theorem exists_directLimitFunctor_map_eq_zero [IsFiltered ι] [Preorder κ] [IsDirectedOrder κ]
    (t : ∀ ⦃k k'⦄, k ≤ k' → (N k ⟶ N k')) (ht : ∀ ⦃k k'⦄ (hkk' : k ≤ k'), t hkk' ≫ j k' = j k)
    {n : ℤ} {k : κ} (y : (S.directLimitFunctor n).obj (N k))
    (hy : (S.directLimitFunctor n).map (j k) y = 0) :
    ∃ k', ∃ hkk' : k ≤ k', (S.directLimitFunctor n).map (t hkk') y = 0 := by
  -- Instance search for the colimits of `ModuleCat.{max uP uM} R` gets stuck on universe
  -- constraints, so the instances are supplied by hand.
  have (L : DGRightModuleCat.{uR, uA, uM} h) :
      HasColimit ((S.coefficientHomologyFunctor n).obj L) := HasColimitsOfShape.has_colimit _
  have : PreservesColimit ((S.coefficientHomologyFunctor n).obj M) (forget _) :=
    PreservesColimitsOfShape.preservesColimit
  have : PreservesColimit ((S.coefficientHomologyFunctor n).obj (N k)) (forget _) :=
    PreservesColimitsOfShape.preservesColimit
  obtain ⟨i, z, rfl⟩ := Concrete.colimit_exists_rep ((S.coefficientHomologyFunctor n).obj (N k)) y
  rw [S.directLimitFunctor_map_ι_apply] at hy
  have hy' : colimit.ι ((S.coefficientHomologyFunctor n).obj M) i
      (((S.coefficientHomologyFunctor n).map (j k)).app i z) =
        colimit.ι ((S.coefficientHomologyFunctor n).obj M) i 0 :=
    hy.trans (map_zero _).symm
  obtain ⟨i', g, g', hg⟩ := (Concrete.colimit_rep_eq_iff_exists _ _ _).1 hy'
  -- The image of `z` at the stage `i'` already dies in the cohomology with coefficients in `M`.
  rw [map_zero, ← NatTrans.naturality_apply] at hg
  obtain ⟨k', hkk', hk'⟩ := (S.m i').exists_homologyMap_twistedCochainComplexMap_eq_zero hj hN t ht
    (((S.coefficientHomologyFunctor n).obj (N k)).map g z) hg
  refine ⟨k', hkk', ?_⟩
  rw [S.directLimitFunctor_map_ι_apply, ← colimit.w_apply _ g, ← NatTrans.naturality_apply]
  exact (congrArg _ hk').trans (map_zero _)

end DirectedUnion

/-! ### Extension from bounded coefficients -/

section Truncation

variable [PreservesColimitsOfShape ι (forget (ModuleCat.{max uP uM} R))]
  (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

include h𝒜 in
/-- Every element of the direct limit for a DG right module over a nonpositively graded DG algebra
comes from the direct limit for one of its canonical truncations. -/
theorem exists_directLimitFunctor_map_ιTruncLE_eq (n : ℤ) {M : DGRightModuleCat.{uR, uA, uM} h}
    (x : (S.directLimitFunctor n).obj M) :
    ∃ k, ∃ y : (S.directLimitFunctor n).obj (M.truncLE h𝒜 k),
      (S.directLimitFunctor n).map (M.ιTruncLE h𝒜 k) y = x :=
  S.exists_directLimitFunctor_map_eq (fun k ↦ M.ιTruncLE_injective k)
    (M.exists_forall_mem_range_ιTruncLE (h𝒜 := h𝒜)) n x

include h𝒜 in
/-- An element of the direct limit for a canonical truncation `τ^{≤ k} M` of a DG right module
over a nonpositively graded DG algebra which vanishes in the direct limit for `M` already vanishes
in the direct limit for some `τ^{≤ k'} M` with `k ≤ k'`. -/
theorem exists_directLimitFunctor_map_truncLEInclusion_eq_zero [IsFiltered ι] {n : ℤ}
    {M : DGRightModuleCat.{uR, uA, uM} h} {k : ℤ}
    (y : (S.directLimitFunctor n).obj (M.truncLE h𝒜 k))
    (hy : (S.directLimitFunctor n).map (M.ιTruncLE h𝒜 k) y = 0) :
    ∃ k', ∃ hkk' : k ≤ k', (S.directLimitFunctor n).map (M.truncLEInclusion h𝒜 hkk') y = 0 :=
  S.exists_directLimitFunctor_map_eq_zero (fun k ↦ M.ιTruncLE_injective k)
    (M.exists_forall_mem_range_ιTruncLE (h𝒜 := h𝒜))
    (fun _ _ hkk' ↦ M.truncLEInclusion h𝒜 hkk') (fun _ _ hkk' ↦ M.truncLEInclusion_ιTruncLE hkk')
    y hy

include h𝒜 in
/-- **Comparisons of direct limits extend from bounded-below to arbitrary coefficients.** Over a DG
algebra concentrated in nonpositive cohomological degrees, let `S` and `S'` be continuation systems,
`S'` over a filtered preorder, and let `α` be a natural transformation between their direct-limit
functors in degrees `n` and `n'`. If `α` is an isomorphism on every DG right module whose
cohomology vanishes above some degree, then it is an isomorphism on every DG right module.

This is the passage from DG local systems with homology bounded below to all DG local systems in
Corollary 4.17 of Barraud, Damian, Humilière and Oancea, for comparisons both of whose sides are
direct-limit functors of continuation systems over `𝒜`. It does not apply to sides of another
form, such as the Morse side over the finite approximations `𝓛ʳQ`; for those, use
`TauCeti.DGRightModuleCat.isIso_app_of_forall_cohomologyGrading_eq_bot` directly. -/
theorem isIso_app_of_forall_cohomologyGrading_eq_bot {ι' : Type w'} [Preorder ι']
    [IsFiltered ι'] (S' : ContinuationSystem.{w', uR, uA, uP} 𝒜 d h ι')
    [HasColimitsOfShape ι' (ModuleCat.{max uP uM} R)]
    [PreservesColimitsOfShape ι' (forget (ModuleCat.{max uP uM} R))] {n n' : ℤ}
    (α : S.directLimitFunctor.{w, uR, uA, uM} n ⟶ S'.directLimitFunctor n')
    (hα : ∀ N : DGRightModuleCat.{uR, uA, uM} h,
      (∃ k, ∀ p, k < p → N.isDGRightModule.cohomologyGrading p = ⊥) → IsIso (α.app N))
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    IsIso (α.app M) :=
  DGRightModuleCat.isIso_app_of_forall_cohomologyGrading_eq_bot α hα
    (S.exists_directLimitFunctor_map_ιTruncLE_eq h𝒜 n)
    (S'.exists_directLimitFunctor_map_ιTruncLE_eq h𝒜 n')
    fun _ ↦ S'.exists_directLimitFunctor_map_truncLEInclusion_eq_zero h𝒜

end Truncation

end ContinuationSystem

/-! ### Naturality of morphisms of continuation systems in the coefficients -/

namespace ContinuationSystem.Hom

variable {ι : Type w} [Preorder ι] {S S' S'' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}
  (φ : S ⟶ S')

/-- **The maps induced by a morphism of continuation systems are natural in the coefficients**: for
a morphism `f : M ⟶ N` of DG right modules, the maps of cohomology functors induced by `φ` with
coefficients in `M` and in `N` commute with the maps induced by `f`. -/
@[reassoc]
theorem homologyMap_comp_homologyFunctorMap {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N)
    (n : ℤ) :
    homologyMap φ M.isDGRightModule n ≫ S'.homologyFunctorMap f n =
      S.homologyFunctorMap f n ≫ homologyMap φ N.isDGRightModule n := by
  ext i : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, homologyMap_app, homologyMap_app,
    homologyFunctorMap_app, homologyFunctorMap_app]
  -- The objects of the cohomology functors are the cohomology of the twisted complexes only up to
  -- unfolding, so `rw` cannot rewrite with `homologyMap_comp` here; the composites are matched by
  -- unification instead.
  exact ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans (congrArg
    (HomologicalComplex.homologyMap · n)
    (ContinuationCocycle.continuationHom_twistedCochainComplexMap M.isDGRightModule
      N.isDGRightModule (φ.σ i) f))).trans (HomologicalComplex.homologyMap_comp _ _ n)

/-- **The maps of cohomology functors of a morphism of continuation systems, as a natural
transformation of functors of the coefficients**: at a DG right module `M`, the natural
transformation `homologyMap φ` from `i ↦ H^n(M ⊗ ⟨P i⟩)` to `i ↦ H^n(M ⊗ ⟨P' i⟩)`. -/
noncomputable def coefficientHomologyNatTrans (n : ℤ) :
    S.coefficientHomologyFunctor.{w, uR, uA, uM} n ⟶ S'.coefficientHomologyFunctor n where
  app M := homologyMap φ M.isDGRightModule n
  naturality _ _ f := (φ.homologyMap_comp_homologyFunctorMap f n).symm

@[simp]
theorem coefficientHomologyNatTrans_app (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (φ.coefficientHomologyNatTrans n).app M = homologyMap φ M.isDGRightModule n :=
  (rfl)

/-- The identity morphism of a continuation system induces the identity natural transformation. -/
@[simp]
theorem coefficientHomologyNatTrans_id (n : ℤ) :
    coefficientHomologyNatTrans.{w, uR, uA, uM} (𝟙 S) n = 𝟙 _ := by
  ext M : 2
  -- `S.coefficientHomologyFunctor n` sends `M` to `S.homologyFunctor M.isDGRightModule n` by
  -- definition (`coefficientHomologyFunctor_obj`), so `homologyMap_id` is the component at `M`.
  exact homologyMap_id M.isDGRightModule n

/-- A composite of morphisms of continuation systems induces the composite natural
transformation. -/
@[simp, reassoc]
theorem coefficientHomologyNatTrans_comp (ψ : S' ⟶ S'') (n : ℤ) :
    coefficientHomologyNatTrans.{w, uR, uA, uM} (φ ≫ ψ) n =
      φ.coefficientHomologyNatTrans n ≫ ψ.coefficientHomologyNatTrans n := by
  ext M : 2
  -- As in `coefficientHomologyNatTrans_id`, `homologyMap_comp` is the component at `M`.
  exact homologyMap_comp φ ψ M.isDGRightModule n

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

/-- **The maps of direct limits of a morphism of continuation systems, as a natural transformation
of functors of the coefficients**: at a DG right module `M`, the map
`colim_i H^n(M ⊗ ⟨P i⟩) ⟶ colim_i H^n(M ⊗ ⟨P' i⟩)` induced by `φ`. -/
noncomputable def directLimitNatTrans (n : ℤ) :
    S.directLimitFunctor.{w, uR, uA, uM} n ⟶ S'.directLimitFunctor n :=
  Functor.whiskerRight (φ.coefficientHomologyNatTrans n) colim

@[simp]
theorem directLimitNatTrans_app (n : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (φ.directLimitNatTrans n).app M = colimMap (homologyMap φ M.isDGRightModule n) :=
  (rfl)

/-- The identity morphism of a continuation system induces the identity of direct-limit
functors. -/
@[simp]
theorem directLimitNatTrans_id (n : ℤ) :
    directLimitNatTrans.{w, uR, uA, uM} (𝟙 S) n = 𝟙 _ := by
  rw [directLimitNatTrans, coefficientHomologyNatTrans_id, Functor.whiskerRight_id']
  -- `S.directLimitFunctor n` is `S.coefficientHomologyFunctor n ⋙ colim` by definition.
  rfl

/-- A composite of morphisms of continuation systems induces the composite of the natural
transformations of direct-limit functors. -/
@[simp, reassoc]
theorem directLimitNatTrans_comp (ψ : S' ⟶ S'') (n : ℤ) :
    directLimitNatTrans.{w, uR, uA, uM} (φ ≫ ψ) n =
      φ.directLimitNatTrans n ≫ ψ.directLimitNatTrans n := by
  rw [directLimitNatTrans, coefficientHomologyNatTrans_comp, Functor.whiskerRight_comp]
  rfl

/-- **The maps of direct limits of a morphism of continuation systems extend from bounded-below to
arbitrary coefficients.** Over a filtered preorder and a DG algebra concentrated in nonpositive
cohomological degrees, if `φ : S ⟶ S'` induces an isomorphism of the direct limits of cohomology
for every DG right module whose cohomology vanishes above some degree, then it does so for every DG
right module. -/
theorem isIso_colimMap_homologyMap_of_forall_cohomologyGrading_eq_bot [IsFiltered ι]
    [PreservesColimitsOfShape ι (forget (ModuleCat.{max uP uM} R))]
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) {n : ℤ}
    (hφ : ∀ N : DGRightModuleCat.{uR, uA, uM} h,
      (∃ k, ∀ p, k < p → N.isDGRightModule.cohomologyGrading p = ⊥) →
        IsIso (colimMap (homologyMap φ N.isDGRightModule n)))
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    IsIso (colimMap (homologyMap φ M.isDGRightModule n)) :=
  S.isIso_app_of_forall_cohomologyGrading_eq_bot h𝒜 S' (φ.directLimitNatTrans n) hφ M

end Colimit

end ContinuationSystem.Hom

end TauCeti
