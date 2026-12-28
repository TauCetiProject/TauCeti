/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients

/-!
# Direct limits of continuation systems with restricted coefficients

Let `S` be a continuation system (`TauCeti.ContinuationSystem`) over a DG algebra `A`, and let
`f : A → B` be a morphism of DG algebras. A DG right module `M` over `B` restricts to a module
`f^* M` over `A` (`TauCeti.DGRightModuleCat.restrictScalars`), and the image `S.map f` of the
system is a continuation system over `B`, with the images of its twisting and continuation
cocycles. At each stage, the twisted complex of `m i` with coefficients in `f^* M` is the twisted
complex of `f ∘ m i` with coefficients in `M`
(`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`), and these identifications
commute with the continuation maps
(`TauCeti.ContinuationCocycle.continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_hom`).

So the cohomology functor of `S` with coefficients in `f^* M` is the cohomology functor of `S.map f`
with coefficients in `M` (`TauCeti.ContinuationSystem.homologyFunctorRestrictScalarsIso`),
naturally in `M` (`TauCeti.ContinuationSystem.coefficientHomologyFunctorRestrictScalarsIso`), and
the direct limits agree as functors of the coefficients:

`colim_i H^n(f^* M ⊗ ⟨P i⟩) ≅ colim_i H^n(M ⊗ ⟨P i⟩, f ∘ m i)`

(`TauCeti.ContinuationSystem.directLimitFunctorRestrictScalarsIso`).

Pulled-back DG local systems are restrictions of scalars along the morphisms of loop-chain
algebras induced by maps of spaces (`TauCeti.DGLocalSystem.pullback`). So when `S` is a system of
Floer complexes of Hamiltonians of increasing slopes, whose direct limit is symplectic homology
with DG coefficients, this identifies the direct limit with coefficients in a pulled-back DG local
system `Π^* 𝓕` with the direct limit of the pushed-forward cocycles with coefficients in `𝓕`.
A separate comparison for classical local systems, through the truncation to the group ring, is
`TauCeti.ContinuationSystem.homologyFunctorClassicalIso`.

## Main definitions

* `TauCeti.ContinuationSystem.homologyFunctorRestrictScalarsIso`: the cohomology functor with
  coefficients `f^* M` is that of the image system with coefficients `M`.
* `TauCeti.ContinuationSystem.coefficientHomologyFunctorRestrictScalarsIso`: the same, naturally
  in `M`.
* `TauCeti.ContinuationSystem.directLimitFunctorRestrictScalarsIso`: the direct limits, naturally
  in `M`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, symplectic homology with DG
  coefficients as a direct limit over slopes, and §4.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}

namespace ContinuationSystem

variable {ι : Type w} [Preorder ι] (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 dA hA ι)
  (f : DGAlgHom hA hB)

/-- **The cohomology of a continuation system with restricted coefficients**: for a morphism `f` of
DG algebras and a DG right module `M` over its target, the cohomology functor of `S` with
coefficients in `f^* M` is the cohomology functor of the image system `S.map f` with coefficients
in `M`, through the identifications `twistedCochainComplexRestrictScalarsObjIso` at each stage. -/
noncomputable def homologyFunctorRestrictScalarsIso (M : DGRightModuleCat.{uR, uB, uM} hB)
    (n : ℤ) :
    S.homologyFunctor ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n ≅
      (S.map f).homologyFunctor M.isDGRightModule n :=
  NatIso.ofComponents
    (fun i ↦ (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((S.m i).twistedCochainComplexRestrictScalarsObjIso f M))
    -- The objects of the cohomology functors are the cohomology of the twisted complexes only up
    -- to unfolding, so `rw` cannot rewrite with `homologyMap_comp` here; the composites are matched
    -- by unification instead.
    fun g ↦ ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans (congrArg
      (HomologicalComplex.homologyMap · n)
      (ContinuationCocycle.continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_hom f
        (S.ν (leOfHom g)) M))).trans (HomologicalComplex.homologyMap_comp _ _ n)

@[simp]
theorem homologyFunctorRestrictScalarsIso_hom_app (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (i : ι) :
    (S.homologyFunctorRestrictScalarsIso f M n).hom.app i =
      HomologicalComplex.homologyMap ((S.m i).twistedCochainComplexRestrictScalarsObjIso f M).hom
        n :=
  (rfl)

@[simp]
theorem homologyFunctorRestrictScalarsIso_inv_app (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (i : ι) :
    (S.homologyFunctorRestrictScalarsIso f M n).inv.app i =
      HomologicalComplex.homologyMap ((S.m i).twistedCochainComplexRestrictScalarsObjIso f M).inv
        n :=
  (rfl)

/-- **The cohomology functors with restricted coefficients, naturally in the module**: the
isomorphisms `homologyFunctorRestrictScalarsIso` form a natural isomorphism between the cohomology
functors of `S` as a functor of the restricted coefficients `f^* M` and those of `S.map f` as a
functor of `M`. -/
noncomputable def coefficientHomologyFunctorRestrictScalarsIso (n : ℤ) :
    DGRightModuleCat.restrictScalars.{uR, uA, uB, uM} f ⋙ S.coefficientHomologyFunctor n ≅
      (S.map f).coefficientHomologyFunctor n :=
  NatIso.ofComponents (fun M ↦ S.homologyFunctorRestrictScalarsIso f M n) fun ψ ↦ by
    ext i : 2
    -- Unfolding `Functor.comp_map` inside the composites first would leave them ill-typed up to
    -- reducible unfolding, so the components are taken before the functors are unfolded.
    simp only [NatTrans.comp_app]
    simp only [Functor.comp_map, coefficientHomologyFunctor_map, homologyFunctorMap_app,
      homologyFunctorRestrictScalarsIso_hom_app]
    -- The objects of the cohomology functors are the cohomology of the twisted complexes only up
    -- to unfolding, so the composites are matched by unification rather than by `rw`.
    exact ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans (congrArg
      (HomologicalComplex.homologyMap · n)
      ((S.m i).twistedCochainComplexRestrictScalarsObjIso_hom_naturality f ψ))).trans
      (HomologicalComplex.homologyMap_comp _ _ n)

@[simp]
theorem coefficientHomologyFunctorRestrictScalarsIso_hom_app (n : ℤ)
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    (S.coefficientHomologyFunctorRestrictScalarsIso f n).hom.app M =
      (S.homologyFunctorRestrictScalarsIso f M n).hom :=
  (rfl)

@[simp]
theorem coefficientHomologyFunctorRestrictScalarsIso_inv_app (n : ℤ)
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    (S.coefficientHomologyFunctorRestrictScalarsIso f n).inv.app M =
      (S.homologyFunctorRestrictScalarsIso f M n).inv :=
  (rfl)

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- **The direct limit with restricted coefficients**: the direct limit of `S` with coefficients
in `f^* M` is the direct limit of the image system `S.map f` with coefficients in `M`, naturally
in `M`. -/
noncomputable def directLimitFunctorRestrictScalarsIso (n : ℤ) :
    DGRightModuleCat.restrictScalars.{uR, uA, uB, uM} f ⋙ S.directLimitFunctor n ≅
      (S.map f).directLimitFunctor n :=
  Functor.isoWhiskerRight (S.coefficientHomologyFunctorRestrictScalarsIso f n) colim

@[simp]
theorem directLimitFunctorRestrictScalarsIso_hom_app (n : ℤ)
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    (S.directLimitFunctorRestrictScalarsIso f n).hom.app M =
      colim.map (S.homologyFunctorRestrictScalarsIso f M n).hom :=
  (rfl)

@[simp]
theorem directLimitFunctorRestrictScalarsIso_inv_app (n : ℤ)
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    (S.directLimitFunctorRestrictScalarsIso f n).inv.app M =
      colim.map (S.homologyFunctorRestrictScalarsIso f M n).inv :=
  (rfl)

/-- The isomorphism of direct limits is induced by the identifications at each stage. The colimit
instances are hypotheses: instance search for the colimits of `ModuleCat.{max uP uM} R` gets stuck
on universe constraints, so callers supply them by hand. -/
@[reassoc]
theorem ι_directLimitFunctorRestrictScalarsIso_hom_app (n : ℤ)
    (M : DGRightModuleCat.{uR, uB, uM} hB) (i : ι)
    [HasColimit (S.homologyFunctor ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n)]
    [HasColimit ((S.map f).homologyFunctor M.isDGRightModule n)] :
    colimit.ι (S.homologyFunctor ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n) i ≫
        (S.directLimitFunctorRestrictScalarsIso f n).hom.app M =
      HomologicalComplex.homologyMap ((S.m i).twistedCochainComplexRestrictScalarsObjIso f M).hom
          n ≫
        colimit.ι ((S.map f).homologyFunctor M.isDGRightModule n) i :=
  colimit.ι_map (S.homologyFunctorRestrictScalarsIso f M n).hom i

end ContinuationSystem

end TauCeti
