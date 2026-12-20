/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic

/-!
# Twisted complexes with coefficients pulled back along the identity

Let `m` be a twisting cocycle over the chain algebra `C_*(Ω_{y₀} Y)` of the Moore loops. Its image
`m.map C_*(Ω id)` under the morphism of chain algebras induced by the identity of `Y` is `m` itself
(`TauCeti.loopChainMap_id`, `TauCeti.TwistingCocycle.map_id`), but only propositionally, so the two
are compared by the Kronecker continuation cocycle between equal cocycles
(`TauCeti.ContinuationCocycle.ofEq`). For a DG local system `𝓕` on `(Y, y₀)`, its continuation
map, followed by the identification of the twisted complex of `m.map C_*(Ω id)` with coefficients
in `𝓕` and that of `m` with coefficients in `id^* 𝓕`
(`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`), is the morphism of twisted
complexes induced by the identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`.

## Main results

In the namespace `TauCeti.ContinuationCocycle`:

* `continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv`: the continuation
  map from `m` to `m.map C_*(Ω id)`, read on `id^* 𝓕`, is induced by `𝓕 ≅ id^* 𝓕`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuationCocycle

variable {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {R : Type*} [CommRing R]
  {P : Type*} [Fintype P] [DecidableEq P] {ind : P → ℤ}

/-- **The continuation map along `C_*(Ω id)` is induced by `𝓕 ≅ id^* 𝓕`.** For a twisting cocycle
`m` over the loop chains and a DG local system `𝓕` on `(Y, y₀)`, the continuation map of the
Kronecker continuation cocycle from `m` to its image under `C_*(Ω id)`, followed by the
identification of the twisted complexes of `m.map C_*(Ω id)` with coefficients in `𝓕` and of `m`
with coefficients in `id^* 𝓕`, is the morphism of twisted complexes of `m` induced by the
identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. -/
theorem continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (m : TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P ind)
    (hm : m = m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    (ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero hm).continuationHom
        𝓕.isDGRightModule ≫
      (m.twistedCochainComplexRestrictScalarsObjIso
        (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀)) 𝓕).inv =
    m.twistedCochainComplexMap 𝓕.isDGRightModule _ ((DGLocalSystem.pullbackId R).inv.app 𝓕) := by
  refine TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f,
    continuationHom_f_apply, ofEq_ν, continuationMap_kronecker, LinearMap.id_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
  funext x
  rw [Function.comp_apply, LinearEquiv.symm_apply_eq,
    DGLocalSystem.restrictScalarsEquiv_pullbackId_inv_app_apply]

end ContinuationCocycle

end TauCeti
