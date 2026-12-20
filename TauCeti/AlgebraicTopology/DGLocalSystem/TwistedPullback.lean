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
# Twisted complexes with coefficients pulled back along the identity and along composites

Let `m` be a twisting cocycle over the chain algebra `C_*(Ω_{y₀} Y)` of the Moore loops. Its image
`m.map C_*(Ω id)` under the morphism of chain algebras induced by the identity of `Y` is `m` itself
(`TauCeti.loopChainMap_id`, `TauCeti.TwistingCocycle.map_id`), but only propositionally, so the two
are compared by the Kronecker continuation cocycle between equal cocycles
(`TauCeti.ContinuationCocycle.ofEq`). For a DG local system `𝓕` on `(Y, y₀)`, its continuation
map, followed by the identification of the twisted complex of `m.map C_*(Ω id)` with coefficients
in `𝓕` and that of `m` with coefficients in `id^* 𝓕`
(`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`), is the morphism of twisted
complexes induced by the identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`.

Likewise, for based maps `g : (Y₀, x₀) → (Y₁, y₁)` and `g' : (Y₁, y₁) → (Y₂, y₂)` and a twisting
cocycle `m` over `C_*(Ω_{x₀} Y₀)`, the images of `m` along `C_*(Ωg)` then `C_*(Ωg')` and along
`C_*(Ω(g' ∘ g))` agree only propositionally (`TauCeti.loopChainMap_comp`). Read through the
identifications of the twisted complexes with restricted coefficients, the Kronecker continuation
cocycle between them is the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackComp`. These are the coherences through which identity and
composition laws of maps built from continuation cocycles and pulled-back coefficients, such as the
cochain pullbacks of DG Morse cohomology, are read.

## Main results

In the namespace `TauCeti.ContinuationCocycle`:

* `continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv`: the continuation
  map from `m` to `m.map C_*(Ω id)`, read on `id^* 𝓕`, is induced by `𝓕 ≅ id^* 𝓕`.
* `continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv_pullbackComp`: the
  continuation map from the image of `m` along `C_*(Ωg)` then `C_*(Ωg')` to its image along
  `C_*(Ω(g' ∘ g))`, read on `(g' ∘ g)^* 𝓕` and then on `g^* g'^* 𝓕`, is the composite of the two
  identifications of restricted coefficients.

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

variable {Y₀ Y₂ : Type*} [TopologicalSpace Y₀] [TopologicalSpace Y₂] {x₀ : Y₀} {y₂ : Y₂}

/-- **The continuation map along `C_*(Ω(g' ∘ g))` is induced by `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕`.** For
based maps `g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, y₂)`, a twisting cocycle `m` over the
loop chains of `(Y₀, x₀)` and a DG local system `𝓕` on `(Y₂, y₂)`, the continuation map of the
Kronecker continuation cocycle from the image of `m` along `C_*(Ωg)` then `C_*(Ωg')` to its image
along `C_*(Ω(g' ∘ g))`, followed by the identification of the twisted complex of the latter with
coefficients in `𝓕` and that of `m` with coefficients in `(g' ∘ g)^* 𝓕`, and by the morphism
induced by the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`,
is the composite of the identifications of restricted coefficients along `C_*(Ωg')` and along
`C_*(Ωg)`. -/
theorem continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv_pullbackComp
    (m : TwistingCocycle (R := R) (A := loopChainAlgebra Y₀ x₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R) P ind)
    (g : C(Y₀, Y)) (hg : g x₀ = y₀) (g' : C(Y, Y₂)) (hg' : g' y₀ = y₂)
    (𝓕 : DGLocalSystem Y₂ y₂ R) :
    (ofEq (loopChain_isDGAlgebra Y₂ y₂ R).map_one_eq_zero
        (by rw [TwistingCocycle.map_map, loopChainMap_comp] :
          (m.map (loopChainMap R g hg)).map (loopChainMap R g' hg') =
            m.map (loopChainMap R (g'.comp g)
              (by rw [ContinuousMap.comp_apply, hg, hg'])))).continuationHom
        𝓕.isDGRightModule ≫
      (m.twistedCochainComplexRestrictScalarsObjIso
        (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg'])) 𝓕).inv ≫
      m.twistedCochainComplexMap _ _ ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕) =
    ((m.map (loopChainMap R g hg)).twistedCochainComplexRestrictScalarsObjIso
        (loopChainMap R g' hg') 𝓕).inv ≫
      (m.twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg)
        ((DGLocalSystem.pullback R g' hg').obj 𝓕)).inv := by
  refine TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f,
    continuationHom_f_apply, ofEq_ν, continuationMap_kronecker, LinearMap.id_apply]
  funext x
  rw [Function.comp_apply]
  -- The identification `pullbackComp` is inverted through the description of its inverse on the
  -- underlying elements.
  set v := (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg)
    ((DGLocalSystem.pullback R g' hg').obj 𝓕)).symm
      ((DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g' hg') 𝓕).symm
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n a).val x))
  have hv : (DGRightModuleCat.restrictScalarsEquiv
      (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg'])) 𝓕).symm
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n a).val x) =
      (DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓕 v := by
    rw [LinearEquiv.symm_apply_eq, DGLocalSystem.restrictScalarsEquiv_pullbackComp_inv_app_apply]
    simp [v]
  rw [hv, ← DGRightModuleCat.comp_apply, Iso.inv_hom_id_app, DGRightModuleCat.id_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f]

end ContinuationCocycle

end TauCeti
