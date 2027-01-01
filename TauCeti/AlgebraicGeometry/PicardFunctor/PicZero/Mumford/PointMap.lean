/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.PointMap
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.BaseChange

/-!
# The line-bundle class of the Mumford map to `Pic⁰`

Let `L` be a line bundle with trivial cube class on a monoid scheme `G` over `S`. The class on
`G ×_S G` of the Mumford map `φ_L` to `Pic⁰`, in the sense of
`TauCeti.GroupScheme.pointMapClass`, is the Mumford class `m^*L ⊗ p₁^*L⁻¹ ⊗ p₂^*L⁻¹` of `L`,
normalized along the unit section. Since maps to `Pic⁰` are determined by their classes, this
characterizes `φ_L` and shows that its formation commutes with base change.

## Main results

* `TauCeti.GroupScheme.pointMapClass_mumfordPicardZeroMap`: the class of `φ_L`.
* `TauCeti.GroupScheme.comp_ι_eq_mumfordPicardMap_iff`: a map `φ` from the points of `G` to `Pic⁰`
  is the Mumford family of `L` exactly when its class is the Mumford class of `L`.
* `TauCeti.GroupScheme.baseChangePointMap_mumfordPicardZeroMap`: the base change of `φ_L` along
  `g : S' ⟶ S` is the Mumford map of the pullback of `L` to `S' ×_S G`.

## References

* D. Mumford, *Abelian Varieties*, §8 and §13.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- The class on `G ×_S G` of the Mumford map `φ_L` is the normalized Mumford class of `L`. -/
@[simp]
theorem pointMapClass_mumfordPicardZeroMap {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    pointMapClass (mumfordPicardZeroMap hc) = mumfordClass G (LineBundleClass.mk L) := by
  rw [pointMapClass_def, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    toLineBundleClass_mumfordPicardMap_app_eq_pullback]
  simp only [id_whiskerRight, Over.id_left, LineBundleClass.pullback_id]

/-- A map from the points of `G` to `Pic⁰` is the Mumford family of `L` exactly when its class on
`G ×_S G` is the normalized Mumford class of `L`. -/
theorem comp_ι_eq_mumfordPicardMap_iff
    {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}
    {L : InvertibleSheaf G.left} :
    φ ≫ Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat) =
        mumfordPicardMap L ↔
      pointMapClass φ = mumfordClass G (LineBundleClass.mk L) := by
  have h : RigidifiedLineBundleClass.toLineBundleClass
      ((mumfordPicardMap L).app (op G) ⟨𝟙 G⟩) = mumfordClass G (LineBundleClass.mk L) := by
    rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, id_whiskerRight, Over.id_left,
      LineBundleClass.pullback_id]
  have hφ : (φ ≫ Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat)).app
      (op G) ⟨𝟙 G⟩ = (rigidifiedPicardZeroFunctorι G).app (op G) (φ.app (op G) ⟨𝟙 G⟩) := by
    simp
  rw [← uliftYonedaEquiv.injective.eq_iff, uliftYonedaEquiv_apply, uliftYonedaEquiv_apply, hφ,
    pointMapClass_def, ← h]
  -- The value of the rigidified Picard functor unfolds to rigidified classes only at default
  -- transparency, so injectivity is applied as a term.
  exact (RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) G)).eq_iff.symm

/-- **The Mumford map commutes with base change.** For `g : S' ⟶ S`, the base change of `φ_L` is the
Mumford map of the pullback of `L` to `S' ×_S G`. -/
theorem baseChangePointMap_mumfordPicardZeroMap {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {S' : Scheme.{u}} (g : S' ⟶ S)
    {L' : InvertibleSheaf (Over.mk (pullback.fst g G.hom)).left}
    (hc' : LineBundleClass.cubeClass (LineBundleClass.mk L') = 1)
    (h : LineBundleClass.mk L' = LineBundleClass.pullback (pullback.snd g G.hom)
      (LineBundleClass.mk L)) :
    baseChangePointMap (mumfordPicardZeroMap hc) g = mumfordPicardZeroMap hc' := by
  apply pointMapClass_injective
  rw [pointMapClass_baseChangePointMap, pointMapClass_mumfordPicardZeroMap,
    pointMapClass_mumfordPicardZeroMap, h, pullback_map_mumfordClass_snd]

end

end TauCeti.GroupScheme
