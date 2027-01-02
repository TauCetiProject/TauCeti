/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.PointMap
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford

/-!
# The line-bundle class of the Mumford map to `Pic⁰`

Let `L` be a line bundle with trivial cube class on a monoid scheme `G` over `S`. The class on
`G ×_S G` of the Mumford map `φ_L` to `Pic⁰`, in the sense of
`TauCeti.GroupScheme.pointMapClass`, is the Mumford class `m^*L ⊗ p₁^*L⁻¹ ⊗ p₂^*L⁻¹` of `L`,
normalized along the unit section. Since maps to `Pic⁰` are determined by their classes, this
characterizes `φ_L`. The formation of `φ_L` commutes with base change.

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
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {S' : Scheme.{u}} (g : S' ⟶ S) :
    baseChangePointMap (mumfordPicardZeroMap hc) g =
      mumfordPicardZeroMap (G := Over.mk (pullback.fst g G.hom))
        (L := (InvertibleSheaf.pullback (pullback.snd g G.hom)).obj L)
        (LineBundleClass.pullback_mk (pullback.snd g G.hom) L ▸
          LineBundleClass.cubeClass_pullback_snd_eq_one g hc) := by
  -- Both sides agree at every point `a` after the base-change comparison and the inclusion of
  -- `Pic⁰`, by the base-change formula for the Mumford family.
  refine NatTrans.ext (funext fun ⟨T⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨a⟩ ↦ ?_)
  apply (ConcreteCategory.bijective_of_isIso
    ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op T))).injective
  apply rigidifiedPicardZeroFunctorι_app_injective G (op ((Over.map g).obj T))
  rw [baseChangePointMap_app, Iso.inv_hom_id_app_apply,
    rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
  have h (c : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))).obj (op T)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι G g) (op T)) c
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj,
    CommGrpCat.comp_apply] at h
  rw [h, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
  refine (congrArg (fun x : (Over.map g).obj T ⟶ G ↦ (mumfordPicardMap L).app (op _) ⟨x⟩) ?_).trans
    (mumfordPicardMap_app_baseChange g L a).symm
  ext1
  simp

end

end TauCeti.GroupScheme
