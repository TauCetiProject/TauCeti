/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Pullback

/-!
# Maps from the points of a scheme to `Pic⁰`

Let `G` be a monoid scheme over `S` and `H` a scheme over `S`. A natural map `φ` from the points
of `H` to the translation-invariant rigidified Picard functor `Pic⁰` of `G`
(`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor`) is a family of line bundles on `G`
parametrized by `H`. Its value at the universal point `𝟙 H` has an underlying line-bundle class on
`H ×_S G`, called here the class of `φ`. When an abelian scheme `G` has a dual `G^∨` representing
`Pic⁰`, such maps are the morphisms `f : H ⟶ G^∨`, and the class of `f` is the pullback along
`f × id` of the class of the Poincaré bundle.

The class determines the map. Indeed the unit section of `G` gives a section of `T ×_S G ⟶ T`, so
every unit on `T` extends to `T ×_S G`, and a rigidified line-bundle class is determined by the
underlying line-bundle class. This file computes the class of composites of `φ` on either side and
of the base change of `φ` along `g : S' ⟶ S`. The class of the Mumford map `φ_L` is computed in
`TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.PointMap`.

## Main definitions

* `TauCeti.GroupScheme.pointMapClass`: the line-bundle class on `H ×_S G` of a map `φ` from the
  points of `H` to `Pic⁰` of `G`.
* `TauCeti.GroupScheme.baseChangePointMap`: the base change of `φ` along `g : S' ⟶ S`, a map from
  the points of `S' ×_S H` to `Pic⁰` of `S' ×_S G`.

## Main results

* `TauCeti.GroupScheme.toLineBundleClass_app_eq_pullback_pointMapClass`: the line-bundle class of
  `φ(a)`, for `a : T ⟶ H`, is the pullback of the class of `φ` along `a × id`.
* `TauCeti.GroupScheme.pointMapClass_injective`: a map to `Pic⁰` is determined by its class.
* `TauCeti.GroupScheme.pointMapClass_baseChangePointMap`: the class of the base change is the
  pullback of the class. Base change is compatible with composition on either side
  (`TauCeti.GroupScheme.baseChangePointMap_uliftYoneda_map_comp`,
  `TauCeti.GroupScheme.baseChangePointMap_comp_rigidifiedPicardZeroFunctorPullback`), with
  identities and with composites of morphisms of base schemes
  (`TauCeti.GroupScheme.baseChangePointMap_id`,
  `TauCeti.GroupScheme.baseChangePointMap_baseChangePointMap`).
* `CategoryTheory.Functor.RepresentableBy.homOfNatTrans_baseChangePointMap`: if a scheme `P`
  represents `Pic⁰`, then the morphism to `P ×_S S'` given by the base change of `φ` is the base
  change of the morphism `H ⟶ P` given by `φ`.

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

variable {S : Scheme.{u}} {G H : Over S} [MonObj G]

/-- The line-bundle class on `H ×_S G` of a map `φ` from the points of `H` to `Pic⁰` of `G`: the
class underlying the value of `φ` at the universal point `𝟙 H`. -/
def pointMapClass
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat) :
    LineBundleClass (pullback H.hom G.hom) :=
  RigidifiedLineBundleClass.toLineBundleClass
    ((rigidifiedPicardZeroFunctorι G).app (op H) (φ.app (op H) ⟨𝟙 H⟩))

/-- The class of `φ` is the class underlying the value of `φ` at the universal point. -/
theorem pointMapClass_def
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat) :
    pointMapClass φ = RigidifiedLineBundleClass.toLineBundleClass
      ((rigidifiedPicardZeroFunctorι G).app (op H) (φ.app (op H) ⟨𝟙 H⟩)) :=
  (rfl)

/-- The line-bundle class on `T ×_S G` of the value of `φ` at a point `a : T ⟶ H` is the pullback
of the class of `φ` along `a × id`. -/
theorem toLineBundleClass_app_eq_pullback_pointMapClass
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    {T : Over S} (a : T ⟶ H) :
    RigidifiedLineBundleClass.toLineBundleClass
      ((rigidifiedPicardZeroFunctorι G).app (op T) (φ.app (op T) ⟨a⟩)) =
      LineBundleClass.pullback (a ▷ G).left (pointMapClass φ) := by
  have h : (rigidifiedPicardZeroFunctorι G).app (op T) (φ.app (op T) ⟨a⟩) =
      (rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).map a.op
        ((rigidifiedPicardZeroFunctorι G).app (op H) (φ.app (op H) ⟨𝟙 H⟩)) := by
    simpa using types_congr_hom ((φ ≫ Functor.whiskerRight (rigidifiedPicardZeroFunctorι G)
      (forget CommGrpCat)).naturality a.op) ⟨𝟙 H⟩
  -- The functor object unfolds to rigidified classes only at default transparency, so the class
  -- equations are composed as terms.
  refine (congrArg RigidifiedLineBundleClass.toLineBundleClass
    (h.trans (rigidifiedPicardFunctor_map_apply ..))).trans
    ((RigidifiedLineBundleClass.toLineBundleClass_pullback _ _).trans ?_)
  rw [baseChangeMap_eq_whiskerRight_left, Quiver.Hom.unop_op, pointMapClass_def]

/-- A map from the points of `H` to `Pic⁰` is determined by its line-bundle class on `H ×_S G`. -/
theorem pointMapClass_injective : Function.Injective (pointMapClass (G := G) (H := H)) := by
  intro φ ψ h
  apply uliftYonedaEquiv.injective
  simp only [uliftYonedaEquiv_apply]
  exact toLineBundleClass_rigidifiedPicardZeroFunctorι_app_injective G (op H) h

/-- The class of `φ` is trivial exactly when `φ` sends every point to the trivial class. -/
theorem pointMapClass_eq_one_iff
    {φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat} :
    pointMapClass φ = 1 ↔ ∀ (T : Over S) (a : T ⟶ H),
      φ.app (op T) ⟨a⟩ = (1 : (rigidifiedPicardZeroFunctor G).obj (op T)) := by
  have h (T : Over S) (a : T ⟶ H) :
      φ.app (op T) ⟨a⟩ = (1 : (rigidifiedPicardZeroFunctor G).obj (op T)) ↔
        LineBundleClass.pullback (a ▷ G).left (pointMapClass φ) = 1 := by
    rw [← toLineBundleClass_app_eq_pullback_pointMapClass,
      ← (toLineBundleClass_rigidifiedPicardZeroFunctorι_app_injective G (op T)).eq_iff]
    -- As above, the class equations for the unit section are composed as terms.
    exact Iff.of_eq (congrArg _ ((congrArg _ (map_one _)).trans
      RigidifiedLineBundleClass.toLineBundleClass_one))
  refine ⟨fun hφ T a ↦ (h T a).mpr (by rw [hφ, LineBundleClass.pullback_one]), fun hφ ↦ ?_⟩
  simpa only [id_whiskerRight, Over.id_left, LineBundleClass.pullback_id] using
    (h H (𝟙 H)).mp (hφ H (𝟙 H))

/-- Precomposing `φ` with a morphism `f : K ⟶ H` pulls its class back along `f × id`. -/
@[simp]
theorem pointMapClass_uliftYoneda_map_comp {K : Over S} (f : K ⟶ H)
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat) :
    pointMapClass (uliftYoneda.{u + 1}.map f ≫ φ) =
      LineBundleClass.pullback (f ▷ G).left (pointMapClass φ) := by
  rw [← toLineBundleClass_app_eq_pullback_pointMapClass, pointMapClass]
  simp

/-- Composing `φ` with the pullback `f^∨` of `Pic⁰` along a homomorphism `f : K ⟶ G` pulls its
class back along `id × f`. -/
@[simp]
theorem pointMapClass_comp_rigidifiedPicardZeroFunctorPullback {K : Over S} [MonObj K]
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    (f : K ⟶ G) [IsMonHom f] :
    pointMapClass (φ ≫ Functor.whiskerRight f.rigidifiedPicardZeroFunctorPullback
      (forget CommGrpCat)) =
      LineBundleClass.pullback (H ◁ f).left (pointMapClass φ) := by
  rw [Over.whiskerLeft_left, ← Over.pullbackLeftMap_def, pointMapClass_def, pointMapClass_def]
  simpa using
    f.toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app (op H) (φ.app (op H) ⟨𝟙 H⟩)

section BaseChange

variable {S' : Scheme.{u}}

/-- **Base change of a map to `Pic⁰`.** For `g : S' ⟶ S`, a map `φ` from the points of `H` to `Pic⁰`
of `G` induces a map from the points of `S' ×_S H` to `Pic⁰` of `S' ×_S G`. A `T`-point of
`S' ×_S H` over `S'` is a `T`-point of `H` over `S`, to which `φ` is applied, and the value is read
in `Pic⁰` of `S' ×_S G` through `rigidifiedPicardZeroFunctorBaseChangeIso`. -/
def baseChangePointMap
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    (g : S' ⟶ S) :
    uliftYoneda.{u + 1}.obj (Over.mk (pullback.fst g H.hom)) ⟶
      rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙ forget CommGrpCat :=
  ({ app T := ↾fun a ↦ ⟨baseChangePointToBase H.hom g a.down⟩
     naturality _ _ b := by
       ext a
       exact congrArg ULift.up (comp_baseChangePointToBase H.hom g b.unop a.down).symm } :
    uliftYoneda.{u + 1}.obj (Over.mk (pullback.fst g H.hom)) ⟶
      (Over.map g).op ⋙ uliftYoneda.{u + 1}.obj H) ≫
    Functor.whiskerLeft (Over.map g).op φ ≫
      Functor.whiskerRight (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv (forget CommGrpCat)

/-- The value of the base change of `φ` at a point `a` of `S' ×_S H` is the value of `φ` at the
point of `H` underlying `a`. -/
theorem baseChangePointMap_app
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    (g : S' ⟶ S) {T : Over S'} (a : T ⟶ Over.mk (pullback.fst g H.hom)) :
    (baseChangePointMap φ g).app (op T) ⟨a⟩ =
      (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv.app (op T)
        (φ.app (op ((Over.map g).obj T)) ⟨baseChangePointToBase H.hom g a⟩) :=
  (rfl)

/-- The class of the base change of `φ` along `g : S' ⟶ S` is the pullback of the class of `φ` along
the projection `(S' ×_S H) ×_{S'} (S' ×_S G) ⟶ H ×_S G`. -/
@[simp]
theorem pointMapClass_baseChangePointMap
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    (g : S' ⟶ S) :
    pointMapClass (baseChangePointMap φ g) =
      LineBundleClass.pullback
        (pullback.map (pullback.fst g H.hom) (pullback.fst g G.hom) H.hom G.hom
          (pullback.snd g H.hom) (pullback.snd g G.hom) g pullback.condition pullback.condition)
        (pointMapClass φ) := by
  let H' := Over.mk (pullback.fst g H.hom)
  let e := pullbackRightPullbackFstIso g G.hom H'.hom
  have h := rigidifiedPicardZeroFunctorι_app_rigidifiedPicardZeroFunctorBaseChangeIso_hom_app_apply
    G g ((baseChangePointMap φ g).app (op H') ⟨𝟙 H'⟩)
  have hinv : (rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op H')
      ((baseChangePointMap φ g).app (op H') ⟨𝟙 H'⟩) =
      φ.app (op ((Over.map g).obj H')) ⟨baseChangePointToBase H.hom g (𝟙 H')⟩ :=
    (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv_hom_id_app_apply (op H') _
  have hc : LineBundleClass.pullback e.inv (pointMapClass (baseChangePointMap φ g)) =
      LineBundleClass.pullback (baseChangePointToBase H.hom g (𝟙 H') ▷ G).left
        (pointMapClass φ) := by
    rw [← toLineBundleClass_app_eq_pullback_pointMapClass]
    -- The functor objects unfold to rigidified classes only at default transparency, so the class
    -- equations are composed as terms.
    refine Eq.trans ?_ (congrArg (fun x ↦ RigidifiedLineBundleClass.toLineBundleClass
      ((rigidifiedPicardZeroFunctorι G).app _ x)) hinv)
    exact ((congrArg RigidifiedLineBundleClass.toLineBundleClass h).trans
      (RigidifiedLineBundleClass.toLineBundleClass_pullback _ _)).symm
  have hmap : (baseChangePointToBase H.hom g (𝟙 H') ▷ G).left = e.inv ≫
      pullback.map (pullback.fst g H.hom) (pullback.fst g G.hom) H.hom G.hom
        (pullback.snd g H.hom) (pullback.snd g G.hom) g pullback.condition pullback.condition := by
    apply pullback.hom_ext
    · refine (Over.whiskerRight_left_fst _).trans ?_
      simp [e, H']
    · refine (Over.whiskerRight_left_snd _).trans ?_
      simp [e, H']
  rw [hmap, ← LineBundleClass.pullback_comp] at hc
  exact (LineBundleClass.pullbackEquiv e.symm).injective <| by
    simpa only [LineBundleClass.pullbackEquiv_apply, Iso.symm_hom] using hc

/-- Base change is compatible with precomposition with a morphism `f : K ⟶ H`. -/
@[simp]
theorem baseChangePointMap_uliftYoneda_map_comp {K : Over S} (f : K ⟶ H)
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    (g : S' ⟶ S) :
    baseChangePointMap (uliftYoneda.{u + 1}.map f ≫ φ) g =
      uliftYoneda.{u + 1}.map (Over.pullbackLeftHom g f) ≫ baseChangePointMap φ g := by
  apply pointMapClass_injective
  simp only [pointMapClass_baseChangePointMap, pointMapClass_uliftYoneda_map_comp,
    LineBundleClass.pullback_comp]
  congr 1
  apply pullback.hom_ext <;> simp [Over.whiskerRight_left]

/-- Base change is compatible with composition with the pullback `f^∨` of `Pic⁰` along a
homomorphism `f : K ⟶ G`. -/
@[simp]
theorem baseChangePointMap_comp_rigidifiedPicardZeroFunctorPullback {K : Over S} [MonObj K]
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    (f : K ⟶ G) [IsMonHom f] (g : S' ⟶ S) :
    baseChangePointMap (φ ≫ Functor.whiskerRight f.rigidifiedPicardZeroFunctorPullback
        (forget CommGrpCat)) g =
      baseChangePointMap φ g ≫ Functor.whiskerRight
        (Over.pullbackLeftHom g f).rigidifiedPicardZeroFunctorPullback (forget CommGrpCat) := by
  apply pointMapClass_injective
  simp only [pointMapClass_baseChangePointMap,
    pointMapClass_comp_rigidifiedPicardZeroFunctorPullback, LineBundleClass.pullback_comp]
  congr 1
  apply pullback.hom_ext <;> simp [Over.whiskerLeft_left]

/-- Base change along `𝟙 S` does not change a map to `Pic⁰`, up to the identifications
`S ×_S H ≅ H` and `S ×_S G ≅ G`. -/
theorem baseChangePointMap_id
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat) :
    baseChangePointMap φ (𝟙 S) =
      uliftYoneda.{u + 1}.map (baseChangeIdIso H).hom ≫ φ ≫ Functor.whiskerRight
        (baseChangeIdIso G).hom.rigidifiedPicardZeroFunctorPullback (forget CommGrpCat) := by
  apply pointMapClass_injective
  simp only [pointMapClass_baseChangePointMap, pointMapClass_uliftYoneda_map_comp,
    pointMapClass_comp_rigidifiedPicardZeroFunctorPullback, LineBundleClass.pullback_comp]
  congr 1
  apply pullback.hom_ext <;> simp [Over.whiskerLeft_left, Over.whiskerRight_left]

/-- Base change along `t ≫ g` is base change along `g` followed by base change along `t`, up to the
identifications `S'' ×_{S'} (S' ×_S H) ≅ S'' ×_S H` and `S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G`. -/
theorem baseChangePointMap_baseChangePointMap
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    (g : S' ⟶ S) {S'' : Scheme.{u}} (t : S'' ⟶ S') :
    baseChangePointMap (baseChangePointMap φ g) t =
      uliftYoneda.{u + 1}.map (baseChangeCompIso H g t).hom ≫ baseChangePointMap φ (t ≫ g) ≫
        Functor.whiskerRight (baseChangeCompIso G g t).hom.rigidifiedPicardZeroFunctorPullback
          (forget CommGrpCat) := by
  apply pointMapClass_injective
  simp only [pointMapClass_baseChangePointMap, pointMapClass_uliftYoneda_map_comp,
    pointMapClass_comp_rigidifiedPicardZeroFunctorPullback, LineBundleClass.pullback_comp]
  congr 1
  apply pullback.hom_ext <;> simp [Over.whiskerLeft_left, Over.whiskerRight_left]

end BaseChange

end

end TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

open TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G H P : Over S} [MonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (φ : CategoryTheory.uliftYoneda.{u + 1}.obj H ⟶
    rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)

/-- **Base change of the morphism of a map to `Pic⁰`.** Let `P` represent `Pic⁰` of `G`, so that
`(Over.pullback g).obj P` represents `Pic⁰` of `S' ×_S G`. The morphism given by the base change of
`φ` along `g : S' ⟶ S` is the base change of the morphism `H ⟶ P` given by `φ`, up to exchanging
the factors of `S' ×_S H`. -/
theorem homOfNatTrans_baseChangePointMap {S' : Scheme.{u}} (g : S' ⟶ S) :
    (Functor.RepresentableBy.uliftYoneda.{u + 1} (Over.mk (pullback.fst g H.hom))).homOfNatTrans
        (rigidifiedPicardZeroFunctorBaseChangeRepresentableBy G g hP) (baseChangePointMap φ g) =
      (Over.isoMk (pullbackSymmetry g H.hom) (by simp) :
        Over.mk (pullback.fst g H.hom) ≅ (Over.pullback g).obj H).hom ≫
        (Over.pullback g).map
          ((Functor.RepresentableBy.uliftYoneda.{u + 1} H).homOfNatTrans hP φ) := by
  let hP' := rigidifiedPicardZeroFunctorBaseChangeRepresentableBy G g hP
  apply hP'.homEquiv'.injective
  refine Eq.trans ?_
    (rigidifiedPicardZeroFunctorBaseChangeRepresentableBy_homEquiv'_apply G g hP _).symm
  rw [homEquiv', homEquiv_homOfNatTrans, uliftYoneda_homEquiv_apply, baseChangePointMap_app]
  have h : ((Over.mapPullbackAdj g).homEquiv _ P).symm
      ((Over.isoMk (pullbackSymmetry g H.hom) (by simp) :
        Over.mk (pullback.fst g H.hom) ≅ (Over.pullback g).obj H).hom ≫
        (Over.pullback g).map
          ((Functor.RepresentableBy.uliftYoneda.{u + 1} H).homOfNatTrans hP φ)) =
      baseChangePointToBase H.hom g (𝟙 (Over.mk (pullback.fst g H.hom))) ≫
        (Functor.RepresentableBy.uliftYoneda.{u + 1} H).homOfNatTrans hP φ := by
    ext1
    simp [Adjunction.homEquiv_counit, Over.mapPullbackAdj_counit_app]
  rw [h, homEquiv', homEquiv_comp_homOfNatTrans, uliftYoneda_homEquiv_apply]

end

end CategoryTheory.Functor.RepresentableBy
