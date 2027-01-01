/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.PointMap
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented
public import TauCeti.CategoryTheory.Monoidal.Cartesian.RepresentableTransport

/-!
# Base change of represented translation-invariant Picard functors

A representative for the translation-invariant rigidified Picard functor of a monoid
scheme base changes to a representative of the corresponding functor after base change.
The adjunction identifies its points with the corresponding Picard classes, and this
identification compares the universal families.

## Main declarations

* `rigidifiedPicardZeroFunctorBaseChangeRepresentableBy`: the pulled-back representation.
* `rigidifiedPicardZeroBaseChangeIso`: the canonical comparison from any supplied representative
  of the base-changed functor to the pullback of the original representative.
* `rigidifiedPicardZeroBaseChangeCommGrpIso`: that comparison as an isomorphism of commutative
  group schemes with the represented tensor-product structures.
* `eq_rigidifiedPicardZeroBaseChangeIso_hom_iff`: the comparison is the unique map that
  identifies the normalized universal families as rigidified line bundles after pullback.
* `CategoryTheory.Functor.RepresentableBy.homOfNatTrans_baseChangePointMap`: the morphism to the
  pullback of the representative given by the base change of a map to `Pic⁰` is the base change of
  the morphism given by that map.

## References

* J. S. Milne, *Abelian Varieties*, I §8, Remark 8.7.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

variable {S S' : Scheme.{u}} (G : Over S) [MonObj G] (g : S' ⟶ S) {P : Over S}

/-- A representative of the translation-invariant rigidified Picard functor base changes to a
representative of the corresponding functor of the base-changed monoid scheme. -/
def rigidifiedPicardZeroFunctorBaseChangeRepresentableBy
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P) :
    (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙
        forget CommGrpCat).RepresentableBy ((Over.pullback g).obj P) :=
  (Over.mapPullbackAdj g).representableByCompOfIso
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP

/-- Representability is preserved by arbitrary base change. -/
theorem isRepresentable_rigidifiedPicardZeroFunctor_baseChange
    [(rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).IsRepresentable] :
    (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙
      forget CommGrpCat).IsRepresentable :=
  (rigidifiedPicardZeroFunctorBaseChangeRepresentableBy G g
    (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).representableBy).isRepresentable

variable (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)

/-- The class of a point of the pulled-back representative is the image of its adjoint class
under the inverse of `rigidifiedPicardZeroFunctorBaseChangeIso`. This map takes a class for `G`
over `(Over.map g).obj T` to a class for the base-changed monoid scheme over `T`. -/
@[simp]
theorem rigidifiedPicardZeroFunctorBaseChangeRepresentableBy_homEquiv'_apply {T : Over S'}
    (a : T ⟶ (Over.pullback g).obj P) :
    (rigidifiedPicardZeroFunctorBaseChangeRepresentableBy G g hP).homEquiv' a =
      (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv.app (op T)
        (hP.homEquiv' (((Over.mapPullbackAdj g).homEquiv T P).symm a)) :=
  (Over.mapPullbackAdj g).representableByCompOfIso_homEquiv'_apply
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP a

variable {Q : Over S'}
  (hQ : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙
    forget CommGrpCat).RepresentableBy Q)

/-- Any representative of the base-changed functor is canonically isomorphic to the pullback
of the original representative. -/
def rigidifiedPicardZeroBaseChangeIso : Q ≅ (Over.pullback g).obj P :=
  (Over.mapPullbackAdj g).representableByCompIso
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

/-- The representing comparison sends a point to its corresponding class over the original
base, after applying the adjunction. -/
@[simp↓]
theorem homEquiv'_comp_rigidifiedPicardZeroBaseChangeIso_hom {T : Over S'} (a : T ⟶ Q) :
    hP.homEquiv' (((Over.mapPullbackAdj g).homEquiv T P).symm
      (a ≫ (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom)) =
      (rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op T) (hQ.homEquiv' a) :=
  (Over.mapPullbackAdj g).homEquiv'_comp_representableByCompIso_hom
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ a

/-- The adjoint of the forward comparison represents the transported universal point. -/
@[simp↓]
theorem homEquiv'_rigidifiedPicardZeroBaseChangeIso_hom :
    hP.homEquiv' (((Over.mapPullbackAdj g).homEquiv Q P).symm
      (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom) =
      (rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op Q) (hQ.homEquiv' (𝟙 Q)) :=
  (Over.mapPullbackAdj g).homEquiv'_representableByCompIso_hom
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

/-- The inverse comparison represents the same class as the original pulled-back point. -/
@[simp↓]
theorem homEquiv'_comp_rigidifiedPicardZeroBaseChangeIso_inv {T : Over S'}
    (b : T ⟶ (Over.pullback g).obj P) :
    hQ.homEquiv' (b ≫ (rigidifiedPicardZeroBaseChangeIso G g hP hQ).inv) =
      (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv.app (op T)
        (hP.homEquiv' (((Over.mapPullbackAdj g).homEquiv T P).symm b)) :=
  (Over.mapPullbackAdj g).homEquiv'_comp_representableByCompIso_inv
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ b

/-- The inverse comparison represents the transported class of the adjunction counit. -/
@[simp↓]
theorem homEquiv'_rigidifiedPicardZeroBaseChangeIso_inv :
    hQ.homEquiv' (rigidifiedPicardZeroBaseChangeIso G g hP hQ).inv =
      (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv.app (op ((Over.pullback g).obj P))
        (hP.homEquiv' ((Over.mapPullbackAdj g).counit.app P)) :=
  (Over.mapPullbackAdj g).homEquiv'_representableByCompIso_inv
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

/-- Comparing the classes of the universal families after base change. The point of the
original representative is obtained from the canonical comparison by adjunction. -/
theorem mk_rigidifiedPicardZeroUniversalBundle_baseChange :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullbackRightPullbackFstIso_inv G.hom η[G].left
        (η[G].w.trans Over.tensorUnit_hom) g Q) hQ.rigidifiedPicardZeroUniversalBundle) =
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
        (((Over.mapPullbackAdj g).homEquiv Q P).symm
          (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom))
      hP.rigidifiedPicardZeroUniversalBundle) := by
  rw [← RigidifiedLineBundleClass.pullback_mk, hQ.mk_rigidifiedPicardZeroUniversalBundle,
    hP.mk_pullback_rigidifiedPicardZeroUniversalBundle,
    homEquiv'_rigidifiedPicardZeroBaseChangeIso_hom]
  exact (rigidifiedPicardZeroFunctorι_app_rigidifiedPicardZeroFunctorBaseChangeIso_hom_app_apply
    G g (hQ.homEquiv' (𝟙 Q))).symm

/-- After identifying `Q ×_S G` with `Q ×_{S'} (S' ×_S G)`, the universal family over `Q`
is isomorphic, as a line bundle rigidified along the unit section, to the universal family over
`P` pulled back along the adjoint `(Over.map g).obj Q ⟶ P` of
`rigidifiedPicardZeroBaseChangeIso`. -/
theorem exists_iso_rigidifiedPicardZeroUniversalBundle_baseChange :
    Nonempty (RigidifiedIso
      (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_pullbackRightPullbackFstIso_inv G.hom η[G].left
          (η[G].w.trans Over.tensorUnit_hom) g Q) hQ.rigidifiedPicardZeroUniversalBundle)
      (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
          (((Over.mapPullbackAdj g).homEquiv Q P).symm
            (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom))
        hP.rigidifiedPicardZeroUniversalBundle)) :=
  RigidifiedLineBundleClass.mk_eq_mk_iff.mp
    (mk_rigidifiedPicardZeroUniversalBundle_baseChange G g hP hQ)

/-- A map to the pulled-back representative is the base-change comparison exactly when
its adjoint pulls back the original universal family to the base-changed universal family
as a rigidified line bundle. -/
theorem eq_rigidifiedPicardZeroBaseChangeIso_hom_iff (d : Q ⟶ (Over.pullback g).obj P) :
    d = (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom ↔
      Nonempty (RigidifiedIso
        (RigidifiedLineBundle.pullback
          (baseChangeSection_comp_pullbackRightPullbackFstIso_inv G.hom η[G].left
            (η[G].w.trans Over.tensorUnit_hom) g Q) hQ.rigidifiedPicardZeroUniversalBundle)
        (RigidifiedLineBundle.pullback
          (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
            (((Over.mapPullbackAdj g).homEquiv Q P).symm d))
          hP.rigidifiedPicardZeroUniversalBundle)) := by
  constructor
  · rintro rfl
    exact exists_iso_rigidifiedPicardZeroUniversalBundle_baseChange G g hP hQ
  · intro hd
    have h := (RigidifiedLineBundleClass.mk_eq_mk_iff.mpr hd).symm.trans
      (mk_rigidifiedPicardZeroUniversalBundle_baseChange G g hP hQ)
    rw [hP.mk_pullback_rigidifiedPicardZeroUniversalBundle,
      hP.mk_pullback_rigidifiedPicardZeroUniversalBundle] at h
    exact ((Over.mapPullbackAdj g).homEquiv Q P).symm.injective
      (hP.homEquiv'.injective (rigidifiedPicardZeroFunctorι_app_injective _ _ h))

/-- The canonical comparison preserves the represented group structures. -/
theorem isMonHom_rigidifiedPicardZeroBaseChangeIso :
    letI := CommGrpObj.ofRepresentableBy P (rigidifiedPicardZeroFunctor G) hP
    letI := CommGrpObj.ofRepresentableBy Q
      (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))) hQ
    IsMonHom (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom :=
  (Over.mapPullbackAdj g).isMonHom_representableByCompIso_commGrp
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

/-- The base change comparison is an isomorphism of commutative group schemes, with the
tensor-product group structures induced by the two representations. -/
def rigidifiedPicardZeroBaseChangeCommGrpIso :
    letI := CommGrpObj.ofRepresentableBy P (rigidifiedPicardZeroFunctor G) hP
    letI := CommGrpObj.ofRepresentableBy Q
      (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))) hQ
    CommGrp.mk Q ≅ (Over.pullback g).mapCommGrp.obj (CommGrp.mk P) :=
  (Over.mapPullbackAdj g).representableByCompCommGrpIso
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

/-- Forgetting the group structures recovers the representing isomorphism. -/
theorem rigidifiedPicardZeroBaseChangeCommGrpIso_forget :
    letI := CommGrpObj.ofRepresentableBy P (rigidifiedPicardZeroFunctor G) hP
    letI := CommGrpObj.ofRepresentableBy Q
      (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))) hQ
    (CommGrp.forget _).mapIso (rigidifiedPicardZeroBaseChangeCommGrpIso G g hP hQ) =
      rigidifiedPicardZeroBaseChangeIso G g hP hQ :=
  (Over.mapPullbackAdj g).representableByCompCommGrpIso_forget
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

/-- The forward map of the group comparison is the representation comparison. -/
@[simp]
theorem rigidifiedPicardZeroBaseChangeCommGrpIso_hom_hom_hom_hom :
    letI := CommGrpObj.ofRepresentableBy P (rigidifiedPicardZeroFunctor G) hP
    letI := CommGrpObj.ofRepresentableBy Q
      (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))) hQ
    (rigidifiedPicardZeroBaseChangeCommGrpIso G g hP hQ).hom.hom.hom.hom =
      (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom :=
  (Over.mapPullbackAdj g).representableByCompCommGrpIso_hom_hom_hom_hom
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

/-- The inverse map of the group comparison is the inverse representation comparison. -/
@[simp]
theorem rigidifiedPicardZeroBaseChangeCommGrpIso_inv_hom_hom_hom :
    letI := CommGrpObj.ofRepresentableBy P (rigidifiedPicardZeroFunctor G) hP
    letI := CommGrpObj.ofRepresentableBy Q
      (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))) hQ
    (rigidifiedPicardZeroBaseChangeCommGrpIso G g hP hQ).inv.hom.hom.hom =
      (rigidifiedPicardZeroBaseChangeIso G g hP hQ).inv :=
  (Over.mapPullbackAdj g).representableByCompCommGrpIso_inv_hom_hom_hom
    (rigidifiedPicardZeroFunctorBaseChangeIso G g) hP hQ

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
