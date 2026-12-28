/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.Fppf.Over
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FlatCohomology

/-!
# Base change of flat cohomology

Let `G` be a finite locally free commutative group scheme over a commutative ring `R`, and let `S`
be a commutative `R`-algebra. The flat cohomology of `G` does not depend on the base: for every
`S`-algebra `A` and every `n`, the flat cohomology `Hⁿ(A, G)` of `G` at `A`, regarded as an
`R`-algebra, agrees with the flat cohomology `Hⁿ(A, G_S)` of the base change `G_S` of `G` to `S`,
computed on the affine fppf site of `S`. These identifications are natural in `A`.

The proof has two steps.

* The coefficient sheaf of `G_S` is the restriction of the coefficient sheaf of `G` along
  restriction of scalars `CommAlgCat S ⥤ CommAlgCat R`, since the points of `G_S` in an
  `S`-algebra `A` are the points of `G` in `A` (`CommHopfAlgCat.baseChangeIsoPointsMulEquiv`).
* Restricting along restriction of scalars does not change cohomology, because the affine fppf
  site of `S` is the localization of the affine fppf site of `R` at `Spec S`
  (`TauCeti.CommAlgCat.extUliftFreeYonedaSheafPushforward_bijective_restrictScalars`).

Taking `S = A` gives `Hⁿ(A, G) ≅ Hⁿ(A, G_A)`: the flat cohomology of `G` at `A` is the cohomology
of the base change of `G` to `A` on the big affine fppf site of `A`.

## Main declarations

* `pointsAddFunctorBaseChangeIso`, `pointsAddPresheafBaseChangeIso`, and
  `coefficientSheafBaseChangeIso`: the points, the points presheaf, and the coefficient sheaf of
  `G_S` are those of `G` restricted along restriction of scalars;
* `flatCohomologyBaseChangeIso`: the natural isomorphism `Hⁿ(-, G_S) ≅ Hⁿ(-, G)` of functors on
  `S`-algebras, with its degree-zero description
  `flatCohomologyZeroAddEquiv_flatCohomologyBaseChangeIso_inv`;
* `flatCohomologyObjIsoBaseChange`: the isomorphism `Hⁿ(A, G) ≅ Hⁿ(A, G_A)`, with its degree-zero
  description `flatCohomologyZeroAddEquiv_flatCohomologyObjIsoBaseChange_hom`.

## References

* Stacks Project, Lemma 21.7.1 (03F3), for the corresponding statement for localized sites.
-/

public section

open CategoryTheory Opposite WithConv

universe w u

namespace TauCeti

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))

/-- **The points of a base change.** For an `S`-algebra `A`, the points of the base change `G_S`
in `A` are the points of `G` in `A` regarded as an `R`-algebra, naturally in `A`. -/
noncomputable def pointsAddFunctorBaseChangeIso :
    pointsAddFunctor ((baseChangeFunctor R S).obj G) ≅
      restrictScalars (algebraMap R S) ⋙ pointsAddFunctor G :=
  NatIso.ofComponents (fun A ↦ (CommHopfAlgCat.baseChangeIsoPointsMulEquiv
      ((finiteLocallyFreeBicommutativeHopfAlgProperty S).ι.mapIso
        (coordinateHopfAlgebraBaseChangeIso S G)) A).toAdditive.toAddCommGrpIso)
    fun χ ↦ by
      ext x
      exact congrArg Additive.ofMul (CommHopfAlgCat.baseChangeIsoPointsMulEquiv_mapPoints _ χ
        (Additive.toMul x))

/-- The point of `G` attached to a point `x` of `G_S` sends a coordinate function `h` of `G` to the
value of `x` at `1 ⊗ h`, transported along `coordinateHopfAlgebraBaseChangeIso S G`. -/
lemma pointsAddFunctorBaseChangeIso_hom_app_apply (A : CommAlgCat.{u} S)
    (x : (pointsAddFunctor ((baseChangeFunctor R S).obj G)).obj A)
    (h : coordinateHopfAlgebra R G) :
    (Additive.toMul ((pointsAddFunctorBaseChangeIso S G).hom.app A x)).ofConv h =
      (Additive.toMul x).ofConv ((coordinateHopfAlgebraBaseChangeIso S G).inv.hom (1 ⊗ₜ[R] h)) :=
  CommHopfAlgCat.baseChangeIsoPointsMulEquiv_apply_apply _ A (Additive.toMul x) h

/-- The points presheaf of the base change `G_S` is the points presheaf of `G` restricted along
restriction of scalars. -/
noncomputable def pointsAddPresheafBaseChangeIso :
    pointsAddPresheaf ((baseChangeFunctor R S).obj G) ≅
      (restrictScalars (algebraMap R S)).op.op ⋙ pointsAddPresheaf G :=
  Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} S))
    (Functor.isoWhiskerRight (pointsAddFunctorBaseChangeIso S G)
      AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- The inverse of `pointsAddPresheafBaseChangeIso` is the inverse of
`pointsAddFunctorBaseChangeIso` on lifted points. -/
lemma pointsAddPresheafBaseChangeIso_inv_app_apply (A : CommAlgCat.{u} S)
    (x : ULift.{u + 1} ((pointsAddFunctor G).obj ((restrictScalars (algebraMap R S)).obj A))) :
    (pointsAddPresheafBaseChangeIso S G).inv.app (op (op A)) x =
      ULift.up ((pointsAddFunctorBaseChangeIso S G).inv.app A x.down) :=
  (rfl)

/-- **The coefficient sheaf of a base change.** The coefficient sheaf of the base change `G_S` on
the affine fppf site of `S` is the restriction of the coefficient sheaf of `G` along restriction of
scalars. Both sheaves are identified with points presheaves by `coefficientSheafIso`, and these are
compared by `pointsAddPresheafBaseChangeIso`. -/
noncomputable def coefficientSheafBaseChangeIso :
    coefficientSheaf ((baseChangeFunctor R S).obj G) ≅
      ((restrictScalars (algebraMap R S)).op.sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (CommAlgCat.fppfTopology S) (CommAlgCat.fppfTopology R)).obj (coefficientSheaf G) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (coefficientSheafIso _ ≪≫ pointsAddPresheafBaseChangeIso S G ≪≫
      (Functor.isoWhiskerLeft (restrictScalars (algebraMap R S)).op.op
        (coefficientSheafIso G)).symm ≪≫
      ((restrictScalars (algebraMap R S)).op.sheafPushforwardContinuousCompSheafToPresheafIso
        AddCommGrpCat.{u + 1} (CommAlgCat.fppfTopology S) (CommAlgCat.fppfTopology R)).symm.app
          (coefficientSheaf G))

/-- Under the identifications of coefficient sheaves with points presheaves, the inverse of
`coefficientSheafBaseChangeIso` is the inverse of `pointsAddPresheafBaseChangeIso`. -/
@[reassoc]
lemma coefficientSheafBaseChangeIso_inv_hom_comp_coefficientSheafIso_hom :
    (coefficientSheafBaseChangeIso S G).inv.hom ≫ (coefficientSheafIso _).hom =
      Functor.whiskerLeft (restrictScalars (algebraMap R S)).op.op (coefficientSheafIso G).hom ≫
        (pointsAddPresheafBaseChangeIso S G).inv := by
  rw [coefficientSheafBaseChangeIso, Functor.FullyFaithful.preimageIso_inv, ← ObjectProperty.ι_map,
    Functor.FullyFaithful.map_preimage]
  ext U : 2
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, NatTrans.comp_app,
    Functor.sheafPushforwardContinuousCompSheafToPresheafIso_hom_app_app]
  -- The component of `sheafPushforwardContinuousCompSheafToPresheafIso` is the identity, on an
  -- object that `simp` does not match against `Category.id_comp` syntactically.
  exact Category.id_comp _

/-- The sectionwise form of `coefficientSheafBaseChangeIso_inv_hom_comp_coefficientSheafIso_hom`
at an `S`-algebra `A`. -/
lemma coefficientSheafIso_hom_app_coefficientSheafBaseChangeIso_inv (A : CommAlgCat.{u} S)
    (s : (coefficientSheaf G).obj.obj (op (op ((restrictScalars (algebraMap R S)).obj A)))) :
    (coefficientSheafIso _).hom.app (op (op A))
        ((coefficientSheafBaseChangeIso S G).inv.hom.app (op (op A)) s) =
      ULift.up ((pointsAddFunctorBaseChangeIso S G).inv.app A
        ((coefficientSheafIso G).hom.app _ s).down) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (coefficientSheafBaseChangeIso_inv_hom_comp_coefficientSheafIso_hom S G) (op (op A))) s).trans
      (pointsAddPresheafBaseChangeIso_inv_app_apply S G A _)

section FlatCohomology

open TauCeti.CategoryTheory Abelian

variable [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1})]
  [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology S) AddCommGrpCat.{u + 1})]

/-- The cohomology on the affine fppf site of `S` with coefficients in the restriction of the
coefficient sheaf of `G`. -/
private noncomputable abbrev pushforwardCohomology (n : ℕ) :
    CommAlgCat.{u} S ⥤ AddCommGrpCat.{w} :=
  opOp (CommAlgCat.{u} S) ⋙
    (uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology S)).op ⋙
    (Abelian.extFunctor n).flip.obj
      (((restrictScalars (algebraMap R S)).op.sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (CommAlgCat.fppfTopology S) (CommAlgCat.fppfTopology R)).obj (coefficientSheaf G))

/-- Restricting a class of `Hⁿ(A, G)` to the affine fppf site of `S`. -/
private noncomputable def toPushforwardApp (n : ℕ) (A : CommAlgCat.{u} S) :
    (restrictScalars (algebraMap R S) ⋙ flatCohomology G n).obj A ⟶
      (pushforwardCohomology S G n).obj A :=
  AddCommGrpCat.ofHom ((restrictScalars (algebraMap R S)).op.extUliftFreeYonedaSheafPushforward.{
    w, w, u + 1} (CommAlgCat.fppfTopology S) (CommAlgCat.fppfTopology R) (coefficientSheaf G)
      (op A) n)

private lemma toPushforwardApp_naturality (n : ℕ) {A B : CommAlgCat.{u} S} (φ : A ⟶ B) :
    (restrictScalars (algebraMap R S) ⋙ flatCohomology G n).map φ ≫ toPushforwardApp S G n B =
      toPushforwardApp S G n A ≫ (pushforwardCohomology S G n).map φ := by
  ext x
  exact (restrictScalars (algebraMap R S)).op.extUliftFreeYonedaSheafPushforward_mk₀_map_comp.{
    w, w, u + 1} (CommAlgCat.fppfTopology S) (CommAlgCat.fppfTopology R) φ.op x

/-- Restricting classes to the affine fppf site of `S`, as a natural transformation. -/
private noncomputable def toPushforward (n : ℕ) :
    restrictScalars (algebraMap R S) ⋙ flatCohomology G n ⟶ pushforwardCohomology S G n :=
  NatTrans.mk (toPushforwardApp S G n) fun _ _ φ ↦ toPushforwardApp_naturality S G n φ

private instance (n : ℕ) : IsIso (toPushforward S G n) := by
  have (A : CommAlgCat.{u} S) : IsIso ((toPushforward S G n).app A) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (CommAlgCat.extUliftFreeYonedaSheafPushforward_bijective_restrictScalars R S _ A n)
  exact NatIso.isIso_of_isIso_app _

/-- Changing coefficients along `coefficientSheafBaseChangeIso`. -/
private noncomputable def coefficientChangeIso (n : ℕ) :
    flatCohomology ((baseChangeFunctor R S).obj G) n ≅ pushforwardCohomology S G n :=
  Functor.isoWhiskerLeft (opOp (CommAlgCat.{u} S) ⋙
      (uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology S)).op)
    ((Abelian.extFunctor n).flip.mapIso (coefficientSheafBaseChangeIso S G))

/-- **Base change of flat cohomology.** For an `R`-algebra `S`, the flat cohomology of the base
change `G_S` at an `S`-algebra `A` is the flat cohomology of `G` at `A` regarded as an `R`-algebra,
naturally in `A`. -/
noncomputable def flatCohomologyBaseChangeIso (n : ℕ) :
    flatCohomology ((baseChangeFunctor R S).obj G) n ≅
      restrictScalars (algebraMap R S) ⋙ flatCohomology G n :=
  coefficientChangeIso S G n ≪≫ (asIso (toPushforward S G n)).symm

/-- The inverse of `flatCohomologyBaseChangeIso` restricts a class to the affine fppf site of `S`
and then changes coefficients along `coefficientSheafBaseChangeIso`. -/
lemma flatCohomologyBaseChangeIso_inv_app_apply (n : ℕ) (A : CommAlgCat.{u} S)
    (y : (flatCohomology G n).obj ((restrictScalars (algebraMap R S)).obj A)) :
    (flatCohomologyBaseChangeIso S G n).inv.app A y =
      ((restrictScalars (algebraMap R S)).op.extUliftFreeYonedaSheafPushforward.{w, w, u + 1}
        (CommAlgCat.fppfTopology S) (CommAlgCat.fppfTopology R) (coefficientSheaf G) (op A) n
          y).comp (Abelian.Ext.mk₀ (coefficientSheafBaseChangeIso S G).inv) (add_zero n) :=
  (rfl)

/-- In degree zero, where flat cohomology is the group of points
(`flatCohomologyZeroAddEquiv`), the inverse of `flatCohomologyBaseChangeIso` is the inverse of
`pointsAddFunctorBaseChangeIso`. -/
lemma flatCohomologyZeroAddEquiv_flatCohomologyBaseChangeIso_inv (A : CommAlgCat.{u} S)
    (y : (flatCohomology G 0).obj ((restrictScalars (algebraMap R S)).obj A)) :
    flatCohomologyZeroAddEquiv _ A ((flatCohomologyBaseChangeIso S G 0).inv.app A y) =
      ULift.up ((pointsAddFunctorBaseChangeIso S G).inv.app A
        (flatCohomologyZeroAddEquiv G _ y).down) := by
  rw [flatCohomologyBaseChangeIso_inv_app_apply]
  refine (flatCohomologyZeroAddEquiv_apply A _).trans ?_
  rw [extZeroUliftFreeYonedaSheafEquiv_naturality_right]
  refine (congrArg (fun t ↦ (coefficientSheafIso _).hom.app (op (op A))
    ((coefficientSheafBaseChangeIso S G).inv.hom.app (op (op A)) t))
      (Functor.extZeroUliftFreeYonedaSheafEquiv_extUliftFreeYonedaSheafPushforward.{w, w, u + 1}
        (restrictScalars (algebraMap R S)).op (CommAlgCat.fppfTopology S)
          (CommAlgCat.fppfTopology R) y)).trans ?_
  rw [coefficientSheafIso_hom_app_coefficientSheafBaseChangeIso_inv,
    flatCohomologyZeroAddEquiv_apply]
  -- The remaining goal holds since `op (F.obj A)` is `F.op.obj (op A)` by definition.
  rfl

end FlatCohomology

variable (A : CommAlgCat.{u} R)
  [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1})]
  [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology A) AddCommGrpCat.{u + 1})]

/-- **Flat cohomology at `A` is fppf cohomology of the base change to `A`.** For an `R`-algebra
`A`, the flat cohomology `Hⁿ(A, G)` is the cohomology of `A` itself, as the final object of the big
affine fppf site of `A`, with coefficients in the base change `G_A`. -/
noncomputable def flatCohomologyObjIsoBaseChange (n : ℕ) :
    (flatCohomology G n).obj A ≅
      (flatCohomology ((baseChangeFunctor R A).obj G) n).obj (CommAlgCat.of A A) :=
  (flatCohomology G n).mapIso
      (isoRestrictScalarsObjOfHom (algebraMap R A) A (RingHom.id A) (RingHom.id_comp _)) ≪≫
    ((flatCohomologyBaseChangeIso A G n).app (CommAlgCat.of A A)).symm

/-- `flatCohomologyObjIsoBaseChange` transports a class along the identification of `A` with the
restriction of scalars of the `A`-algebra `A`, and then applies the inverse of
`flatCohomologyBaseChangeIso`. -/
lemma flatCohomologyObjIsoBaseChange_hom (n : ℕ) :
    (flatCohomologyObjIsoBaseChange G A n).hom =
      (flatCohomology G n).map
          (isoRestrictScalarsObjOfHom (algebraMap R A) A (RingHom.id A) (RingHom.id_comp _)).hom ≫
        (flatCohomologyBaseChangeIso A G n).inv.app (CommAlgCat.of A A) :=
  (rfl)

/-- The inverse of `flatCohomologyObjIsoBaseChange` applies `flatCohomologyBaseChangeIso` and then
transports a class back along the identification of `A` with the restriction of scalars of the
`A`-algebra `A`. -/
lemma flatCohomologyObjIsoBaseChange_inv (n : ℕ) :
    (flatCohomologyObjIsoBaseChange G A n).inv =
      (flatCohomologyBaseChangeIso A G n).hom.app (CommAlgCat.of A A) ≫
        (flatCohomology G n).map
          (isoRestrictScalarsObjOfHom (algebraMap R A) A (RingHom.id A) (RingHom.id_comp _)).inv :=
  (rfl)

/-- In degree zero, where flat cohomology is the group of points (`flatCohomologyZeroAddEquiv`),
`flatCohomologyObjIsoBaseChange` sends a point of `G` in `A` to the corresponding point of the base
change `G_A` in the `A`-algebra `A`. -/
@[simp]
lemma flatCohomologyZeroAddEquiv_flatCohomologyObjIsoBaseChange_hom
    (y : (flatCohomology G 0).obj A) :
    flatCohomologyZeroAddEquiv _ (CommAlgCat.of A A)
        ((flatCohomologyObjIsoBaseChange G A 0).hom y) =
      ULift.up ((pointsAddFunctorBaseChangeIso A G).inv.app (CommAlgCat.of A A)
        ((pointsAddFunctor G).map
          (isoRestrictScalarsObjOfHom (algebraMap R A) A (RingHom.id A) (RingHom.id_comp _)).hom
            (flatCohomologyZeroAddEquiv G A y).down)) := by
  rw [flatCohomologyObjIsoBaseChange_hom, ConcreteCategory.comp_apply,
    flatCohomologyZeroAddEquiv_flatCohomologyBaseChangeIso_inv,
    flatCohomologyZeroAddEquiv_naturality]

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
