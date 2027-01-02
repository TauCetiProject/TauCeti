/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Morphism
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.FiberFunctor
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.SemimoduleCat
public import TauCeti.Algebra.Category.SemimoduleCat.Iso
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict

/-!
# Points and uniqueness of marked functors to comodules

Let `K` be a noetherian commutative ring, `C` a monoidal category with a lax monoidal functor
`ω : C ⥤ ModuleCat K`, and `H` a flat Hopf algebra over `K`, for instance any Hopf algebra over a
field, with a lax monoidal functor `F : C ⥤ FGComoduleCat K H` and a monoidal isomorphism `ι`
between the forgetful functor of `FGComoduleCat K H` after `F` and `ω`, read in `SemimoduleCat K`.
Suppose that precomposition with `F` is fully faithful on lax
monoidal functors to `ModuleCat R` for every commutative `K`-algebra `R`. The main case is
`F = E.functor` for a monoidal equivalence `E : C ≌ FGComoduleCat K H`. This file shows that `H`
represents the group functor `R ↦ Aut^⊗(ω_R)` of monoidal automorphisms of the scalar extensions
of `ω` to the commutative `K`-algebras `R`. If `H` is commutative, it is determined by this functor:
the resulting Hopf algebra isomorphism between two such realizations respects the functors and is
unique among maps preserving the two identifications of points.

The points are transported from finite comodules. For a flat Hopf algebra over a noetherian ring,
Tannakian reconstruction identifies the points of `H` with the tensor automorphisms of the fibre
functor of `FGComoduleCat K H` (`TauCeti.Tannaka.fgPointTensorIsoEquiv` and
`TauCeti.Tannaka.fiberFunctorTensorAutEquiv`), and the functor `F` with `ι`
transports these to `ω` (`CategoryTheory.Functor.tensorAutEquivOfIso`). The resulting group
isomorphism `CategoryTheory.Functor.pointsEquivTensorAutOfIso F ι R` is natural in `R`, and
bundles into the natural isomorphism
`CategoryTheory.Functor.pointsFunctorIsoTensorAutFunctorOfIso` between the functor of points
of `H`, lifted to the universe of `C`, and
`CategoryTheory.Functor.tensorAutFunctor ω`.

Two such commutative Hopf algebras `H₁` and `H₂` with `(F₁, ι₁)` and `(F₂, ι₂)` therefore have
isomorphic functors of points, and the functor of points of commutative Hopf algebras is fully
faithful (`TauCeti.CommHopfAlgCat.pointsFunctor`), which gives the isomorphism of Hopf algebras
`CategoryTheory.Functor.bialgEquivOfIso`. It is the unique bialgebra map along which the two
identifications of points agree (`CategoryTheory.Functor.eq_bialgEquivOfIso_iff`), and it is
compatible with the two functors: the fibre comparisons `ι₂⁻¹ ∘ ι₁` are comodule maps once the
coactions of `H₁` are pushed forward to `H₂`, and form a natural isomorphism
`F₁ ⋙ FGComoduleCat.corestrict _ ≅ F₂` (`CategoryTheory.Functor.corestrictIsoOfIso`). This holds
because the comparisons intertwine the actions of all points
(`TauCeti.HopfAlgebra.PointRepresentation.map_coact_iff_baseChange_comp_endOfPoint`). Both fibre
comparisons are monoidal, so the natural isomorphism is monoidal as well.

## Main definitions

* `CategoryTheory.Functor.pointsEquivTensorAutOfIso`: the group isomorphism between the points
  of `H` with values in `R` and the monoidal automorphisms of the scalar extension of `ω` to `R`.
* `CategoryTheory.Functor.pointsFunctorIsoTensorAutFunctorOfIso`: the same, as a natural
  isomorphism of group functors on `CommAlgCat K`.
* `CategoryTheory.Functor.bialgEquivOfIso`: the isomorphism of Hopf algebras between two
  commutative Hopf algebras whose finite comodules receive such a functor from `C` compatibly with
  `ω`.
* `CategoryTheory.Functor.corestrictIsoOfIso`: its compatibility with the two functors.

## Main results

* `CategoryTheory.Functor.pointsEquivTensorAutOfIso_mapValue`: naturality in the value algebra.
* `CategoryTheory.Functor.extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso`: the
  component at `X` of the automorphism attached to a point `g` is the action of `g` on `F X`,
  read through `ι`.
* `CategoryTheory.Functor.eq_bialgEquivOfIso_iff`: `bialgEquivOfIso` is the unique bialgebra map
  along which the two identifications of points agree.
* `CategoryTheory.Functor.bialgEquivOfIso_self`,
  `CategoryTheory.Functor.bialgEquivOfIso_symm` and
  `CategoryTheory.Functor.bialgEquivOfIso_trans`: `bialgEquivOfIso` is compatible with
  identities, inverses and composition.
* `CategoryTheory.Functor.rTensor_lTensor_coact_bialgEquivOfIso`: the fibre comparisons are
  comodule maps along `bialgEquivOfIso`.
* `CategoryTheory.Functor.bialgEquivOfIso_matrixCoefficient`: `bialgEquivOfIso` on matrix
  coefficients.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.8 and Theorem 2.11.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct

universe w v u

namespace CategoryTheory.Functor

section Points

variable {K : Type u} [CommRing K] {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal]
  {H : Type u} [Semiring H] [HopfAlgebra K H]
  (F : C ⥤ FGComoduleCat.{u, u, u} K H) [F.LaxMonoidal]
  (ι : F ⋙ forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [hι : NatTrans.IsMonoidal ι.hom]

/-- The comparison `ι` as an isomorphism of functors to `ModuleCat K`. -/
private noncomputable def moduleFiberIso : F ⋙ FGComoduleCat.moduleFiberFunctor K H ≅ ω :=
  -- The forgetful functor of `FGComoduleCat K H` to `SemimoduleCat K` agrees by definition with
  -- `FGComoduleCat.moduleFiberFunctor K H ⋙ ModuleCat.equivalenceSemimoduleCat.functor`: both keep
  -- the underlying module and linear maps. This gives `ι` the source expected here, and in the
  -- lemmas on `moduleFiberIso` below.
  ι.preimageEquivalenceSemimoduleCat (F := F ⋙ FGComoduleCat.moduleFiberFunctor K H)

omit [MonoidalCategory C] [ω.LaxMonoidal] [F.LaxMonoidal] hι in
private theorem moduleFiberIso_hom_app_hom (X : C) :
    ((moduleFiberIso F ι).hom.app X).hom = (ι.hom.app X).hom :=
  Iso.preimageEquivalenceSemimoduleCat_hom_app_hom
    (F := F ⋙ FGComoduleCat.moduleFiberFunctor K H) ι X

omit [MonoidalCategory C] [ω.LaxMonoidal] [F.LaxMonoidal] hι in
private theorem moduleFiberIso_inv_app_hom (X : C) :
    ((moduleFiberIso F ι).inv.app X).hom = (ι.inv.app X).hom :=
  Iso.preimageEquivalenceSemimoduleCat_inv_app_hom
    (F := F ⋙ FGComoduleCat.moduleFiberFunctor K H) ι X

/-- The comparison `moduleFiberIso F ι` is monoidal since `ι` is. -/
private instance moduleFiberIso_isMonoidal : NatTrans.IsMonoidal (moduleFiberIso F ι).hom :=
  Iso.preimageEquivalenceSemimoduleCat_isMonoidal
    (F := F ⋙ FGComoduleCat.moduleFiberFunctor K H) ι (hι := hι)

-- The reconstruction theorem for finite comodules needs these two conditions.
variable [IsNoetherianRing K] [Module.Flat K H]

/-- **The points of `H` are the tensor automorphisms of `ω`.** Let precomposition with `F` be fully
faithful on lax monoidal functors to `ModuleCat R`, as it is for a monoidal equivalence. For a
commutative `K`-algebra `R`, the group of `K`-algebra maps `H → R` with the convolution product is
isomorphic to the group of monoidal automorphisms of the scalar extension of `ω` to `R`. A point
acts on the finite comodules of `H` (`TauCeti.Tannaka.fgPointTensorIsoEquiv`), and the action is
transported to `ω` along `F` and `ι`
(`extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso`). -/
noncomputable def pointsEquivTensorAutOfIso (R : Type u) [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful] :
    WithConv (H →ₐ[K] R) ≃* Aut (LaxMonoidalFunctor.of (ω.scalarExtension R)) :=
  (Tannaka.fgPointTensorIsoEquiv K H R).trans
    ((Tannaka.fiberFunctorTensorAutEquiv K H R).symm.trans
      (Functor.tensorAutEquivOfIso F (moduleFiberIso F ι) R))

/-- `pointsEquivTensorAutOfIso` is natural in the value algebra: it intertwines the change of
values of points with base change of monoidal automorphisms. -/
theorem pointsEquivTensorAutOfIso_mapValue {R S : Type u} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} S)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} S)).Faithful]
    (f : R →ₐ[K] S) (g : WithConv (H →ₐ[K] R)) :
    pointsEquivTensorAutOfIso F ι S (AlgHom.mapValue f g) =
      ω.tensorAutMapValue f (pointsEquivTensorAutOfIso F ι R g) := by
  simp only [pointsEquivTensorAutOfIso, MulEquiv.trans_apply,
    Tannaka.fgPointTensorIsoEquiv_apply]
  rw [← Tannaka.tensorAutMapValue_fgPointTensorIso, ← Functor.tensorAutEquivOfIso_tensorAutMapValue]
  congr 1
  apply (Tannaka.fiberFunctorTensorAutEquiv K H S).injective
  rw [Tannaka.fiberFunctorTensorAutEquiv_tensorAutMapValue, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

/-- The component at `X` of the automorphism attached to `g`, read on `R ⊗ ω X`, is the action of
`g` on `R ⊗ F X` conjugated by the base change of `ι`. -/
private theorem extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply (R : Type u)
    [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    (g : WithConv (H →ₐ[K] R)) (X : C) (t : R ⊗[K] ω.obj X) :
    (ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).hom.hom
        (((pointsEquivTensorAutOfIso F ι R g).asIso.hom.hom.app X).hom
          ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).inv.hom t)) =
      (ι.hom.app X).hom.baseChange R
        (Comodule.endOfPoint (F.obj X) g.ofConv ((ι.inv.app X).hom.baseChange R t)) := by
  set η := (Tannaka.fiberFunctorTensorAutEquiv K H R).symm (Tannaka.fgPointTensorIso K H R g)
  set M := F.obj X
  set A := ModuleCat.extendScalarsAlgebraMapIso (S := R) (ω.obj X)
  set B := ModuleCat.extendScalarsAlgebraMapIso (S := R)
    ((F ⋙ FGComoduleCat.moduleFiberFunctor K H).obj X)
  let i := moduleFiberIso F ι
  -- The components of a tensor automorphism have the source and target in the lemmas below only
  -- after unfolding `LaxMonoidalFunctor.of`. So the lemmas are applied with `exact` and chained
  -- with `trans` rather than rewritten.
  -- The component is the extension of scalars of `ι`, conjugating the component of `η` at `M`.
  have hP (y) : ((pointsEquivTensorAutOfIso F ι R g).asIso.hom.hom.app X).hom y =
      ((ModuleCat.extendScalars (algebraMap K R)).map (i.hom.app X)).hom
        ((η.asIso.hom.hom.app M).hom
          (((ModuleCat.extendScalars (algebraMap K R)).map
            (i.inv.app X)).hom y)) := by
    have h : pointsEquivTensorAutOfIso F ι R g = Functor.tensorAutEquivOfIso F i R η := by
      simp only [pointsEquivTensorAutOfIso, MulEquiv.trans_apply,
        Tannaka.fgPointTensorIsoEquiv_apply, η, i]
    rw [h]
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom
        (Functor.tensorAutEquivOfIso_apply_asIso_hom_hom_app F i R η X)) y
  -- Extension of scalars of a linear map is its base change.
  have hhom (y) : A.hom.hom
      (((ModuleCat.extendScalars (algebraMap K R)).map
        (i.hom.app X)).hom y) =
        (ι.hom.app X).hom.baseChange R (B.hom.hom y) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := R)
        (i.hom.app X))) y
    rwa [moduleFiberIso_hom_app_hom] at h
  have hinv (t) : ((ModuleCat.extendScalars (algebraMap K R)).map
      (i.inv.app X)).hom (A.inv.hom t) =
        B.inv.hom ((ι.inv.app X).hom.baseChange R t) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := R)
        (i.inv.app X))) t
    rw [moduleFiberIso_inv_app_hom] at h
    exact h.symm
  refine (congrArg A.hom.hom (hP (A.inv.hom t))).trans ?_
  rw [hinv]
  exact (hhom _).trans (congrArg _
    (Tannaka.extendScalarsAlgebraMapIso_conj_fiberFunctorTensorAutEquiv_symm_apply K H R g M _))

/-- **The components of the automorphism attached to a point.** The component at `X` of the
monoidal automorphism attached to a point `g` of `H`, read on `R ⊗ ω X` through
`ModuleCat.extendScalarsAlgebraMapIso`, intertwines the base change of `ι` with the action
`Comodule.endOfPoint` of `g` on `R ⊗ F X`. -/
theorem extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso (R : Type u)
    [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    (g : WithConv (H →ₐ[K] R)) (X : C)
    (s : R ⊗[K] F.obj X) :
    (ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).hom.hom
        (((pointsEquivTensorAutOfIso F ι R g).asIso.hom.hom.app X).hom
          ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).inv.hom
            ((ι.hom.app X).hom.baseChange R s))) =
      (ι.hom.app X).hom.baseChange R (Comodule.endOfPoint (F.obj X) g.ofConv s) := by
  -- The source of `ι.hom.app X` is the semimodule of `F.obj X`, which has the carrier of `F.obj X`
  -- by definition.
  exact (extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply F ι R g X _).trans
    (congrArg (fun z ↦ (ι.hom.app X).hom.baseChange R
      (Comodule.endOfPoint (F.obj X) g.ofConv z))
      ((ι.app X).baseChange_inv_baseChange_hom_apply R s))

/-- **The action of the point attached to an automorphism.** The point of `H` attached to a monoidal
automorphism `η` acts on `R ⊗ F X` by the component of `η` at `X`, read on `R ⊗ ω X` through
`ModuleCat.extendScalarsAlgebraMapIso` and conjugated by the base change of `ι`. -/
theorem endOfPoint_pointsEquivTensorAutOfIso_symm_apply (R : Type u) [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) (X : C) (s : R ⊗[K] F.obj X) :
    Comodule.endOfPoint (F.obj X) ((pointsEquivTensorAutOfIso F ι R).symm η).ofConv s =
      (ι.inv.app X).hom.baseChange R
        ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).hom.hom
          ((η.asIso.hom.hom.app X).hom
            ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).inv.hom
              ((ι.hom.app X).hom.baseChange R s)))) := by
  have h := extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso F ι R
    ((pointsEquivTensorAutOfIso F ι R).symm η) X s
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  -- The source of `ι.hom.app X` has the carrier of `F.obj X` by definition.
  exact ((ι.app X).baseChange_inv_baseChange_hom_apply R _).symm

variable
  [∀ R : CommAlgCat.{u} K, (F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
  [∀ R : CommAlgCat.{u} K, (F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]

/-- **`H` represents the tensor automorphisms of `ω`.** The functor of points of `H`, lifted to
the universe of `C`, is isomorphic to the group functor `R ↦ Aut^⊗(ω_R)` on `CommAlgCat K`, with
the components `pointsEquivTensorAutOfIso` (`pointsFunctorIsoTensorAutFunctorOfIso_hom_app_apply`).
The lift is needed because the monoidal automorphisms of `ω_R` live in the universe of `C`. -/
noncomputable def pointsFunctorIsoTensorAutFunctorOfIso :
    HopfAlgebra.pointsFunctor (R := K) (H := H) ⋙ GrpCat.uliftFunctor.{v, u} ≅
      ω.tensorAutFunctor :=
  NatIso.ofComponents
    (fun R ↦ (MulEquiv.ulift.trans (pointsEquivTensorAutOfIso F ι R)).toGrpIso)
    (fun {R S} φ ↦ by
      rw [Functor.tensorAutFunctor_map]
      refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
      -- Evaluate the universe lift and the component group isomorphisms.
      change pointsEquivTensorAutOfIso F ι S
          ((HopfAlgebra.pointsFunctor (R := K) (H := H)).map φ x.down) =
        ω.tensorAutMapValue φ.hom (pointsEquivTensorAutOfIso F ι R x.down)
      exact (congrArg (pointsEquivTensorAutOfIso F ι S)
        (HopfAlgebra.pointsFunctor_map_eq_mapValue (H := H) φ x.down)).trans
        (pointsEquivTensorAutOfIso_mapValue F ι φ.hom x.down))

/-- The components of `pointsFunctorIsoTensorAutFunctorOfIso` are `pointsEquivTensorAutOfIso`.
Not a `simp` lemma: the type of `x` is the value of the composite functor, which `simp`
rewrites. -/
theorem pointsFunctorIsoTensorAutFunctorOfIso_hom_app_apply (R : CommAlgCat.{u} K)
    (x : ULift.{v} (WithConv (H →ₐ[K] R))) :
    (pointsFunctorIsoTensorAutFunctorOfIso F ι).hom.app R x =
      pointsEquivTensorAutOfIso F ι R x.down := by
  simp only [pointsFunctorIsoTensorAutFunctorOfIso, NatIso.ofComponents_hom_app]
  -- `x` lies in `ULift (WithConv (H →ₐ[K] R))` only by unfolding the composite functor, and
  -- `MulEquiv.ulift x` is `x.down` by definition.
  exact (ConcreteCategory.congr_hom (MulEquiv.toGrpIso_hom (X := GrpCat.of _) (Y := GrpCat.of _)
    (MulEquiv.ulift.trans (pointsEquivTensorAutOfIso F ι R))) x).trans
      (MulEquiv.trans_apply MulEquiv.ulift (pointsEquivTensorAutOfIso F ι R) x)

/-- The inverse components of `pointsFunctorIsoTensorAutFunctorOfIso` are the inverses of
`pointsEquivTensorAutOfIso`. -/
theorem pointsFunctorIsoTensorAutFunctorOfIso_inv_app_apply (R : CommAlgCat.{u} K)
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :
    (pointsFunctorIsoTensorAutFunctorOfIso F ι).inv.app R η =
      ULift.up ((pointsEquivTensorAutOfIso F ι R).symm η) := by
  simp only [pointsFunctorIsoTensorAutFunctorOfIso, NatIso.ofComponents_inv_app]
  -- `MulEquiv.ulift.symm` is `ULift.up` by definition.
  exact (ConcreteCategory.congr_hom (MulEquiv.toGrpIso_inv (X := GrpCat.of _) (Y := GrpCat.of _)
    (MulEquiv.ulift.trans (pointsEquivTensorAutOfIso F ι R))) η).trans
      (MulEquiv.symm_trans_apply MulEquiv.ulift (pointsEquivTensorAutOfIso F ι R) η)

end Points

section Uniqueness

variable {K : Type u} [CommRing K] [IsNoetherianRing K]
  {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal]
  {H₁ : Type u} [CommRing H₁] [HopfAlgebra K H₁] [Module.Flat K H₁]
  {H₂ : Type u} [CommRing H₂] [HopfAlgebra K H₂] [Module.Flat K H₂]
  (F₁ : C ⥤ FGComoduleCat.{u, u, u} K H₁) [F₁.LaxMonoidal]
  (ι₁ : F₁ ⋙ forget₂ (FGComoduleCat.{u, u, u} K H₁) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [NatTrans.IsMonoidal ι₁.hom]
  [∀ R : CommAlgCat.{u} K, (F₁.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
  [∀ R : CommAlgCat.{u} K, (F₁.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
  (F₂ : C ⥤ FGComoduleCat.{u, u, u} K H₂) [F₂.LaxMonoidal]
  (ι₂ : F₂ ⋙ forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [NatTrans.IsMonoidal ι₂.hom]
  [∀ R : CommAlgCat.{u} K, (F₂.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
  [∀ R : CommAlgCat.{u} K, (F₂.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]

/-- The natural isomorphism of points functors from `H₂` to `H₁` through the tensor
automorphisms of `ω`. -/
private noncomputable def pointsFunctorIsoOfIso :
    HopfAlgebra.pointsFunctor (R := K) (H := H₂) ≅ HopfAlgebra.pointsFunctor (R := K) (H := H₁) :=
  (GrpCat.uliftFunctorFullyFaithful.whiskeringRight (CommAlgCat K)).preimageIso
    (pointsFunctorIsoTensorAutFunctorOfIso F₂ ι₂ ≪≫
      (pointsFunctorIsoTensorAutFunctorOfIso F₁ ι₁).symm)

/-- The components of `pointsFunctorIsoOfIso` are the composites of the two group isomorphisms. -/
private theorem pointsFunctorIsoOfIso_hom_app_apply (R : CommAlgCat.{u} K)
    (g : WithConv (H₂ →ₐ[K] R)) :
    (pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂).hom.app R g =
      (pointsEquivTensorAutOfIso F₁ ι₁ R).symm (pointsEquivTensorAutOfIso F₂ ι₂ R g) := by
  -- The universe lift of the component is the composite of the two comparisons.
  have h : GrpCat.uliftFunctor.{v, u}.map ((pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂).hom.app R) =
      (pointsFunctorIsoTensorAutFunctorOfIso F₂ ι₂).hom.app R ≫
        (pointsFunctorIsoTensorAutFunctorOfIso F₁ ι₁).inv.app R := by
    rw [← Functor.whiskerRight_app, ← Functor.whiskeringRight_obj_map, pointsFunctorIsoOfIso,
      Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app]
  -- Evaluate `h` at `ULift.up g`. The universe lift of a homomorphism applies it under `ULift.up`
  -- by definition, and so does the value of the lifted points functor at `R`.
  exact (congrArg ULift.down (ConcreteCategory.congr_hom h (ULift.up g))).trans <|
    (congrArg (fun η ↦ ((pointsFunctorIsoTensorAutFunctorOfIso F₁ ι₁).inv.app R η).down)
      (pointsFunctorIsoTensorAutFunctorOfIso_hom_app_apply F₂ ι₂ R (ULift.up g))).trans <|
    congrArg ULift.down (pointsFunctorIsoTensorAutFunctorOfIso_inv_app_apply F₁ ι₁ R _)

/-- **Uniqueness of the Hopf algebra.** Let `H₁` and `H₂` be flat commutative Hopf algebras with lax
monoidal functors `F₁` and `F₂` from `C` to their finite comodules, compatible with `ω`, whose
precomposition is fully faithful on lax monoidal functors to `ModuleCat R` for every `R`. Then `H₁`
and `H₂` are isomorphic. This applies to monoidal equivalences `F₁` and `F₂`. The isomorphism is
recovered by the full faithfulness of the functor of points from the isomorphism between their
points through the tensor automorphisms of `ω`
(`pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso` and `eq_bialgEquivOfIso_iff`), and it is
compatible with `F₁` and `F₂` (`corestrictIsoOfIso`). -/
noncomputable def bialgEquivOfIso : H₁ ≃ₐc[K] H₂ :=
  CommHopfAlgCat.ofIso ((CommHopfAlgCat.pointsFunctor (R := K)).preimageIso
    (X := .op (CommHopfAlgCat.of K H₂)) (Y := .op (CommHopfAlgCat.of K H₁))
    (pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂)).unop

/-- Precomposition with `bialgEquivOfIso` is the isomorphism of points functors through the tensor
automorphisms of `ω`. -/
private theorem mapPointsFunctor_bialgEquivOfIso :
    (CommHopfAlgCat.Hom.mapPointsFunctor
        (CommHopfAlgCat.ofHom (bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom) :
      HopfAlgebra.pointsFunctor (R := K) (H := H₂) ⟶
        HopfAlgebra.pointsFunctor (R := K) (H := H₁)) =
      (pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂).hom := by
  have h (i : (CommHopfAlgCat.pointsFunctor (R := K)).obj (.op (CommHopfAlgCat.of K H₂)) ≅
      CommHopfAlgCat.pointsFunctor.obj (.op (CommHopfAlgCat.of K H₁))) :
      CommHopfAlgCat.pointsFunctor.map (CommHopfAlgCat.ofHom (CommHopfAlgCat.ofIso
        (CommHopfAlgCat.pointsFunctor.preimageIso i).unop).toBialgHom).op = i.hom := by
    rw [CommHopfAlgCat.coe_ofIso, CommHopfAlgCat.ofHom_hom, Iso.unop_hom, Quiver.Hom.op_unop,
      Functor.preimageIso_hom, Functor.map_preimage]
  rw [bialgEquivOfIso]
  -- `CommHopfAlgCat.pointsFunctor` sends `.op (CommHopfAlgCat.of K H)` to the functor of points of
  -- `H` and acts on morphisms by `mapPointsFunctor`, both by definition.
  exact h (pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂)

/-- `bialgEquivOfIso` is the unique bialgebra map `φ : H₁ → H₂` such that, for every point `g` of
`H₂`, the tensor automorphisms of `ω` attached to `g ∘ φ` through `(F₁, ι₁)` and to `g` through
`(F₂, ι₂)` agree. -/
theorem eq_bialgEquivOfIso_iff (φ : H₁ →ₐc[K] H₂) :
    φ = (bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom ↔
      ∀ (R : CommAlgCat.{u} K) (g : WithConv (H₂ →ₐ[K] R)),
        pointsEquivTensorAutOfIso F₁ ι₁ R (φ.mapDomain g) =
          pointsEquivTensorAutOfIso F₂ ι₂ R g := by
  -- Both conditions say that precomposition with `φ` is the natural isomorphism of points
  -- functors through the tensor automorphisms of `ω`.
  have key : (CommHopfAlgCat.Hom.mapPointsFunctor (CommHopfAlgCat.ofHom φ) :
        HopfAlgebra.pointsFunctor (R := K) (H := H₂) ⟶
          HopfAlgebra.pointsFunctor (R := K) (H := H₁)) =
        (pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂).hom ↔
      ∀ (R : CommAlgCat.{u} K) (g : WithConv (H₂ →ₐ[K] R)),
        pointsEquivTensorAutOfIso F₁ ι₁ R (φ.mapDomain g) =
          pointsEquivTensorAutOfIso F₂ ι₂ R g := by
    refine ⟨fun h R g ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (fun α ↦ α.app R g) h
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, pointsFunctorIsoOfIso_hom_app_apply,
        CommHopfAlgCat.hom_ofHom] at h'
      rw [← MulEquiv.eq_symm_apply, BialgHom.mapDomain_apply]
      exact h'
    · refine NatTrans.ext (funext fun R ↦ GrpCat.ext fun (g : WithConv (H₂ →ₐ[K] R)) ↦ ?_)
      have h' := (pointsEquivTensorAutOfIso F₁ ι₁ R).eq_symm_apply.2 (h R g)
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, pointsFunctorIsoOfIso_hom_app_apply, ← h',
        BialgHom.mapDomain_apply, CommHopfAlgCat.hom_ofHom]
  rw [← key, ← mapPointsFunctor_bialgEquivOfIso]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have h' := congrArg CommHopfAlgCat.homOfPointsMap h
  rw [CommHopfAlgCat.homOfPointsMap_mapPointsFunctor,
    CommHopfAlgCat.homOfPointsMap_mapPointsFunctor] at h'
  simpa only [CommHopfAlgCat.hom_ofHom] using congrArg CommHopfAlgCat.Hom.hom h'

/-- Along `bialgEquivOfIso`, the identifications of the points of `H₁` and `H₂` with the tensor
automorphisms of `ω` agree. -/
theorem pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso (R : CommAlgCat.{u} K)
    (g : WithConv (H₂ →ₐ[K] R)) :
    pointsEquivTensorAutOfIso F₁ ι₁ R
        ((bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom.mapDomain g) =
      pointsEquivTensorAutOfIso F₂ ι₂ R g :=
  (eq_bialgEquivOfIso_iff F₁ ι₁ F₂ ι₂ _).1 rfl R g

/-- Comparing a realization with itself gives the identity. -/
@[simp]
theorem bialgEquivOfIso_self :
    bialgEquivOfIso F₁ ι₁ F₁ ι₁ = BialgEquiv.refl K H₁ :=
  BialgEquiv.toBialgHom_injective <| Eq.symm <|
    (eq_bialgEquivOfIso_iff F₁ ι₁ F₁ ι₁ _).2 fun R g ↦ by
      rw [BialgEquiv.refl_toBialgHom, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The inverse of the comparison of two realizations is the comparison in the other direction. -/
@[simp]
theorem bialgEquivOfIso_symm :
    (bialgEquivOfIso F₁ ι₁ F₂ ι₂).symm = bialgEquivOfIso F₂ ι₂ F₁ ι₁ :=
  BialgEquiv.toBialgHom_injective <|
    (eq_bialgEquivOfIso_iff F₂ ι₂ F₁ ι₁ _).2 fun R g ↦ by
      rw [← pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso F₁ ι₁ F₂ ι₂,
        ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, BialgEquiv.symm_comp,
        BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The comparisons of three realizations compose. -/
@[simp]
theorem bialgEquivOfIso_trans {H₃ : Type u} [CommRing H₃] [HopfAlgebra K H₃] [Module.Flat K H₃]
    (F₃ : C ⥤ FGComoduleCat.{u, u, u} K H₃) [F₃.LaxMonoidal]
    (ι₃ : F₃ ⋙ forget₂ (FGComoduleCat.{u, u, u} K H₃) (SemimoduleCat.{u} K) ≅
      ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [NatTrans.IsMonoidal ι₃.hom]
    [∀ R : CommAlgCat.{u} K, (F₃.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [∀ R : CommAlgCat.{u} K, (F₃.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful] :
    (bialgEquivOfIso F₁ ι₁ F₂ ι₂).trans (bialgEquivOfIso F₂ ι₂ F₃ ι₃) =
      bialgEquivOfIso F₁ ι₁ F₃ ι₃ :=
  BialgEquiv.toBialgHom_injective <|
    (eq_bialgEquivOfIso_iff F₁ ι₁ F₃ ι₃ _).2 fun R g ↦ by
      rw [BialgEquiv.trans_toBialgHom, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
        pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso,
        pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso]

/-- The fibre comparison `ι₂⁻¹ ∘ ι₁ : F₁ X → F₂ X` intertwines the action of a point `g` of `H₂`
restricted along `bialgEquivOfIso` with the action of `g`. -/
private theorem baseChange_comp_endOfPoint_comp_bialgEquivOfIso (X : C) (R : CommAlgCat.{u} K)
    (g : WithConv (H₂ →ₐ[K] R)) :
    ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom).baseChange R ∘ₗ Comodule.endOfPoint (F₁.obj X)
        (g.ofConv.comp ((bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom : H₁ →ₐ[K] H₂)) =
      Comodule.endOfPoint (F₂.obj X) g.ofConv ∘ₗ
        ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom).baseChange R := by
  refine LinearMap.ext fun s ↦ ?_
  have h₁ := extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso F₁ ι₁ R
    ((bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom.mapDomain g) X s
  rw [pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso, BialgHom.mapDomain_apply,
    WithConv.ofConv_toConv] at h₁
  rw [LinearMap.baseChange_comp]
  -- Both actions are read on `R ⊗ ω X` as the same automorphism. The carriers of `F₁.obj X` and
  -- `F₂.obj X` are those of their underlying semimodules by definition, so the steps are chained
  -- with `trans`.
  exact (congrArg ((ι₂.inv.app X).hom.baseChange R) (h₁.symm.trans
    (extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply F₂ ι₂ R g X _))).trans
      ((ι₂.app X).baseChange_inv_baseChange_hom_apply R _)

/-- **Compatibility with the functors.** The fibre comparisons `ι₂⁻¹ ∘ ι₁ : F₁ X → F₂ X` are
comodule maps once the coaction of `F₁ X` is pushed forward along `bialgEquivOfIso`. -/
theorem rTensor_lTensor_coact_bialgEquivOfIso (X : C) (x : F₁.obj X) :
    ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom).rTensor H₂
        (((bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom : H₁ →ₗ[K] H₂).lTensor _
          (Comodule.coact (R := K) (C := H₁) (M := F₁.obj X) x)) =
      Comodule.coact (R := K) (C := H₂) (M := F₂.obj X)
        ((ι₂.inv.app X).hom ((ι₁.hom.app X).hom x)) := by
  let φ := (bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom
  -- A linear map is colinear if its scalar extensions intertwine the actions of all points. The
  -- pushed-forward coaction is that of the corestriction along `φ`, by definition.
  exact LinearMap.congr_fun
    ((HopfAlgebra.PointRepresentation.map_coact_iff_baseChange_comp_endOfPoint
      (V := F₁.obj X) (W := F₂.obj X) (Comodule.Corestrict φ.toCoalgHom) inferInstance
      ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom)).2 fun R g ↦
        (congrArg (((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom).baseChange R ∘ₗ ·)
          (Comodule.endOfPoint_corestrict (V := F₁.obj X) φ g.ofConv)).trans
            (baseChange_comp_endOfPoint_comp_bialgEquivOfIso F₁ ι₁ F₂ ι₂ X R g)) x

/-- The component at `X` of `corestrictIsoOfIso`: the fibre comparison `ι₂⁻¹ ∘ ι₁ : F₁ X → F₂ X` as
an isomorphism from the corestriction of `F₁ X` along `bialgEquivOfIso` to `F₂ X`. -/
private noncomputable def corestrictObjIsoOfIso (X : C) :
    (FGComoduleCat.corestrict (bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom.toCoalgHom).obj (F₁.obj X) ≅
      F₂.obj X :=
  FGComoduleCat.isoOfLinearEquiv
    (M := (FGComoduleCat.corestrict _).obj (F₁.obj X)) (ι₁.app X ≪≫ (ι₂.app X).symm).toLinearEquivₛ
    (by
      have h : TensorProduct.map ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom) LinearMap.id ∘ₗ
          ((bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom : H₁ →ₗ[K] H₂).lTensor (F₁.obj X) ∘ₗ
            Comodule.coact (R := K) (C := H₁) (M := F₁.obj X) =
          Comodule.coact (R := K) (C := H₂) (M := F₂.obj X) ∘ₗ
            (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom := by
        rw [← LinearMap.rTensor_def]
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply]
        exact rTensor_lTensor_coact_bialgEquivOfIso F₁ ι₁ F₂ ι₂ X x
      rw [Iso.toLinearMap_toLinearEquivₛ, Iso.trans_hom, Iso.symm_hom, SemimoduleCat.hom_comp,
        Iso.app_hom, Iso.app_inv, FGComoduleCat.corestrict_obj_coact,
        Comodule.corestrictCoact_eq_lTensor]
      -- The goal is stated on the carrier of the corestriction of `F₁ X`, which is the carrier of
      -- `F₁ X` only by definition.
      exact h)

/-- The linear map of `corestrictObjIsoOfIso` is the fibre comparison `ι₂⁻¹ ∘ ι₁`. -/
private theorem corestrictObjIsoOfIso_hom_toLinearMap (X : C) :
    (corestrictObjIsoOfIso F₁ ι₁ F₂ ι₂ X).hom.hom.toLinearMap =
      (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom := by
  rw [corestrictObjIsoOfIso]
  -- The corestriction of `F₁ X` has the carrier of `F₁ X` only by definition, so the projection
  -- lemma is chained with `trans` rather than rewritten. The same holds for the inverse.
  exact (FGComoduleCat.isoOfLinearEquiv_hom_toLinearMap _ _).trans <|
    (ι₁.app X ≪≫ (ι₂.app X).symm).toLinearMap_toLinearEquivₛ.trans (by
      rw [Iso.trans_hom, Iso.symm_hom, SemimoduleCat.hom_comp, Iso.app_hom, Iso.app_inv])

/-- The linear map of the inverse of `corestrictObjIsoOfIso` is the fibre comparison `ι₁⁻¹ ∘ ι₂`. -/
private theorem corestrictObjIsoOfIso_inv_toLinearMap (X : C) :
    (corestrictObjIsoOfIso F₁ ι₁ F₂ ι₂ X).inv.hom.toLinearMap =
      (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom := by
  rw [corestrictObjIsoOfIso]
  exact (FGComoduleCat.isoOfLinearEquiv_inv_toLinearMap _ _).trans <|
    (ι₁.app X ≪≫ (ι₂.app X).symm).toLinearMap_symm_toLinearEquivₛ.trans (by
      rw [Iso.trans_inv, Iso.symm_inv, SemimoduleCat.hom_comp, Iso.app_hom, Iso.app_inv])

/-- **Compatibility with the functors.** The fibre comparisons `ι₂⁻¹ ∘ ι₁` form a natural
isomorphism from `F₁` followed by corestriction along `bialgEquivOfIso` to `F₂`
(`corestrictIsoOfIso_hom_app_toLinearMap`). -/
noncomputable def corestrictIsoOfIso :
    F₁ ⋙ FGComoduleCat.corestrict (bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom.toCoalgHom ≅ F₂ :=
  NatIso.ofComponents (corestrictObjIsoOfIso F₁ ι₁ F₂ ι₂) fun f ↦ by
    have h := congrArg SemimoduleCat.Hom.hom ((ι₁ ≪≫ ι₂.symm).hom.naturality f)
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.comp_map,
      FGComoduleCat.forget₂_semimoduleCat_map, ComoduleCat.forget₂_map, SemimoduleCat.hom_comp,
      SemimoduleCat.hom_ofHom] at h
    apply FGComoduleCat.hom_ext_toLinearMap
    rw [Functor.comp_map, FGComoduleCat.toLinearMap_comp, FGComoduleCat.toLinearMap_comp,
      corestrictObjIsoOfIso_hom_toLinearMap, corestrictObjIsoOfIso_hom_toLinearMap,
      FGComoduleCat.corestrict_map_toLinearMap]
    -- Corestriction keeps the carrier of `F₁ X` only by definition.
    exact h

/-- The components of `corestrictIsoOfIso` are the fibre comparisons `ι₂⁻¹ ∘ ι₁`. -/
@[simp]
theorem corestrictIsoOfIso_hom_app_toLinearMap (X : C) :
    ((corestrictIsoOfIso F₁ ι₁ F₂ ι₂).hom.app X).hom.toLinearMap =
      (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom := by
  simp only [corestrictIsoOfIso, NatIso.ofComponents_hom_app]
  -- The source is the value at `X` of the composite functor, which is the corestriction of `F₁ X`
  -- by definition. The same holds for the inverse.
  exact corestrictObjIsoOfIso_hom_toLinearMap F₁ ι₁ F₂ ι₂ X

/-- On elements, the components of `corestrictIsoOfIso` are the fibre comparisons `ι₂⁻¹ ∘ ι₁`. Not a
`simp` lemma: `simp` rewrites the source of the component. -/
theorem corestrictIsoOfIso_hom_app_apply (X : C) (x : F₁.obj X) :
    ((corestrictIsoOfIso F₁ ι₁ F₂ ι₂).hom.app X).hom x =
      (ι₂.inv.app X).hom ((ι₁.hom.app X).hom x) :=
  LinearMap.congr_fun (corestrictIsoOfIso_hom_app_toLinearMap F₁ ι₁ F₂ ι₂ X) x

/-- The components of the inverse of `corestrictIsoOfIso` are the fibre comparisons
`ι₁⁻¹ ∘ ι₂`. -/
@[simp]
theorem corestrictIsoOfIso_inv_app_toLinearMap (X : C) :
    ((corestrictIsoOfIso F₁ ι₁ F₂ ι₂).inv.app X).hom.toLinearMap =
      (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom := by
  simp only [corestrictIsoOfIso, NatIso.ofComponents_inv_app]
  exact corestrictObjIsoOfIso_inv_toLinearMap F₁ ι₁ F₂ ι₂ X

/-- On elements, the components of the inverse of `corestrictIsoOfIso` are the fibre comparisons
`ι₁⁻¹ ∘ ι₂`. Not a `simp` lemma: `simp` rewrites the target of the component. -/
theorem corestrictIsoOfIso_inv_app_apply (X : C) (y : F₂.obj X) :
    ((corestrictIsoOfIso F₁ ι₁ F₂ ι₂).inv.app X).hom y =
      (ι₁.inv.app X).hom ((ι₂.hom.app X).hom y) :=
  LinearMap.congr_fun (corestrictIsoOfIso_inv_app_toLinearMap F₁ ι₁ F₂ ι₂ X) y

/-- **`bialgEquivOfIso` on matrix coefficients.** The coefficient of `φ` and `x` in the
`H₁`-comodule `F₁ X` is sent to the coefficient of the corresponding functional and vector in the
`H₂`-comodule `F₂ X`, transported along the fibre comparison `ι₂⁻¹ ∘ ι₁ : F₁ X → F₂ X`. -/
@[simp]
theorem bialgEquivOfIso_matrixCoefficient (X : C) (φ : Module.Dual K (F₁.obj X))
    (x : F₁.obj X) :
    bialgEquivOfIso F₁ ι₁ F₂ ι₂ (Comodule.matrixCoefficient (C := H₁) φ x) =
      Comodule.matrixCoefficient (C := H₂) (M := F₂.obj X)
        (φ ∘ₗ (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom)
        ((ι₂.inv.app X).hom ((ι₁.hom.app X).hom x)) := by
  -- The transported functional, composed with the fibre comparison `ι₂⁻¹ ∘ ι₁`, is `φ`.
  have hφ : (φ ∘ₗ (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom) ∘ₗ
      ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom) = φ := by
    rw [LinearMap.comp_assoc, ← SemimoduleCat.hom_comp, ← SemimoduleCat.hom_comp,
      ← SemimoduleCat.hom_comp, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app,
      SemimoduleCat.hom_id, LinearMap.comp_id]
  let f := (bialgEquivOfIso F₁ ι₁ F₂ ι₂).toBialgHom.toCoalgHom
  let N := (FGComoduleCat.corestrict f).obj (F₁.obj X)
  let c := ((corestrictIsoOfIso F₁ ι₁ F₂ ι₂).hom.app X).hom
  let ψ : Module.Dual K (F₂.obj X) := φ ∘ₗ (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom
  have hc : c.toLinearMap = (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom :=
    corestrictIsoOfIso_hom_app_toLinearMap F₁ ι₁ F₂ ι₂ X
  have hψ : ψ ∘ₗ c.toLinearMap = φ := (congrArg (ψ ∘ₗ ·) hc).trans hφ
  -- `c` is a map of `H₂`-comodules from the corestriction `N` of `F₁ X`, whose carrier is that of
  -- `F₁ X` only by definition, so the steps are chained with `trans` rather than rewritten.
  exact (f.matrixCoefficient_corestrict φ x).symm.trans <|
    (congrArg (fun χ : Module.Dual K N ↦
      Comodule.matrixCoefficient (R := K) (C := H₂) (M := N) χ x) hψ.symm).trans <|
    (Comodule.matrixCoefficient_map c ψ x).symm.trans <|
      congrArg (Comodule.matrixCoefficient (C := H₂) ψ) (LinearMap.congr_fun hc x)

/-- The corestriction comparison is monoidal since both fibre comparisons are monoidal. -/
instance corestrictIsoOfIso_isMonoidal :
    NatTrans.IsMonoidal (corestrictIsoOfIso F₁ ι₁ F₂ ι₂).hom := by
  let G := forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K)
  have h : Functor.whiskerRight (corestrictIsoOfIso F₁ ι₁ F₂ ι₂).hom G = ι₁.hom ≫ ι₂.inv := by
    refine NatTrans.ext (funext fun X ↦ SemimoduleCat.hom_ext ?_)
    have hX : ((corestrictIsoOfIso F₁ ι₁ F₂ ι₂).hom.app X).hom.toLinearMap =
        ((ι₁.hom ≫ ι₂.inv).app X).hom := by
      rw [corestrictIsoOfIso_hom_app_toLinearMap, NatTrans.comp_app, SemimoduleCat.hom_comp]
    rw [Functor.whiskerRight_app, FGComoduleCat.forget₂_semimoduleCat_map, ComoduleCat.forget₂_map,
      SemimoduleCat.hom_ofHom]
    -- Corestriction followed by `G` is the forgetful functor of `H₁`-comodules by definition. This
    -- identifies the sources here and the tensorators in the instance below.
    exact hX
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (corestrictIsoOfIso F₁ ι₁ F₂ ι₂).hom G) := by
    rw [h]
    exact inferInstanceAs (NatTrans.IsMonoidal (ι₁.hom ≫ ι₂.inv))
  exact NatTrans.IsMonoidal.of_whiskerRight _ G

end Uniqueness

end CategoryTheory.Functor
