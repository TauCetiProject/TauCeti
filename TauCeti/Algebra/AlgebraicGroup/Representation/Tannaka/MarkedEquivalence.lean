/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.FiberFunctor
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.SemimoduleCat
public import TauCeti.Algebra.Category.SemimoduleCat.Iso
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal

/-!
# Points and uniqueness of marked comodule equivalences

Let `K` be a field, `C` a monoidal category with a lax monoidal functor `ω : C ⥤ ModuleCat K`,
and `H` a commutative Hopf algebra over `K` with a lax monoidal functor `F : C ⥤ FGComoduleCat K H`
and a monoidal isomorphism `ι` between the forgetful functor of `FGComoduleCat K H` after `F` and
`ω`, read in `SemimoduleCat K`. Suppose that precomposition with `F` is fully faithful on lax
monoidal functors to `ModuleCat R` for every commutative `K`-algebra `R`. The main case is
`F = E.functor` for a monoidal equivalence `E : C ≌ FGComoduleCat K H`. This file shows that `H`
represents the group functor `R ↦ Aut^⊗(ω_R)` of monoidal automorphisms of the scalar extensions
of `ω` to the commutative `K`-algebras `R`. The resulting Hopf algebra isomorphism between two
such realizations is unique among maps preserving the two identifications of points, and it
respects the functors if these are equivalences.

The points are transported from finite comodules. For a commutative Hopf algebra over a field,
Tannakian reconstruction identifies the points of `H` with the tensor automorphisms of the fibre
functor of `FGComoduleCat K H` (`TauCeti.Tannaka.fgPointTensorIsoEquiv` and
`TauCeti.Tannaka.fiberFunctorTensorAutEquiv`), and the functor `F` with `ι`
transports these to `ω` (`CategoryTheory.Functor.tensorAutEquivOfIso`). The resulting group
isomorphism `CategoryTheory.Functor.pointsEquivTensorAutOfIso F ι R` is natural in `R`, and
bundles into the natural isomorphism
`CategoryTheory.Functor.pointsFunctorIsoTensorAutFunctorOfIso` between the functor of points
of `H`, lifted to the universe of `C`, and
`CategoryTheory.Functor.tensorAutFunctor ω`.

Two such Hopf algebras `H₁` and `H₂` with `(F₁, ι₁)` and `(F₂, ι₂)` therefore have isomorphic
functors of points, and the functor of points of commutative Hopf algebras is fully faithful
(`TauCeti.CommHopfAlgCat.pointsFunctor`), which gives the isomorphism of Hopf algebras
`CategoryTheory.Functor.bialgEquivOfIso`. It is the unique bialgebra map along which the two
identifications of points agree (`CategoryTheory.Functor.eq_bialgEquivOfIso_iff`).
If `F₁` and `F₂` are the functors of equivalences `E₁` and `E₂`, it is compatible with them: the
fibre comparisons `ι₂⁻¹ ∘ ι₁` are comodule maps once the coactions of `H₁` are pushed forward to
`H₂`, and form a natural isomorphism
`E₁.functor ⋙ FGComoduleCat.corestrict _ ≅ E₂.functor`
(`CategoryTheory.Equivalence.corestrictIsoOfIso`). Both follow from the functoriality of Tannakian
reconstruction: `bialgEquivOfIso` is the bialgebra map `TauCeti.Tannaka.bialgHomOfFunctor` of the
composite `E₁⁻¹ ⋙ E₂`, whose fibre comparisons are colinear
(`TauCeti.Tannaka.fiberIsoCorestrict`). Both fibre comparisons are monoidal, so the natural
isomorphism is monoidal as well.

## Main definitions

* `CategoryTheory.Functor.pointsEquivTensorAutOfIso`: the group isomorphism between the points
  of `H` with values in `R` and the monoidal automorphisms of the scalar extension of `ω` to `R`.
* `CategoryTheory.Functor.pointsFunctorIsoTensorAutFunctorOfIso`: the same, as a natural
  isomorphism of group functors on `CommAlgCat K`.
* `CategoryTheory.Functor.bialgEquivOfIso`: the isomorphism of Hopf algebras between two Hopf
  algebras whose finite comodules receive such a functor from `C` compatibly with `ω`.
* `CategoryTheory.Equivalence.corestrictIsoOfIso`: its compatibility with two equivalences.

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
* `CategoryTheory.Equivalence.rTensor_lTensor_coact_bialgEquivOfIso`: the fibre comparisons are
  comodule maps along `bialgEquivOfIso`.
* `CategoryTheory.Equivalence.bialgEquivOfIso_matrixCoefficient`: `bialgEquivOfIso` on matrix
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

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal]
  {H : Type u} [CommRing H] [HopfAlgebra K H]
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
  -- The components live in types that agree only up to unfolding `LaxMonoidalFunctor.of`, so the
  -- three steps are chained with `trans` rather than rewritten.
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
  exact (extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply F ι R g X _).trans
    (congrArg (fun z ↦ (ι.hom.app X).hom.baseChange R
      (Comodule.endOfPoint (F.obj X) g.ofConv z))
      ((ι.app X).baseChange_inv_baseChange_hom_apply R s))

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
  -- Evaluate the universe lift and `MulEquiv.toGrpIso`.
  rfl

/-- The inverse components of `pointsFunctorIsoTensorAutFunctorOfIso` are the inverses of
`pointsEquivTensorAutOfIso`. -/
theorem pointsFunctorIsoTensorAutFunctorOfIso_inv_app_apply (R : CommAlgCat.{u} K)
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :
    (pointsFunctorIsoTensorAutFunctorOfIso F ι).inv.app R η =
      ULift.up ((pointsEquivTensorAutOfIso F ι R).symm η) := by
  simp only [pointsFunctorIsoTensorAutFunctorOfIso, NatIso.ofComponents_inv_app]
  -- Evaluate the universe lift and `MulEquiv.toGrpIso`.
  rfl

end Points

section Uniqueness

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal]
  {H₁ : Type u} [CommRing H₁] [HopfAlgebra K H₁] {H₂ : Type u} [CommRing H₂] [HopfAlgebra K H₂]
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
      (pointsEquivTensorAutOfIso F₁ ι₁ R).symm (pointsEquivTensorAutOfIso F₂ ι₂ R g) :=
  -- The preimage under the universe lift acts by the same functions as the composite it lifts.
  rfl

/-- **Uniqueness of the Hopf algebra.** Let `H₁` and `H₂` be commutative Hopf algebras with lax
monoidal functors `F₁` and `F₂` from `C` to their finite comodules, compatible with `ω`, whose
precomposition is fully faithful on lax monoidal functors to `ModuleCat R` for every `R`. Then `H₁`
and `H₂` are isomorphic. This applies to monoidal equivalences `F₁` and `F₂`. The isomorphism is
recovered by the full faithfulness of the functor of points from the isomorphism between their
points through the tensor automorphisms of `ω`
(`pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso` and `eq_bialgEquivOfIso_iff`). For
equivalences it is compatible with them (`CategoryTheory.Equivalence.corestrictIsoOfIso`). -/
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
      (pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂).hom :=
  -- The bialgebra map underlying `CommHopfAlgCat.ofIso i` is that of `i.hom`, and
  -- `CommHopfAlgCat.pointsFunctor` acts on morphisms by `mapPointsFunctor`, both by definition.
  (CommHopfAlgCat.pointsFunctor (R := K)).map_preimage
    (X := .op (CommHopfAlgCat.of K H₂)) (Y := .op (CommHopfAlgCat.of K H₁))
    (pointsFunctorIsoOfIso F₁ ι₁ F₂ ι₂).hom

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
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, pointsFunctorIsoOfIso_hom_app_apply] at h'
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
theorem bialgEquivOfIso_trans {H₃ : Type u} [CommRing H₃] [HopfAlgebra K H₃]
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

end Uniqueness

end CategoryTheory.Functor

namespace CategoryTheory.Equivalence

section Uniqueness

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal]
  {H₁ : Type u} [CommRing H₁] [HopfAlgebra K H₁] {H₂ : Type u} [CommRing H₂] [HopfAlgebra K H₂]
  (E₁ : C ≌ FGComoduleCat.{u, u, u} K H₁) [E₁.functor.Monoidal]
  (ι₁ : E₁.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} K H₁) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [hι₁ : NatTrans.IsMonoidal ι₁.hom]
  (E₂ : C ≌ FGComoduleCat.{u, u, u} K H₂) [E₂.functor.Monoidal]
  (ι₂ : E₂.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [NatTrans.IsMonoidal ι₂.hom]

/-- The fibre comparison `E₂ (E₁⁻¹ M) → ω (E₁⁻¹ M) → E₁ (E₁⁻¹ M) → M` of `E₁⁻¹ ⋙ E₂`. -/
private noncomputable def inverseCompFiberIso :
    (E₁.inverse ⋙ E₂.functor) ⋙ forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K) ≅
      forget₂ (FGComoduleCat.{u, u, u} K H₁) (SemimoduleCat.{u} K) :=
  Functor.associator _ _ _ ≪≫ Iso.inverseCompIso (G := E₁) (ι₂ ≪≫ ι₁.symm)

omit [MonoidalCategory C] [ω.LaxMonoidal] [E₁.functor.Monoidal] [E₂.functor.Monoidal]
  hι₁ [NatTrans.IsMonoidal ι₂.hom] in
/-- At `E₁ X`, the fibre comparison of `E₁⁻¹ ⋙ E₂` is `ι₁⁻¹ ∘ ι₂` up to the unit of `E₁`. -/
private theorem fiberLinearEquiv_comp_map_unit_app (X : C) :
    (Tannaka.fiberLinearEquiv (E₁.inverse ⋙ E₂.functor) (inverseCompFiberIso E₁ ι₁ E₂ ι₂)
        (E₁.functor.obj X)).toLinearMap ∘ₗ (E₂.functor.map (E₁.unit.app X)).hom.toLinearMap =
      (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom := by
  rw [Tannaka.fiberLinearEquiv_toLinearMap]
  suffices (forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K)).map
        (E₂.functor.map (E₁.unit.app X)) ≫
        (inverseCompFiberIso E₁ ι₁ E₂ ι₂).hom.app (E₁.functor.obj X) =
      ι₂.hom.app X ≫ ι₁.inv.app X by
    simpa only [SemimoduleCat.hom_comp, FGComoduleCat.forget₂_semimoduleCat_map,
      ComoduleCat.forget₂_map, SemimoduleCat.hom_ofHom] using congrArg SemimoduleCat.Hom.hom this
  have h₂ := ι₂.hom.naturality (E₁.unit.app X)
  have h₁ := ι₁.inv.naturality (E₁.unit.app X)
  have h := congrArg (forget₂ (FGComoduleCat.{u, u, u} K H₁) (SemimoduleCat.{u} K)).map
    (E₁.functor_unit_comp X)
  simp only [Functor.comp_map, Functor.map_comp, Functor.map_id] at h₁ h₂ h
  simp only [inverseCompFiberIso, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Iso.inverseCompIso_hom_app, Iso.symm_hom, Category.id_comp, Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₁]
  exact congrArg (fun k ↦ ι₂.hom.app X ≫ ι₁.inv.app X ≫ k) h |>.trans (by simp)

section InverseMonoidal

variable [E₁.inverse.Monoidal] [E₁.IsMonoidal]

/-- The fibre comparison of `E₁⁻¹ ⋙ E₂` is monoidal since `ι₁`, `ι₂` and the counit of `E₁` are. -/
private instance inverseCompFiberIso_isMonoidal :
    NatTrans.IsMonoidal (inverseCompFiberIso E₁ ι₁ E₂ ι₂).hom := by
  have : NatTrans.IsMonoidal E₁.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal E₁.counit)
  have : NatTrans.IsMonoidal (ι₂ ≪≫ ι₁.symm).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (ι₂.hom ≫ ι₁.inv))
  simp only [inverseCompFiberIso, Iso.inverseCompIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

/-- The fibre comparisons `ι₁⁻¹ ∘ ι₂` are comodule maps along the bialgebra map induced by
`E₁⁻¹ ⋙ E₂`. -/
private theorem rTensor_coact_bialgHomOfFunctor (X : C) (x : E₂.functor.obj X) :
    ((ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom).rTensor H₂
        (Comodule.coact (R := K) (C := H₂) (M := E₂.functor.obj X) x) =
      ((Tannaka.bialgHomOfFunctor (E₁.inverse ⋙ E₂.functor) (inverseCompFiberIso E₁ ι₁ E₂ ι₂) :
          H₁ →ₐc[K] H₂) : H₁ →ₗ[K] H₂).lTensor _
        (Comodule.coact (R := K) (C := H₁) (M := E₁.functor.obj X)
          ((ι₁.inv.app X).hom ((ι₂.hom.app X).hom x))) := by
  let u := (E₂.functor.map (E₁.unit.app X)).hom
  rw [← LinearMap.comp_apply (ι₁.inv.app X).hom, ← fiberLinearEquiv_comp_map_unit_app,
    LinearMap.rTensor_comp, LinearMap.comp_apply]
  exact (congrArg (LinearMap.rTensor H₂ _) (Comodule.Hom.map_coact_apply u x)).trans
    (Tannaka.rTensor_coact_fiberLinearEquiv _ _ _ _)

/-- `bialgEquivOfIso` is the bialgebra map induced by the functor `E₁⁻¹ ⋙ E₂`. -/
private theorem bialgHomOfFunctor_inverseCompFiberIso :
    Tannaka.bialgHomOfFunctor (E₁.inverse ⋙ E₂.functor) (inverseCompFiberIso E₁ ι₁ E₂ ι₂) =
      (Functor.bialgEquivOfIso E₁.functor ι₁ E₂.functor ι₂).toBialgHom := by
  refine (Functor.eq_bialgEquivOfIso_iff E₁.functor ι₁ E₂.functor ι₂ _).2 fun R g ↦ ?_
  set φ := Tannaka.bialgHomOfFunctor (E₁.inverse ⋙ E₂.functor) (inverseCompFiberIso E₁ ι₁ E₂ ι₂)
  ext X : 5
  let A := ModuleCat.extendScalarsAlgebraMapIso (S := R) (ω.obj X)
  refine (cancel_epi A.inv).1 ((cancel_mono A.hom).1 (ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)))
  -- Read on `R ⊗ ω X`, the two components are the actions of `g ∘ φ` on `R ⊗ E₁ X` and of `g` on
  -- `R ⊗ E₂ X`, conjugated by `ι₁` and `ι₂`.
  refine (Functor.extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply E₁.functor ι₁ R
    (φ.mapDomain g) X t).trans (Eq.trans ?_
      (Functor.extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply E₂.functor ι₂ R
        g X t).symm)
  let f : E₂.functor.obj X →ₗ[K] E₁.functor.obj X := (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom
  have hact (z : R ⊗[K] E₂.functor.obj X) := LinearMap.congr_fun
    (Comodule.baseChange_comp_endOfPoint_of_coact f (φ : H₁ →ₐ[K] H₂)
      (rTensor_coact_bialgHomOfFunctor E₁ ι₁ E₂ ι₂ X) g.ofConv) z
  simp only [f, LinearMap.baseChange_comp, LinearMap.comp_apply] at hact
  have h := hact ((ι₂.inv.app X).hom.baseChange R t)
  have h₂ := (ι₂.app X).baseChange_hom_baseChange_inv_apply R t
  have h₁ := (ι₁.app X).baseChange_hom_baseChange_inv_apply R
    ((ι₂.hom.app X).hom.baseChange R (Comodule.endOfPoint (E₂.functor.obj X) g.ofConv
      ((ι₂.inv.app X).hom.baseChange R t)))
  simp only [Iso.app_hom, Iso.app_inv] at h₁ h₂
  rw [h₂] at h
  rw [BialgHom.mapDomain_apply, WithConv.ofConv_toConv, ← h₁]
  exact congrArg _ h.symm

end InverseMonoidal

/-- **Compatibility with the equivalences.** The fibre comparisons `ι₂⁻¹ ∘ ι₁` form a natural
isomorphism from `E₁` followed by corestriction along `bialgEquivOfIso` to `E₂`
(`corestrictIsoOfIso_hom_app_toLinearMap`). It is the comparison `Tannaka.fiberIsoCorestrict` of
the functor `E₁⁻¹ ⋙ E₂`, precomposed with `E₁`. -/
noncomputable def corestrictIsoOfIso :
    E₁.functor ⋙ FGComoduleCat.corestrict
        (Functor.bialgEquivOfIso E₁.functor ι₁ E₂.functor ι₂).toBialgHom.toCoalgHom ≅
      E₂.functor :=
  letI := E₁.inverseMonoidal
  Iso.inverseCompIso (G := E₁.symm)
    (FGComoduleCat.corestrictCongr (congrArg BialgHom.toCoalgHom
        (bialgHomOfFunctor_inverseCompFiberIso E₁ ι₁ E₂ ι₂).symm) ≪≫
      (Tannaka.fiberIsoCorestrict (E₁.inverse ⋙ E₂.functor)
        (inverseCompFiberIso E₁ ι₁ E₂ ι₂)).symm)

/-- The components of the inverse of `corestrictIsoOfIso` are the fibre comparisons
`ι₁⁻¹ ∘ ι₂`. -/
@[simp]
theorem corestrictIsoOfIso_inv_app_toLinearMap (X : C) :
    ((corestrictIsoOfIso E₁ ι₁ E₂ ι₂).inv.app X).hom.toLinearMap =
      (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom := by
  let := E₁.inverseMonoidal
  simp only [corestrictIsoOfIso, Iso.inverseCompIso_inv_app, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Equivalence.symm_inverse, Equivalence.symm_counitIso,
    FGComoduleCat.toLinearMap_comp, FGComoduleCat.corestrictCongr_inv_app_toLinearMap,
    Tannaka.fiberIsoCorestrict_hom_app_toLinearMap]
  exact fiberLinearEquiv_comp_map_unit_app E₁ ι₁ E₂ ι₂ X

/-- On underlying modules, `corestrictIsoOfIso` is the comparison `ι₂⁻¹ ∘ ι₁` of fibre functors. -/
private theorem isoWhiskerRight_corestrictIsoOfIso :
    Functor.isoWhiskerRight (corestrictIsoOfIso E₁ ι₁ E₂ ι₂)
        (forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K)) =
      ι₁ ≪≫ ι₂.symm := by
  refine Iso.ext_inv (NatTrans.ext (funext fun X ↦ SemimoduleCat.hom_ext ?_))
  rw [Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    FGComoduleCat.forget₂_semimoduleCat_map, ComoduleCat.forget₂_map]
  -- Corestriction keeps the carrier, so the component is a linear map to `E₁ X` by definition.
  exact corestrictIsoOfIso_inv_app_toLinearMap E₁ ι₁ E₂ ι₂ X

/-- The components of `corestrictIsoOfIso` are the fibre comparisons `ι₂⁻¹ ∘ ι₁`. -/
@[simp]
theorem corestrictIsoOfIso_hom_app_toLinearMap (X : C) :
    ((corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom.app X).hom.toLinearMap =
      (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom := by
  have h := congrArg (fun α ↦ (α.hom.app X).hom) (isoWhiskerRight_corestrictIsoOfIso E₁ ι₁ E₂ ι₂)
  simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    FGComoduleCat.forget₂_semimoduleCat_map, ComoduleCat.forget₂_map, SemimoduleCat.hom_ofHom,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at h
  -- Corestriction keeps the carrier, so by definition `h` is an equality of linear maps from
  -- `E₁ X`.
  exact h

/-- **Compatibility with the equivalences.** The fibre comparisons `ι₂⁻¹ ∘ ι₁ : E₁ X → E₂ X` are
comodule maps once the coaction of `E₁ X` is pushed forward along `bialgEquivOfIso`. -/
theorem rTensor_lTensor_coact_bialgEquivOfIso (X : C) (x : E₁.functor.obj X) :
    ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom).rTensor H₂
        (((Functor.bialgEquivOfIso E₁.functor ι₁ E₂.functor ι₂).toBialgHom : H₁ →ₗ[K] H₂).lTensor _
          (Comodule.coact (R := K) (C := H₁) (M := E₁.functor.obj X) x)) =
      Comodule.coact (R := K) (C := H₂) (M := E₂.functor.obj X)
        ((ι₂.inv.app X).hom ((ι₁.hom.app X).hom x)) := by
  have h := LinearMap.congr_fun
    (Comodule.Hom.map_coact_eq ((corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom.app X).hom) x
  rw [corestrictIsoOfIso_hom_app_toLinearMap] at h
  -- The coaction of a corestricted comodule is the pushed-forward coaction by definition.
  exact h

/-- **`bialgEquivOfIso` on matrix coefficients.** The coefficient of `φ` and `x` in the
`H₁`-comodule `E₁ X` is sent to the coefficient of the corresponding functional and vector in the
`H₂`-comodule `E₂ X`, transported along the fibre comparison `ι₂⁻¹ ∘ ι₁ : E₁ X → E₂ X`. -/
@[simp]
theorem bialgEquivOfIso_matrixCoefficient (X : C) (φ : Module.Dual K (E₁.functor.obj X))
    (x : E₁.functor.obj X) :
    Functor.bialgEquivOfIso E₁.functor ι₁ E₂.functor ι₂ (Comodule.matrixCoefficient (C := H₁) φ x) =
      Comodule.matrixCoefficient (C := H₂) (M := E₂.functor.obj X)
        (φ ∘ₗ (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom)
        ((ι₂.inv.app X).hom ((ι₁.hom.app X).hom x)) := by
  -- The transported functional, composed with the fibre comparison `ι₂⁻¹ ∘ ι₁`, is `φ`.
  have hφ : (φ ∘ₗ (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom) ∘ₗ
      ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom) = φ := by
    rw [LinearMap.comp_assoc, ← SemimoduleCat.hom_comp, ← SemimoduleCat.hom_comp,
      ← SemimoduleCat.hom_comp, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app,
      SemimoduleCat.hom_id, LinearMap.comp_id]
  let f := (Functor.bialgEquivOfIso E₁.functor ι₁ E₂.functor ι₂).toBialgHom.toCoalgHom
  let N := (FGComoduleCat.corestrict f).obj (E₁.functor.obj X)
  let c := ((corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom.app X).hom
  let ψ : Module.Dual K (E₂.functor.obj X) := φ ∘ₗ (ι₁.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom
  have hc : c.toLinearMap = (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom :=
    corestrictIsoOfIso_hom_app_toLinearMap E₁ ι₁ E₂ ι₂ X
  have hψ : ψ ∘ₗ c.toLinearMap = φ := (congrArg (ψ ∘ₗ ·) hc).trans hφ
  -- `c` is a map of `H₂`-comodules from the corestriction `N` of `E₁ X`, whose carrier is that of
  -- `E₁ X` only by definition, so the steps are chained with `trans` rather than rewritten.
  exact (f.matrixCoefficient_corestrict φ x).symm.trans <|
    (congrArg (fun χ : Module.Dual K N ↦
      Comodule.matrixCoefficient (R := K) (C := H₂) (M := N) χ x) hψ.symm).trans <|
    (Comodule.matrixCoefficient_map c ψ x).symm.trans <|
      congrArg (Comodule.matrixCoefficient (C := H₂) ψ) (LinearMap.congr_fun hc x)

/-- The corestriction comparison is monoidal since both fibre comparisons are monoidal. -/
instance corestrictIsoOfIso_isMonoidal :
    NatTrans.IsMonoidal (corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom := by
  let G := forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K)
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom G) := by
    rw [← Functor.isoWhiskerRight_hom, isoWhiskerRight_corestrictIsoOfIso]
    exact inferInstanceAs (NatTrans.IsMonoidal (ι₁.hom ≫ ι₂.inv))
  exact NatTrans.IsMonoidal.of_whiskerRight _ G

end Uniqueness

end CategoryTheory.Equivalence
