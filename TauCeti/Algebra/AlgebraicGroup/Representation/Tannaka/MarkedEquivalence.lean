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
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal

/-!
# Points and uniqueness of marked comodule equivalences

Let `K` be a field, `C` a monoidal category with a lax monoidal functor `ω : C ⥤ ModuleCat K`,
and `H` a commutative Hopf algebra over `K` with a monoidal equivalence
`E : C ≌ FGComoduleCat K H` and a monoidal isomorphism `ι` between the forgetful functor of
`FGComoduleCat K H` after `E` and `ω`, read in `SemimoduleCat K`. This file shows that `H`
represents the group functor `R ↦ Aut^⊗(ω_R)` of monoidal automorphisms of the scalar extensions
of `ω` to the commutative `K`-algebras `R`. The resulting Hopf algebra isomorphism between two
such realizations respects the equivalences and is unique among maps preserving the two
identifications of points.

The points are transported from finite comodules. For a commutative Hopf algebra over a field,
Tannakian reconstruction identifies the points of `H` with the tensor automorphisms of the fibre
functor of `FGComoduleCat K H` (`TauCeti.Tannaka.fgPointTensorIsoEquiv` and
`TauCeti.Tannaka.fiberFunctorTensorAutEquiv`), and the monoidal equivalence `E` with `ι`
transports these to `ω` (`CategoryTheory.Functor.tensorAutEquivOfIso`). The resulting group
isomorphism `CategoryTheory.Equivalence.pointsEquivTensorAutOfIso E ι R` is natural in `R`, and
bundles into the natural isomorphism
`CategoryTheory.Equivalence.pointsFunctorIsoTensorAutFunctorOfIso` between the functor of points
of `H`, lifted to the universe of `C`, and
`CategoryTheory.Functor.tensorAutFunctor ω`.

Two such Hopf algebras `H₁` and `H₂` with `(E₁, ι₁)` and `(E₂, ι₂)` therefore have isomorphic
functors of points, and the functor of points of commutative Hopf algebras is fully faithful
(`CategoryTheory.Iso.isoOfPointsIso`), which gives the isomorphism of Hopf algebras
`CategoryTheory.Equivalence.bialgEquivOfIso`. It is the unique bialgebra map along which the two
identifications of points agree (`CategoryTheory.Equivalence.eq_bialgEquivOfIso_iff`), and it is
compatible with the two equivalences: the fibre comparisons `ι₂⁻¹ ∘ ι₁` are comodule maps once
the coactions of `H₁` are pushed forward to `H₂`, and form a natural isomorphism
`E₁.functor ⋙ FGComoduleCat.corestrict _ ≅ E₂.functor`
(`CategoryTheory.Equivalence.corestrictIsoOfIso`). The point-action criterion
`TauCeti.HopfAlgebra.PointRepresentation.map_coact_iff_baseChange_comp_endOfPoint` turns the
agreement on points into compatibility of coactions. Both fibre comparisons are monoidal,
so the natural isomorphism is monoidal as well.

## Main definitions

* `CategoryTheory.Equivalence.pointsEquivTensorAutOfIso`: the group isomorphism between the points
  of `H` with values in `R` and the monoidal automorphisms of the scalar extension of `ω` to `R`.
* `CategoryTheory.Equivalence.pointsFunctorIsoTensorAutFunctorOfIso`: the same, as a natural
  isomorphism of group functors on `CommAlgCat K`.
* `CategoryTheory.Equivalence.bialgEquivOfIso`: the isomorphism of Hopf algebras between two Hopf
  algebras whose finite comodules are equivalent to `C` compatibly with `ω`.
* `CategoryTheory.Equivalence.corestrictIsoOfIso`: its compatibility with the two equivalences.

## Main results

* `CategoryTheory.Equivalence.pointsEquivTensorAutOfIso_mapValue`: naturality in the value algebra.
* `CategoryTheory.Equivalence.extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso`: the
  component at `X` of the automorphism attached to a point `g` is the action of `g` on `E X`,
  read through `ι`.
* `CategoryTheory.Equivalence.eq_bialgEquivOfIso_iff`: `bialgEquivOfIso` is the unique bialgebra map
  along which the two identifications of points agree.
* `CategoryTheory.Equivalence.rTensor_lTensor_coact_bialgEquivOfIso`: the fibre comparisons are
  comodule maps along `bialgEquivOfIso`.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.8 and Theorem 2.11.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct

universe w v u

namespace CategoryTheory.Equivalence

section Points

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal]
  {H : Type u} [CommRing H] [HopfAlgebra K H]
  (E : C ≌ FGComoduleCat.{u, u, u} K H) [E.functor.Monoidal]
  (ι : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [hι : NatTrans.IsMonoidal ι.hom]

/-- **The points of `H` are the tensor automorphisms of `ω`.** For a commutative `K`-algebra `R`,
the group of `K`-algebra maps `H → R` with the convolution product is isomorphic to the group of
monoidal automorphisms of the scalar extension of `ω` to `R`. A point acts on the finite
comodules of `H` (`TauCeti.Tannaka.fgPointTensorIsoEquiv`), and the action is transported to `ω`
along `E` and `ι` (`extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso`). -/
noncomputable def pointsEquivTensorAutOfIso (R : Type u) [CommRing R] [Algebra K R] :
    WithConv (H →ₐ[K] R) ≃* Aut (LaxMonoidalFunctor.of (ω.scalarExtension R)) :=
  let i : E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H ≅ ω :=
    ι.moduleFiberIsoOfIso (F := E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H)
  have : NatTrans.IsMonoidal i.hom :=
    Iso.moduleFiberIsoOfIso_isMonoidal (F := E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H)
      ι (hι := hι)
  (Tannaka.fgPointTensorIsoEquiv K H R).trans
    ((Tannaka.fiberFunctorTensorAutEquiv K H R).symm.trans
      (Functor.tensorAutEquivOfIso E i R))

/-- `pointsEquivTensorAutOfIso` is natural in the value algebra: it intertwines the change of
values of points with base change of monoidal automorphisms. -/
theorem pointsEquivTensorAutOfIso_mapValue {R S : Type u} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : WithConv (H →ₐ[K] R)) :
    pointsEquivTensorAutOfIso E ι S (AlgHom.mapValue f g) =
      ω.tensorAutMapValue f (pointsEquivTensorAutOfIso E ι R g) := by
  simp only [pointsEquivTensorAutOfIso, MulEquiv.trans_apply,
    Tannaka.fgPointTensorIsoEquiv_apply]
  rw [← Tannaka.tensorAutMapValue_fgPointTensorIso, ← Functor.tensorAutEquivOfIso_tensorAutMapValue]
  congr 1
  apply (Tannaka.fiberFunctorTensorAutEquiv K H S).injective
  rw [Tannaka.fiberFunctorTensorAutEquiv_tensorAutMapValue, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

/-- The component at `X` of the automorphism attached to `g`, read on `R ⊗ ω X`, is the action of
`g` on `R ⊗ E X` conjugated by the base change of `ι`. -/
private theorem extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply (R : Type u)
    [CommRing R] [Algebra K R] (g : WithConv (H →ₐ[K] R)) (X : C) (t : R ⊗[K] ω.obj X) :
    (ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).hom.hom
        (((pointsEquivTensorAutOfIso E ι R g).asIso.hom.hom.app X).hom
          ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).inv.hom t)) =
      (ι.hom.app X).hom.baseChange R
        (Comodule.endOfPoint (E.functor.obj X) g.ofConv ((ι.inv.app X).hom.baseChange R t)) := by
  set η := (Tannaka.fiberFunctorTensorAutEquiv K H R).symm (Tannaka.fgPointTensorIsoEquiv K H R g)
  set M := E.functor.obj X
  set A := ModuleCat.extendScalarsAlgebraMapIso (S := R) (ω.obj X)
  set B := ModuleCat.extendScalarsAlgebraMapIso (S := R)
    ((E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H).obj X)
  let i : E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H ≅ ω :=
    ι.moduleFiberIsoOfIso (F := E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H)
  have : NatTrans.IsMonoidal i.hom :=
    Iso.moduleFiberIsoOfIso_isMonoidal (F := E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H)
      ι (hι := hι)
  -- The component is the extension of scalars of `ι`, conjugating the component of `η` at `M`.
  have hP (y) : ((pointsEquivTensorAutOfIso E ι R g).asIso.hom.hom.app X).hom y =
      ((ModuleCat.extendScalars (algebraMap K R)).map (i.hom.app X)).hom
        ((η.asIso.hom.hom.app M).hom
          (((ModuleCat.extendScalars (algebraMap K R)).map
            (i.inv.app X)).hom y)) :=
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (Functor.tensorAutEquivOfIso_apply_asIso_hom_hom_app E i R η X)) y
  -- The component of `η` at `M` is the action of `g` on `R ⊗ M`.
  have hη (z : R ⊗[K] M) : B.hom.hom ((η.asIso.hom.hom.app M).hom (B.inv.hom z)) =
      Comodule.endOfPoint M g.ofConv z := by
    -- The comparison of scalar extensions agrees with Mathlib's on pure tensors.
    have hB : FGComoduleCat.scalarExtensionForgetEquiv K H R M = B.toLinearEquiv :=
      LinearEquiv.symm_bijective.injective <| LinearEquiv.toLinearMap_injective <|
        LinearMap.ext_one_tmul (R := K) (S := R) fun m ↦
          (FGComoduleCat.scalarExtensionForgetEquiv_symm_tmul K H R M 1 m).trans
            (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := R)
              ((FGComoduleCat.moduleFiberFunctor K H).obj M) 1 m).symm
    have h := Tannaka.scalarExtensionComponent_fiberFunctorTensorAutEquiv K H R η M
    rw [MulEquiv.apply_symm_apply, Tannaka.fgPointTensorIsoEquiv_apply,
      Tannaka.scalarExtensionComponent_fgPointTensorIso, Comodule.pointsAction_toLinearMap,
      hB] at h
    exact (LinearMap.congr_fun h z).symm
  -- Extension of scalars of a linear map is its base change.
  have hhom (y) : A.hom.hom
      (((ModuleCat.extendScalars (algebraMap K R)).map
        (i.hom.app X)).hom y) =
        (ι.hom.app X).hom.baseChange R (B.hom.hom y) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := R)
        (i.hom.app X))) y
    rwa [show (i.hom.app X).hom = (ι.hom.app X).hom from
      Iso.moduleFiberIsoOfIso_hom_app_hom (F := E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H)
        ι X] at h
  have hinv (t) : ((ModuleCat.extendScalars (algebraMap K R)).map
      (i.inv.app X)).hom (A.inv.hom t) =
        B.inv.hom ((ι.inv.app X).hom.baseChange R t) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := R)
        (i.inv.app X))) t
    rw [show (i.inv.app X).hom = (ι.inv.app X).hom from
      Iso.moduleFiberIsoOfIso_inv_app_hom (F := E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H)
        ι X] at h
    exact h.symm
  -- The components live in types that agree only up to unfolding `LaxMonoidalFunctor.of`, so the
  -- three steps are chained with `trans` rather than rewritten.
  refine (congrArg A.hom.hom (hP (A.inv.hom t))).trans ?_
  rw [hinv]
  exact (hhom _).trans (congrArg _ (hη _))

/-- **The components of the automorphism attached to a point.** The component at `X` of the
monoidal automorphism attached to a point `g` of `H`, read on `R ⊗ ω X` through
`ModuleCat.extendScalarsAlgebraMapIso`, intertwines the base change of `ι` with the action
`Comodule.endOfPoint` of `g` on `R ⊗ E X`. -/
theorem extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso (R : Type u)
    [CommRing R] [Algebra K R] (g : WithConv (H →ₐ[K] R)) (X : C)
    (s : R ⊗[K] E.functor.obj X) :
    (ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).hom.hom
        (((pointsEquivTensorAutOfIso E ι R g).asIso.hom.hom.app X).hom
          ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).inv.hom
            ((ι.hom.app X).hom.baseChange R s))) =
      (ι.hom.app X).hom.baseChange R (Comodule.endOfPoint (E.functor.obj X) g.ofConv s) := by
  have hs : (ι.inv.app X).hom.baseChange R ((ι.hom.app X).hom.baseChange R s) = s := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← SemimoduleCat.hom_comp,
      Iso.hom_inv_id_app, SemimoduleCat.hom_id, LinearMap.baseChange_id, LinearMap.id_apply]
  exact (extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso_apply E ι R g X _).trans
    (congrArg (fun z ↦ (ι.hom.app X).hom.baseChange R
      (Comodule.endOfPoint (E.functor.obj X) g.ofConv z)) hs)

/-- **`H` represents the tensor automorphisms of `ω`.** The functor of points of `H`, lifted to
the universe of `C`, is isomorphic to the group functor `R ↦ Aut^⊗(ω_R)` on `CommAlgCat K`, with
the components `pointsEquivTensorAutOfIso` (`pointsFunctorIsoTensorAutFunctorOfIso_hom_app_apply`).
The lift is needed because the monoidal automorphisms of `ω_R` live in the universe of `C`. -/
noncomputable def pointsFunctorIsoTensorAutFunctorOfIso :
    HopfAlgebra.pointsFunctor (R := K) (H := H) ⋙ GrpCat.uliftFunctor.{v, u} ≅
      ω.tensorAutFunctor :=
  NatIso.ofComponents
    (fun R ↦ (MulEquiv.ulift.trans (pointsEquivTensorAutOfIso E ι R)).toGrpIso)
    (fun {R S} φ ↦ by
      refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
      -- Evaluate the universe lift and the component group isomorphisms.
      change pointsEquivTensorAutOfIso E ι S
          ((HopfAlgebra.pointsFunctor (R := K) (H := H)).map φ x.down) =
        ω.tensorAutMapValue φ.hom (pointsEquivTensorAutOfIso E ι R x.down)
      exact (congrArg (pointsEquivTensorAutOfIso E ι S)
        (HopfAlgebra.pointsFunctor_map_eq_mapValue (H := H) φ x.down)).trans
        (pointsEquivTensorAutOfIso_mapValue E ι φ.hom x.down))

/-- The components of `pointsFunctorIsoTensorAutFunctorOfIso` are `pointsEquivTensorAutOfIso`.
Not a `simp` lemma: the type of `x` is the value of the composite functor, which `simp`
rewrites. -/
theorem pointsFunctorIsoTensorAutFunctorOfIso_hom_app_apply (R : CommAlgCat.{u} K)
    (x : ULift.{v} (WithConv (H →ₐ[K] R))) :
    (pointsFunctorIsoTensorAutFunctorOfIso E ι).hom.app R x =
      pointsEquivTensorAutOfIso E ι R x.down :=
  (rfl)

end Points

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

/-- The natural isomorphism of points functors from `H₂` to `H₁` through the tensor
automorphisms of `ω`. -/
private noncomputable def pointsFunctorIsoOfIso :
    HopfAlgebra.pointsFunctor (R := K) (H := H₂) ≅ HopfAlgebra.pointsFunctor (R := K) (H := H₁) :=
  (GrpCat.uliftFunctorFullyFaithful.whiskeringRight (CommAlgCat K)).preimageIso
    (pointsFunctorIsoTensorAutFunctorOfIso E₂ ι₂ ≪≫
      (pointsFunctorIsoTensorAutFunctorOfIso E₁ ι₁).symm)

/-- **Uniqueness of the Hopf algebra.** Two commutative Hopf algebras `H₁` and `H₂` whose finite
comodules are monoidally equivalent to `C`, compatibly with `ω`, are isomorphic. The isomorphism
is recovered by the full faithfulness of the functor of points from the isomorphism between their
points through the tensor automorphisms of `ω`
(`pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso` and `eq_bialgEquivOfIso_iff`), and it is
compatible with `E₁` and `E₂` (`corestrictIsoOfIso`). -/
noncomputable def bialgEquivOfIso : H₁ ≃ₐc[K] H₂ :=
  CommHopfAlgCat.ofIso (Iso.isoOfPointsIso
    (H := CommHopfAlgCat.of K H₂) (K := CommHopfAlgCat.of K H₁)
    (pointsFunctorIsoOfIso E₁ ι₁ E₂ ι₂))

private theorem toBialgHom_bialgEquivOfIso : (bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom =
    (CommHopfAlgCat.homOfPointsMap (H := CommHopfAlgCat.of K H₂) (K := CommHopfAlgCat.of K H₁)
      (pointsFunctorIsoOfIso E₁ ι₁ E₂ ι₂).hom).hom := by
  rw [← Iso.isoOfPointsIso_hom]
  -- The bialgebra map underlying `CommHopfAlgCat.ofIso i` is that of `i.hom` by definition.
  rfl

/-- `bialgEquivOfIso` is the unique bialgebra map `φ : H₁ → H₂` such that, for every point `g` of
`H₂`, the tensor automorphisms of `ω` attached to `g ∘ φ` through `(E₁, ι₁)` and to `g` through
`(E₂, ι₂)` agree. -/
theorem eq_bialgEquivOfIso_iff (φ : H₁ →ₐc[K] H₂) :
    φ = (bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom ↔
      ∀ (R : Type u) [CommRing R] [Algebra K R] (g : WithConv (H₂ →ₐ[K] R)),
        pointsEquivTensorAutOfIso E₁ ι₁ R (φ.mapDomain g) =
          pointsEquivTensorAutOfIso E₂ ι₂ R g := by
  -- Both conditions say that precomposition with `φ` is the natural isomorphism of points
  -- functors through the tensor automorphisms of `ω`.
  have key : (CommHopfAlgCat.Hom.mapPointsFunctor (CommHopfAlgCat.ofHom φ) :
        HopfAlgebra.pointsFunctor (R := K) (H := H₂) ⟶
          HopfAlgebra.pointsFunctor (R := K) (H := H₁)) =
        (pointsFunctorIsoOfIso E₁ ι₁ E₂ ι₂).hom ↔
      ∀ (R : Type u) [CommRing R] [Algebra K R] (g : WithConv (H₂ →ₐ[K] R)),
        pointsEquivTensorAutOfIso E₁ ι₁ R (φ.mapDomain g) =
          pointsEquivTensorAutOfIso E₂ ι₂ R g := by
    refine ⟨fun h R _ _ g ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (fun α ↦ α.app (CommAlgCat.of K R) g) h
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h'
      rw [← MulEquiv.eq_symm_apply, BialgHom.mapDomain_apply]
      exact h'
    · refine NatTrans.ext (funext fun R ↦ GrpCat.ext fun (g : WithConv (H₂ →ₐ[K] R)) ↦ ?_)
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
      -- The component of the natural isomorphism is the composite of the two group isomorphisms.
      change _ = (pointsEquivTensorAutOfIso E₁ ι₁ R).symm (pointsEquivTensorAutOfIso E₂ ι₂ R g)
      rw [MulEquiv.eq_symm_apply, ← h R g, BialgHom.mapDomain_apply, CommHopfAlgCat.hom_ofHom]
  rw [← key, toBialgHom_bialgEquivOfIso]
  constructor
  · rintro rfl
    exact CommHopfAlgCat.mapPointsFunctor_homOfPointsMap _
  · intro h
    rw [← h, CommHopfAlgCat.homOfPointsMap_mapPointsFunctor, CommHopfAlgCat.hom_ofHom]

/-- Along `bialgEquivOfIso`, the identifications of the points of `H₁` and `H₂` with the tensor
automorphisms of `ω` agree. -/
theorem pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso (R : Type u) [CommRing R]
    [Algebra K R] (g : WithConv (H₂ →ₐ[K] R)) :
    pointsEquivTensorAutOfIso E₁ ι₁ R
        ((bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom.mapDomain g) =
      pointsEquivTensorAutOfIso E₂ ι₂ R g :=
  (eq_bialgEquivOfIso_iff E₁ ι₁ E₂ ι₂ _).1 rfl R g

/-- **Compatibility with the equivalences.** The fibre comparisons `ι₂⁻¹ ∘ ι₁ : E₁ X → E₂ X` are
comodule maps once the coaction of `E₁ X` is pushed forward along `bialgEquivOfIso`. -/
theorem rTensor_lTensor_coact_bialgEquivOfIso (X : C) (x : E₁.functor.obj X) :
    ((ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom).rTensor H₂
        (((bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom : H₁ →ₗ[K] H₂).lTensor _
          (Comodule.coact (R := K) (C := H₁) (M := E₁.functor.obj X) x)) =
      Comodule.coact (R := K) (C := H₂) (M := E₂.functor.obj X)
        ((ι₂.inv.app X).hom ((ι₁.hom.app X).hom x)) := by
  let φ := (bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom
  let f : (E₁.functor.obj X : Type u) →ₗ[K] (E₂.functor.obj X : Type u) :=
    (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom
  let ρ : Comodule K H₂ (E₁.functor.obj X) := Comodule.Corestrict φ.toCoalgHom
  have hc : TensorProduct.map f LinearMap.id ∘ₗ ρ.coact =
      Comodule.coact (R := K) (C := H₂) (M := E₂.functor.obj X) ∘ₗ f := by
    refine (HopfAlgebra.PointRepresentation.map_coact_iff_baseChange_comp_endOfPoint
      ρ (inferInstance : Comodule K H₂ (E₂.functor.obj X)) f).mpr fun A g ↦ ?_
    -- Name the corestricted comodule explicitly so its point action can be rewritten.
    change f.baseChange A ∘ₗ (letI := ρ; Comodule.endOfPoint (E₁.functor.obj X) g.ofConv) =
      Comodule.endOfPoint (E₂.functor.obj X) g.ofConv ∘ₗ f.baseChange A
    rw [show (letI := ρ; Comodule.endOfPoint (E₁.functor.obj X) g.ofConv) =
      Comodule.endOfPoint (E₁.functor.obj X) (φ.mapDomain g).ofConv from
        by rw [BialgHom.mapDomain_apply, WithConv.ofConv_toConv]
           exact Comodule.endOfPoint_corestrict φ g.ofConv]
    apply LinearMap.ext
    intro s
    have hinv : (ι₂.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom = LinearMap.id := by
      rw [← SemimoduleCat.hom_comp, Iso.hom_inv_id_app, SemimoduleCat.hom_id]
    have hhom : (ι₂.hom.app X).hom ∘ₗ (ι₂.inv.app X).hom = LinearMap.id := by
      rw [← SemimoduleCat.hom_comp, Iso.inv_hom_id_app, SemimoduleCat.hom_id]
    have hs : (ι₂.hom.app X).hom.baseChange A (f.baseChange A s) =
        (ι₁.hom.app X).hom.baseChange A s := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show
        (ι₂.hom.app X).hom ∘ₗ f = (ι₁.hom.app X).hom by
          rw [show f = _ from rfl, ← LinearMap.comp_assoc, hhom, LinearMap.id_comp]]
    have h := (extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso E₁ ι₁ A
        (φ.mapDomain g) X s).symm.trans
      ((congrArg (fun a ↦ (ModuleCat.extendScalarsAlgebraMapIso (S := A) (ω.obj X)).hom.hom
        ((a.asIso.hom.hom.app X).hom ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).inv.hom
          ((ι₁.hom.app X).hom.baseChange A s))))
        (pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso E₁ ι₁ E₂ ι₂ A g)).trans
      (hs ▸ extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso E₂ ι₂ A g X
        (f.baseChange A s)))
    have h' := congrArg ((ι₂.inv.app X).hom.baseChange A) h
    have hcancel (y : A ⊗[K] E₂.functor.obj X) :
        (ι₂.inv.app X).hom.baseChange A ((ι₂.hom.app X).hom.baseChange A y) = y := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hinv, LinearMap.baseChange_id,
        LinearMap.id_apply]
    simpa only [LinearMap.comp_apply, f, LinearMap.baseChange_comp, hcancel] using h'
  exact LinearMap.congr_fun hc x

/-- **Compatibility with the equivalences.** The fibre comparisons `ι₂⁻¹ ∘ ι₁` form a natural
isomorphism from `E₁` followed by corestriction along `bialgEquivOfIso` to `E₂`
(`corestrictIsoOfIso_hom_app_toLinearMap`). -/
noncomputable def corestrictIsoOfIso :
    E₁.functor ⋙ FGComoduleCat.corestrict (bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom.toCoalgHom ≅
      E₂.functor :=
  NatIso.ofComponents
    (fun X ↦ FGComoduleCat.isoOfLinearEquiv (ι₁.app X ≪≫ (ι₂.app X).symm).toLinearEquivₛ <|
      LinearMap.ext fun x ↦ rTensor_lTensor_coact_bialgEquivOfIso E₁ ι₁ E₂ ι₂ X x)
    (fun {X Y} f ↦ by
      ext x
      -- Both sides are `ι₂⁻¹ ∘ ι₁` around the images of `f`, by naturality of `ι₁` and `ι₂`.
      exact (congrArg (ι₂.inv.app Y).hom
        (LinearMap.congr_fun (congrArg SemimoduleCat.Hom.hom (ι₁.hom.naturality f)) x)).trans
          (LinearMap.congr_fun (congrArg SemimoduleCat.Hom.hom (ι₂.inv.naturality f))
            ((ι₁.hom.app X).hom x)))

/-- The components of `corestrictIsoOfIso` are the fibre comparisons `ι₂⁻¹ ∘ ι₁`. -/
@[simp]
theorem corestrictIsoOfIso_hom_app_toLinearMap (X : C) :
    ((corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom.app X).hom.toLinearMap =
      (ι₂.inv.app X).hom ∘ₗ (ι₁.hom.app X).hom :=
  (rfl)

/-- The corestriction comparison is monoidal since both fibre comparisons are monoidal. -/
instance corestrictIsoOfIso_isMonoidal :
    NatTrans.IsMonoidal (corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom := by
  let G := forget₂ (FGComoduleCat.{u, u, u} K H₂) (SemimoduleCat.{u} K)
  have h : Functor.whiskerRight (corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom G =
      ι₁.hom ≫ ι₂.inv := by
    ext X x
    rfl
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (corestrictIsoOfIso E₁ ι₁ E₂ ι₂).hom G) := by
    rw [h]
    exact inferInstanceAs (NatTrans.IsMonoidal (ι₁.hom ≫ ι₂.inv))
  exact NatTrans.IsMonoidal.of_whiskerRight _ G

end Uniqueness

end CategoryTheory.Equivalence
