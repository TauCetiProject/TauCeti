/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.EssentiallySmall
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra

/-!
# The points of the reconstructed Hopf algebra and its uniqueness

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
isomorphism `CategoryTheory.Functor.pointsEquivTensorAutOfIso E ι R` is natural in `R`, and
bundles into the natural isomorphism `CategoryTheory.Functor.pointsFunctorIsoTensorAutFunctorOfIso`
between the functor of points of `H`, lifted to the universe of `C`, and
`CategoryTheory.Functor.tensorAutFunctor ω`.

Two such Hopf algebras `H₁` and `H₂` with `(E₁, ι₁)` and `(E₂, ι₂)` therefore have isomorphic
functors of points, and the functor of points of commutative Hopf algebras is fully faithful
(`TauCeti.CommHopfAlgCat.isoOfPointsIso`), which gives the isomorphism of Hopf algebras
`CategoryTheory.Functor.bialgEquivOfIso`. It is the unique bialgebra map along which the two
identifications of points agree (`CategoryTheory.Functor.eq_bialgEquivOfIso_iff`), and it is
compatible with the two equivalences: the fibre comparisons `ι₂⁻¹ ∘ ι₁` are comodule maps once
the coactions of `H₁` are pushed forward to `H₂`, and form a natural isomorphism
`E₁.functor ⋙ FGComoduleCat.corestrict _ ≅ E₂.functor`
(`CategoryTheory.Functor.corestrictIsoOfIso`). Evaluating at the universal point of `H₂` is what
turns the agreement on points into this compatibility of coactions.

For a rigid neutral Tannakian category, the Hopf algebra `B = ω.ReconstructionCoalgebra` of
`TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra` comes with such an equivalence and
isomorphism, `ω.reconstructionEquivalence` and `ω.reconstructionFiberIso`. Hence `Spec B`
represents `Aut^⊗(ω)` (`CategoryTheory.Functor.reconstructionPointsFunctorIso`), and every
commutative Hopf algebra `H` with a monoidal equivalence and fibre comparison as above is
isomorphic to `B` (`CategoryTheory.Functor.reconstructionBialgEquiv`), compatibly with the
equivalences (`CategoryTheory.Functor.reconstructionCorestrictIso`). For `FGComoduleCat K H` with
its forgetful functor, `B` is `H`
(`TauCeti.FGComoduleCat.moduleFiberFunctorReconstructionBialgEquiv`).

## Main definitions

* `CategoryTheory.Functor.pointsEquivTensorAutOfIso`: the group isomorphism between the points
  of `H` with values in `R` and the monoidal automorphisms of the scalar extension of `ω` to `R`.
* `CategoryTheory.Functor.pointsFunctorIsoTensorAutFunctorOfIso`: the same, as a natural
  isomorphism of group functors on `CommAlgCat K`.
* `CategoryTheory.Functor.bialgEquivOfIso`: the isomorphism of Hopf algebras between two Hopf
  algebras whose finite comodules are equivalent to `C` compatibly with `ω`.
* `CategoryTheory.Functor.corestrictIsoOfIso`: its compatibility with the two equivalences.
* `CategoryTheory.Functor.reconstructionPointsFunctorIso`,
  `CategoryTheory.Functor.reconstructionBialgEquiv` and
  `CategoryTheory.Functor.reconstructionCorestrictIso`: the case of the reconstructed Hopf
  algebra of a rigid neutral Tannakian category.

## Main results

* `CategoryTheory.Functor.pointsEquivTensorAutOfIso_mapValue`: naturality in the value algebra.
* `CategoryTheory.Functor.extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso`: the
  component at `X` of the automorphism attached to a point `g` is the action of `g` on `E X`,
  read through `ι`.
* `CategoryTheory.Functor.eq_bialgEquivOfIso_iff`: `bialgEquivOfIso` is the unique bialgebra map
  along which the two identifications of points agree.
* `CategoryTheory.Functor.rTensor_lTensor_coact_bialgEquivOfIso`: the fibre comparisons are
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

namespace CategoryTheory.Functor

section Points

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal]
  {H : Type u} [CommRing H] [HopfAlgebra K H]
  (E : C ≌ FGComoduleCat.{u, u, u} K H) [E.functor.Monoidal]
  (ι : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [hι : NatTrans.IsMonoidal ι.hom]

/-- The comparison `ι` of fibre functors read in `ModuleCat K`: the isomorphism whose image under
the equivalence `ModuleCat.equivalenceSemimoduleCat` is `ι`
(`isoWhiskerRight_moduleFiberIsoOfIso`). Its components are those of `ι` on underlying linear
maps. -/
noncomputable def moduleFiberIsoOfIso :
    E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H ≅ ω :=
  (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).preimageIso ι

omit [MonoidalCategory C] [ω.LaxMonoidal] [E.functor.Monoidal] hι in
/-- Read in `SemimoduleCat K`, `moduleFiberIsoOfIso E ι` is `ι`. -/
theorem isoWhiskerRight_moduleFiberIsoOfIso :
    Functor.isoWhiskerRight (moduleFiberIsoOfIso E ι) ModuleCat.equivalenceSemimoduleCat.functor =
      ι :=
  Iso.ext <|
    (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).map_preimage
      (X := E.functor ⋙ FGComoduleCat.moduleFiberFunctor K H) (Y := ω) ι.hom

omit [MonoidalCategory C] [ω.LaxMonoidal] [E.functor.Monoidal] hι in
/-- The components of `moduleFiberIsoOfIso E ι` are those of `ι` on underlying linear maps. -/
@[simp]
theorem moduleFiberIsoOfIso_hom_app_hom (X : C) :
    ((moduleFiberIsoOfIso E ι).hom.app X).hom = (ι.hom.app X).hom :=
  congrArg (fun α ↦ (α.hom.app X).hom) (isoWhiskerRight_moduleFiberIsoOfIso E ι)

omit [MonoidalCategory C] [ω.LaxMonoidal] [E.functor.Monoidal] hι in
/-- The components of the inverse of `moduleFiberIsoOfIso E ι` are those of the inverse of `ι` on
underlying linear maps. -/
@[simp]
theorem moduleFiberIsoOfIso_inv_app_hom (X : C) :
    ((moduleFiberIsoOfIso E ι).inv.app X).hom = (ι.inv.app X).hom :=
  congrArg (fun α ↦ (α.inv.app X).hom) (isoWhiskerRight_moduleFiberIsoOfIso E ι)

/-- The comparison of fibre functors read in `ModuleCat K` is monoidal, since `ι` is and the
equivalence `ModuleCat.equivalenceSemimoduleCat` is faithful and strong monoidal. -/
instance : NatTrans.IsMonoidal (moduleFiberIsoOfIso E ι).hom := by
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (moduleFiberIsoOfIso E ι).hom
        ModuleCat.equivalenceSemimoduleCat.functor) := by
    rw [← Functor.isoWhiskerRight_hom, isoWhiskerRight_moduleFiberIsoOfIso]
    exact hι
  exact NatTrans.IsMonoidal.of_whiskerRight _ ModuleCat.equivalenceSemimoduleCat.functor

/-- **The points of `H` are the tensor automorphisms of `ω`.** For a commutative `K`-algebra `R`,
the group of `K`-algebra maps `H → R` with the convolution product is isomorphic to the group of
monoidal automorphisms of the scalar extension of `ω` to `R`. A point acts on the finite
comodules of `H` (`TauCeti.Tannaka.fgPointTensorIsoEquiv`), and the action is transported to `ω`
along `E` and `ι` (`extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso`). -/
noncomputable def pointsEquivTensorAutOfIso (R : Type u) [CommRing R] [Algebra K R] :
    WithConv (H →ₐ[K] R) ≃* Aut (LaxMonoidalFunctor.of (ω.scalarExtension R)) :=
  (Tannaka.fgPointTensorIsoEquiv K H R).trans
    ((Tannaka.fiberFunctorTensorAutEquiv K H R).symm.trans
      (tensorAutEquivOfIso E (moduleFiberIsoOfIso E ι) R))

/-- `pointsEquivTensorAutOfIso` is natural in the value algebra: it intertwines the change of
values of points with base change of monoidal automorphisms. -/
theorem pointsEquivTensorAutOfIso_mapValue {R S : Type u} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : WithConv (H →ₐ[K] R)) :
    pointsEquivTensorAutOfIso E ι S (AlgHom.mapValue f g) =
      ω.tensorAutMapValue f (pointsEquivTensorAutOfIso E ι R g) := by
  simp only [pointsEquivTensorAutOfIso, MulEquiv.trans_apply,
    Tannaka.fgPointTensorIsoEquiv_apply]
  rw [← Tannaka.tensorAutMapValue_fgPointTensorIso, ← tensorAutEquivOfIso_tensorAutMapValue]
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
  -- The component is the extension of scalars of `ι`, conjugating the component of `η` at `M`.
  have hP (y) : ((pointsEquivTensorAutOfIso E ι R g).asIso.hom.hom.app X).hom y =
      ((ModuleCat.extendScalars (algebraMap K R)).map ((moduleFiberIsoOfIso E ι).hom.app X)).hom
        ((η.asIso.hom.hom.app M).hom
          (((ModuleCat.extendScalars (algebraMap K R)).map
            ((moduleFiberIsoOfIso E ι).inv.app X)).hom y)) :=
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (tensorAutEquivOfIso_apply_asIso_hom_hom_app E _ R η X)) y
  -- The component of `η` at `M` is the action of `g` on `R ⊗ M`.
  have hη (z : R ⊗[K] M) : B.hom.hom ((η.asIso.hom.hom.app M).hom (B.inv.hom z)) =
      Comodule.endOfPoint M g.ofConv z := by
    -- The comparison of scalar extensions agrees with Mathlib's on pure tensors.
    have hB : FGComoduleCat.scalarExtensionForgetEquiv K H R M = B.toLinearEquiv :=
      LinearEquiv.symm_bijective.injective <| LinearEquiv.ext fun z ↦
      TensorProduct.inductionOn z
        (fun a m ↦ (FGComoduleCat.scalarExtensionForgetEquiv_symm_tmul K H R M a m).trans
          (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul
            ((FGComoduleCat.moduleFiberFunctor K H).obj M) a m).symm)
        (fun x y hx hy ↦ (_root_.map_add _ x y).trans
          ((congrArg₂ (· + ·) hx hy).trans (_root_.map_add _ x y).symm))
    have h := Tannaka.scalarExtensionComponent_fiberFunctorTensorAutEquiv K H R η M
    rw [MulEquiv.apply_symm_apply, Tannaka.fgPointTensorIsoEquiv_apply,
      Tannaka.scalarExtensionComponent_fgPointTensorIso, Comodule.pointsAction_toLinearMap,
      hB] at h
    exact (LinearMap.congr_fun h z).symm
  -- Extension of scalars of a linear map is its base change.
  have hhom (y) : A.hom.hom
      (((ModuleCat.extendScalars (algebraMap K R)).map
        ((moduleFiberIsoOfIso E ι).hom.app X)).hom y) =
        (ι.hom.app X).hom.baseChange R (B.hom.hom y) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := R)
        ((moduleFiberIsoOfIso E ι).hom.app X))) y
    rwa [moduleFiberIsoOfIso_hom_app_hom] at h
  have hinv (t) : ((ModuleCat.extendScalars (algebraMap K R)).map
      ((moduleFiberIsoOfIso E ι).inv.app X)).hom (A.inv.hom t) =
        B.inv.hom ((ι.inv.app X).hom.baseChange R t) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := R)
        ((moduleFiberIsoOfIso E ι).inv.app X))) t
    rw [moduleFiberIsoOfIso_inv_app_hom] at h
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
      -- The two composites are wrapped in the universe lift, `MulEquiv.toGrpIso` and the functor
      -- of points, which have no rewriting lemmas for applications but reduce definitionally;
      -- `change` states the evaluated naturality square.
      change pointsEquivTensorAutOfIso E ι S (AlgHom.mapValue φ.hom x.down) =
        ω.tensorAutMapValue φ.hom (pointsEquivTensorAutOfIso E ι R x.down)
      exact pointsEquivTensorAutOfIso_mapValue E ι φ.hom x.down)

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
  NatIso.ofComponents
    (fun R ↦ ((pointsEquivTensorAutOfIso E₂ ι₂ R).trans
      (pointsEquivTensorAutOfIso E₁ ι₁ R).symm).toGrpIso)
    (fun {R S} φ ↦ by
      refine GrpCat.hom_ext (MonoidHom.ext fun (g : WithConv (H₂ →ₐ[K] R)) ↦ ?_)
      -- As in `pointsFunctorIsoTensorAutFunctorOfIso`, `change` states the evaluated square.
      change (pointsEquivTensorAutOfIso E₁ ι₁ S).symm
          (pointsEquivTensorAutOfIso E₂ ι₂ S (AlgHom.mapValue φ.hom g)) =
        AlgHom.mapValue φ.hom ((pointsEquivTensorAutOfIso E₁ ι₁ R).symm
          (pointsEquivTensorAutOfIso E₂ ι₂ R g))
      rw [MulEquiv.symm_apply_eq, pointsEquivTensorAutOfIso_mapValue E₁ ι₁,
        MulEquiv.apply_symm_apply]
      exact pointsEquivTensorAutOfIso_mapValue E₂ ι₂ φ.hom g)

/-- **Uniqueness of the Hopf algebra.** Two commutative Hopf algebras `H₁` and `H₂` whose finite
comodules are monoidally equivalent to `C`, compatibly with `ω`, are isomorphic. The isomorphism
is recovered by the full faithfulness of the functor of points from the isomorphism between their
points through the tensor automorphisms of `ω`
(`pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso` and `eq_bialgEquivOfIso_iff`), and it is
compatible with `E₁` and `E₂` (`corestrictIsoOfIso`). -/
noncomputable def bialgEquivOfIso : H₁ ≃ₐc[K] H₂ :=
  CommHopfAlgCat.ofIso (CommHopfAlgCat.isoOfPointsIso
    (H := CommHopfAlgCat.of K H₂) (K := CommHopfAlgCat.of K H₁)
    (pointsFunctorIsoOfIso E₁ ι₁ E₂ ι₂))

private theorem toBialgHom_bialgEquivOfIso : (bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom =
    (CommHopfAlgCat.homOfPointsMap (H := CommHopfAlgCat.of K H₂) (K := CommHopfAlgCat.of K H₁)
      (pointsFunctorIsoOfIso E₁ ι₁ E₂ ι₂).hom).hom := by
  rw [← CommHopfAlgCat.isoOfPointsIso_hom]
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
  set φ := (bialgEquivOfIso E₁ ι₁ E₂ ι₂).toBialgHom
  set y := (ι₂.inv.app X).hom ((ι₁.hom.app X).hom x)
  have hy : (ι₂.hom.app X).hom.baseChange H₂ (1 ⊗ₜ[K] y) =
      (ι₁.hom.app X).hom.baseChange H₂ (1 ⊗ₜ[K] x) := by
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact congrArg (1 ⊗ₜ[K] ·) (SemimoduleCat.hom_inv_apply (ι₂.app X) _)
  -- Compare the automorphisms attached to the universal point of `H₂` and to `φ` at `1 ⊗ ι₁ x`.
  have h := (extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso E₁ ι₁ H₂
      (φ.mapDomain (WithConv.toConv (AlgHom.id K H₂))) X (1 ⊗ₜ[K] x)).symm.trans
    ((congrArg (fun a ↦ (ModuleCat.extendScalarsAlgebraMapIso (S := H₂) (ω.obj X)).hom.hom
      ((a.asIso.hom.hom.app X).hom ((ModuleCat.extendScalarsAlgebraMapIso (ω.obj X)).inv.hom
        ((ι₁.hom.app X).hom.baseChange H₂ (1 ⊗ₜ[K] x)))))
      (pointsEquivTensorAutOfIso_mapDomain_bialgEquivOfIso E₁ ι₁ E₂ ι₂ H₂
        (WithConv.toConv (AlgHom.id K H₂)))).trans
    (hy ▸ extendScalarsAlgebraMapIso_conj_pointsEquivTensorAutOfIso E₂ ι₂ H₂
      (WithConv.toConv (AlgHom.id K H₂)) X (1 ⊗ₜ[K] y)))
  simp only [BialgHom.mapDomain_apply, WithConv.ofConv_toConv, AlgHom.id_comp,
    Comodule.endOfPoint_tmul, one_smul, AlgHom.toLinearMap_id, LinearMap.lTensor_id,
    LinearMap.id_apply, LinearMap.baseChange_eq_lTensor] at h
  -- `h` is stated in `H₂ ⊗ ω X`, a type that the tensor products of the fibre comparisons reach
  -- only up to unfolding, so the swap of factors is applied by `trans` rather than rewritten.
  have h' := congrArg ((ι₂.inv.app X).hom.rTensor H₂) ((TensorProduct.comm K _ _).injective
    ((LinearMap.lTensor_comm _ _).symm.trans (h.trans (LinearMap.lTensor_comm _ _))))
  have hid : (ι₂.inv.app X).hom ∘ₗ (ι₂.hom.app X).hom = LinearMap.id := by
    rw [← SemimoduleCat.hom_comp, Iso.hom_inv_id_app, SemimoduleCat.hom_id]
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, hid, LinearMap.rTensor_id,
    LinearMap.id_apply] at h'
  exact h'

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

end Uniqueness

section Reconstruction

open Limits

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
  [MonoidalCategory C] [BraidedCategory C] [ω.Braided] [LeftRigidCategory C]

/-- **`Spec B` represents `Aut^⊗(ω)`.** For a rigid neutral Tannakian category `C` with fibre
functor `ω`, the functor of points of the reconstructed Hopf algebra
`B = ω.ReconstructionCoalgebra`, lifted to the universe of `C`, is isomorphic to the group functor
`R ↦ Aut^⊗(ω_R)` of monoidal automorphisms of the scalar extensions of `ω`. -/
noncomputable def reconstructionPointsFunctorIso :
    HopfAlgebra.pointsFunctor (R := K) (H := ω.ReconstructionCoalgebra) ⋙
        GrpCat.uliftFunctor.{v, u} ≅ ω.tensorAutFunctor :=
  pointsFunctorIsoTensorAutFunctorOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso
    (hι := inferInstanceAs ω.reconstructionFiberIso.hom.IsMonoidal)

/-- The points of the reconstructed Hopf algebra act through the reconstruction equivalence
and the comparison of fibre functors. -/
theorem reconstructionPointsFunctorIso_hom_app_apply (R : CommAlgCat.{u} K)
    (g : ULift.{v} (WithConv (ω.ReconstructionCoalgebra →ₐ[K] R))) :
    ω.reconstructionPointsFunctorIso.hom.app R g =
      pointsEquivTensorAutOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso R g.down
        (hι := inferInstanceAs ω.reconstructionFiberIso.hom.IsMonoidal) :=
  (rfl)

variable {H : Type u} [CommRing H] [HopfAlgebra K H]
  (E : C ≌ FGComoduleCat.{u, u, u} K H) [E.functor.Monoidal]
  (ι : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K) ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) [hι : NatTrans.IsMonoidal ι.hom]

/-- **Uniqueness of the reconstructed Hopf algebra.** A commutative Hopf algebra `H` with a
monoidal equivalence `E` from `C` to its finite comodules and a monoidal isomorphism `ι` of the
forgetful functor after `E` with `ω` is isomorphic to `B = ω.ReconstructionCoalgebra`, compatibly
with `E` and `ω.reconstructionEquivalence` (`reconstructionCorestrictIso`). -/
noncomputable def reconstructionBialgEquiv : ω.ReconstructionCoalgebra ≃ₐc[K] H :=
  bialgEquivOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso E ι
    (hι₁ := inferInstanceAs ω.reconstructionFiberIso.hom.IsMonoidal)

/-- The isomorphism of reconstructed Hopf algebras is induced by the marked equivalences. -/
theorem reconstructionBialgEquiv_def :
    ω.reconstructionBialgEquiv E ι =
      bialgEquivOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso E ι
        (hι₁ := inferInstanceAs ω.reconstructionFiberIso.hom.IsMonoidal) :=
  (rfl)

/-- The reconstructed Hopf algebra isomorphism is characterized by agreement on the
identifications of points over every commutative value algebra. -/
theorem eq_reconstructionBialgEquiv_iff (φ : ω.ReconstructionCoalgebra →ₐc[K] H) :
    φ = (ω.reconstructionBialgEquiv E ι).toBialgHom ↔
      ∀ (R : CommAlgCat.{u} K) (g : WithConv (H →ₐ[K] R)),
        ω.reconstructionPointsFunctorIso.hom.app R (ULift.up (φ.mapDomain g)) =
          pointsEquivTensorAutOfIso E ι R g := by
  rw [reconstructionBialgEquiv_def]
  refine (eq_bialgEquivOfIso_iff ω.reconstructionEquivalence ω.reconstructionFiberIso E ι φ
    (hι₁ := inferInstanceAs ω.reconstructionFiberIso.hom.IsMonoidal)).trans ?_
  constructor
  · intro h R g
    exact (reconstructionPointsFunctorIso_hom_app_apply ω R
      (ULift.up (φ.mapDomain g))).trans (h R g)
  · intro h R _ _ g
    exact (reconstructionPointsFunctorIso_hom_app_apply ω (CommAlgCat.of K R)
      (ULift.up (φ.mapDomain g))).symm.trans (h (CommAlgCat.of K R) g)

/-- The isomorphism `reconstructionBialgEquiv ω E ι` is compatible with the equivalences: the
reconstruction equivalence followed by corestriction along it is isomorphic to `E`, through the
fibre comparisons. -/
noncomputable def reconstructionCorestrictIso :
    ω.toReconstructionComodule ⋙
        FGComoduleCat.corestrict (reconstructionBialgEquiv ω E ι).toBialgHom.toCoalgHom ≅
      E.functor :=
  corestrictIsoOfIso ω.reconstructionEquivalence ω.reconstructionFiberIso E ι
    (hι₁ := inferInstanceAs ω.reconstructionFiberIso.hom.IsMonoidal)

/-- The components of the comparison with the reconstruction equivalence are the
given fibre comparisons. -/
@[simp]
theorem reconstructionCorestrictIso_hom_app_toLinearMap (X : C) :
    ((ω.reconstructionCorestrictIso E ι).hom.app X).hom.toLinearMap =
      (ι.inv.app X).hom ∘ₗ (ω.reconstructionFiberIso.hom.app X).hom :=
  (rfl)

end Reconstruction

end CategoryTheory.Functor

namespace TauCeti.FGComoduleCat

variable (K : Type u) [Field K] (H : Type u) [CommRing H] [HopfAlgebra K H]

/-- **The reconstruction from comodules returns the Hopf algebra.** For the finite comodules of a
commutative Hopf algebra `H` with their forgetful functor, the reconstructed Hopf algebra is `H`.
-/
noncomputable def moduleFiberFunctorReconstructionBialgEquiv :
    (moduleFiberFunctor K H).ReconstructionCoalgebra ≃ₐc[K] H :=
  (moduleFiberFunctor K H).reconstructionBialgEquiv CategoryTheory.Equivalence.refl
    (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K)))
    (hι := inferInstanceAs (NatTrans.IsMonoidal
      (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K))).hom))

/-- The isomorphism for the fibre functor of finite comodules uses the identity equivalence
of their category. -/
theorem moduleFiberFunctorReconstructionBialgEquiv_def :
    moduleFiberFunctorReconstructionBialgEquiv K H =
      (moduleFiberFunctor K H).reconstructionBialgEquiv CategoryTheory.Equivalence.refl
        (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H) (SemimoduleCat.{u} K)))
        (hι := inferInstanceAs (NatTrans.IsMonoidal
          (Functor.leftUnitor (forget₂ (FGComoduleCat.{u, u, u} K H)
            (SemimoduleCat.{u} K))).hom)) :=
  (rfl)

end TauCeti.FGComoduleCat
