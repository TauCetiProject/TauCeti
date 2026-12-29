/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ScalarExtension
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.LinearAlgebra.Basis.MatrixLinearEquiv
public import TauCeti.LinearAlgebra.FreeModule.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv

/-!
# The general linear group scheme of a finite free module

Let `R` be a commutative ring and `V` a finite free `R`-module. The *general linear group scheme*
`GL(V)` is the affine group scheme over `R` whose points over a commutative `R`-algebra `A` are the
`A`-linear automorphisms of `A ⊗[R] V`. No basis of `V` enters this description.

A basis `b` of `V` with `n` elements identifies `GL(V)` with the matrix group scheme `GLₙ`: a matrix
over `A` acts on `A ⊗[R] V` through the basis `b.baseChange A`. The coordinate Hopf algebra of
`GL(V)` is defined as that of `GLₙ` for one choice of basis. The choice does not matter:
`TauCeti.GeneralLinear.FreeModule.isoOfBasis` identifies `GL(V)` with `GLₙ` through *every* basis,
compatibly with the action of points on `A ⊗[R] V`. All comparisons in this file are determined by
their effect on points, by the Yoneda lemma.

Closed subgroup schemes of `GL(V)`, such as the orthogonal group scheme of a quadratic form on `V`,
are cut out by Hopf ideals of `TauCeti.GeneralLinear.FreeModule.coordinateHopfAlgebra`.

## Main declarations

* `TauCeti.GeneralLinear.pointsMulEquivOfBasis`: the points of `GLₙ` as automorphisms of
  `A ⊗[R] V`, through a basis of `V`.
* `TauCeti.GeneralLinear.FreeModule.coordinateHopfAlgebra` and
  `TauCeti.GeneralLinear.FreeModule.groupScheme`: the group scheme `GL(V)`.
* `TauCeti.GeneralLinear.FreeModule.pointsMulEquiv`: its points over `A` are the automorphisms of
  `A ⊗[R] V`, naturally in `A` (`pointsMulEquiv_mapValue_rTensor`), and
  `TauCeti.GeneralLinear.FreeModule.pointsFunctorIso`: the isomorphism with the functor
  `TauCeti.GeneralLinear.scalarExtensionAutomorphismsFunctor`.
* `TauCeti.GeneralLinear.FreeModule.isoOfBasis`: the comparison with `GLₙ` for a basis.
* `TauCeti.GeneralLinear.FreeModule.congr`: transport along a linear equivalence, which is
  conjugation on points (`autCongr_pointsMulEquiv_comp_congr_hom`) and functorial (`congr_refl`,
  `congr_trans`, `congr_symm`), and `TauCeti.GeneralLinear.FreeModule.groupSchemeCongr`: the
  corresponding isomorphism of group schemes.
* `TauCeti.GeneralLinear.FreeModule.baseChangeIso` and
  `TauCeti.GeneralLinear.FreeModule.groupSchemeBaseChangeIso`: the base change of `GL(V)` along
  `R → K` is `GL(K ⊗[R] V)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, for `GL_V` as the functor of automorphisms of
  the scalar extensions of `V`.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.GeneralLinear

universe u v v' v'' w t

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  {V' : Type v'} [AddCommGroup V'] [Module R V']

/-! ### The points of `GLₙ` through a basis -/

section Basis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- **The points of `GLₙ` act on `A ⊗[R] V` through a basis of `V`**: a point is sent to the
automorphism with its matrix in the basis `b.baseChange A`. -/
noncomputable def pointsMulEquivOfBasis (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) :=
  (pointsMulEquiv n).trans (b.baseChange A).matrixLinearEquiv

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The automorphism attached to a point of `GLₙ` is the action of its matrix through the basis
`b.baseChange A`. -/
theorem pointsMulEquivOfBasis_apply
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    pointsMulEquivOfBasis b A p = (b.baseChange A).matrixLinearEquiv (pointsMulEquiv n p) :=
  (rfl)

/-- **The action through a basis is natural in the value algebra**: the map
`A ⊗[R] V → B ⊗[R] V` induced by `φ : A →ₐ[R] B` intertwines a point over `A` with its image over
`B`. -/
theorem pointsMulEquivOfBasis_mapValue_rTensor {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A))
    (x : A ⊗[R] V) :
    pointsMulEquivOfBasis b B (AlgHom.mapValue (H := coordinateHopfAlgebra R n) φ p)
        (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (pointsMulEquivOfBasis b A p x) := by
  rw [pointsMulEquivOfBasis_apply, pointsMulEquivOfBasis_apply, pointsMulEquiv_mapValue,
    b.rTensor_matrixLinearEquiv_baseChange]

end Basis

/-! ### Comparison of the matrix groups of two bases -/

section Compare

variable {n m : ℕ} (e : V ≃ₗ[R] V') (b : Module.Basis (Fin n) R V)
  (b' : Module.Basis (Fin m) R V')

/-- Points of `GLₙ` and `GLₘ` whose automorphisms are conjugate by `e` still have this property
after changing the value algebra. -/
private theorem pointsMulEquivOfBasis_mapValue_congr
    {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A))
    (h : pointsMulEquivOfBasis b' A x =
      LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquivOfBasis b A y)) :
    pointsMulEquivOfBasis b' B (AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ x) =
      LinearEquiv.autCongr (e.baseChange R B V V')
        (pointsMulEquivOfBasis b B (AlgHom.mapValue (H := coordinateHopfAlgebra R n) φ y)) := by
  refine LinearEquiv.eq_of_forall_apply_rTensor
    (pointsMulEquivOfBasis_mapValue_rTensor b' φ x) ?_
  rw [h]
  exact LinearEquiv.autCongr_baseChange_apply_rTensor e
    (pointsMulEquivOfBasis_mapValue_rTensor b φ y)

/-- For bases of two linearly equivalent modules, the coordinate Hopf algebras of the matrix groups
are isomorphic: both groups have the automorphisms of `A ⊗[R] V'` as points. -/
private noncomputable def isoOfLinearEquiv :
    coordinateHopfAlgebra R n ≅ coordinateHopfAlgebra R m :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ (A ⊗[R] V') ≃ₗ[A] (A ⊗[R] V'))
    (fun A ↦ pointsMulEquivOfBasis b' A)
    (fun A ↦ (pointsMulEquivOfBasis b A).trans (LinearEquiv.autCongr (e.baseChange R A V V')))
    fun φ ↦ pointsMulEquivOfBasis_mapValue_congr e b b' φ.hom

/-- Precomposition with `isoOfLinearEquiv` is conjugation by the linear equivalence. -/
private theorem autCongr_pointsMulEquivOfBasis_comp_isoOfLinearEquiv
    (A : Type w) [CommRing A] [Algebra R A]
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A)) :
    LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquivOfBasis b A
      (toConv (x.ofConv.comp ((isoOfLinearEquiv e b b').hom.hom :
        coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R m)))) =
      pointsMulEquivOfBasis b' A x := by
  unfold isoOfLinearEquiv
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ ↦ pointsMulEquivOfBasis_mapValue_congr e b b' φ.hom) (pointsMulEquivOfBasis b' A)
    (fun y ↦ LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquivOfBasis b A y))
    (fun _ φ ↦ pointsMulEquivOfBasis_mapValue_congr e b b' φ) x

end Compare

/-! ### The general linear group scheme of a module -/

namespace FreeModule

variable [Module.Free R V] [Module.Finite R V] [Module.Free R V'] [Module.Finite R V']

variable (R V) in
/-- **The coordinate Hopf algebra of `GL(V)`**, for a finite free module `V`. Its points over `A`
are the automorphisms of `A ⊗[R] V` (`pointsMulEquiv`), and it is the coordinate Hopf algebra of
`GLₙ` through every basis of `V` (`isoOfBasis`). The points are defined through the basis
`Module.Free.chooseFinBasis`, but do not depend on it. -/
noncomputable def coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  GeneralLinear.coordinateHopfAlgebra R (Fintype.card (Module.Free.ChooseBasisIndex R V))

variable (R V) in
/-- **The general linear group scheme `GL(V)`** of a finite free module. -/
noncomputable abbrev groupScheme :
    Grp (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op (coordinateHopfAlgebra R V))

variable (R V) in
/-- **The points of `GL(V)`** over a commutative `R`-algebra `A` are the `A`-linear automorphisms of
`A ⊗[R] V`. -/
noncomputable def pointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) :=
  pointsMulEquivOfBasis (Module.Free.chooseFinBasis R V) A

/-- **The points of `GL(V)` are natural in the value algebra**: the map `A ⊗[R] V → B ⊗[R] V`
induced by `φ : A →ₐ[R] B` intertwines a point over `A` with its image over `B`. This determines the
image, since `V` spans `B ⊗[R] V` over `B`. -/
theorem pointsMulEquiv_mapValue_rTensor {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (x : A ⊗[R] V) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)
        (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (pointsMulEquiv R V A p x) :=
  pointsMulEquivOfBasis_mapValue_rTensor (Module.Free.chooseFinBasis R V) φ p x

/-- The image of a point of `GL(V)` along `φ : A →ₐ[R] B`, on a vector `v` of `V`. -/
theorem pointsMulEquiv_mapValue_one_tmul {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) (v : V) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p) (1 ⊗ₜ v) =
      φ.toLinearMap.rTensor V (pointsMulEquiv R V A p (1 ⊗ₜ v)) := by
  rw [← pointsMulEquiv_mapValue_rTensor]
  simp

/-- **The points of `GL(V)` are natural in the value algebra**, as elements of the general linear
groups of the scalar extensions of `V`: change of value algebra is `Module.End.mapValueGL`. -/
theorem generalLinearEquiv_symm_pointsMulEquiv_mapValue {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv B (B ⊗[R] V)).symm (pointsMulEquiv R V B
        (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)) =
      Module.End.mapValueGL φ ((LinearMap.GeneralLinearGroup.generalLinearEquiv A
        (A ⊗[R] V)).symm (pointsMulEquiv R V A p)) := by
  refine Units.ext ?_
  rw [Module.End.mapValueGL_coe]
  exact Module.End.eq_mapValue φ _ _ (LinearMap.ext (pointsMulEquiv_mapValue_rTensor φ p))

/-- **The functor of points of `GL(V)` is the functor of automorphisms of the scalar extensions of
`V`** (`TauCeti.GeneralLinear.scalarExtensionAutomorphismsFunctor`). The module is in the universe
of `R`, so that both functors take values in the same category. -/
noncomputable def pointsFunctorIso (V : Type u) [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V] :
    HopfAlgebra.pointsFunctor.{u, u, w} (R := R) (H := coordinateHopfAlgebra R V) ≅
      scalarExtensionAutomorphismsFunctor.{u, u, w} (R := R) (V := V) :=
  NatIso.ofComponents (fun A ↦ ((pointsMulEquiv R V A).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] V)).symm).toGrpIso) fun φ ↦ by
    ext p
    exact (generalLinearEquiv_symm_pointsMulEquiv_mapValue φ.hom p).trans <| Units.ext <|
      (Module.End.mapValueGL_coe φ.hom _).trans (val_mapScalarExtensionAutomorphisms φ _).symm

/-- The forward component of `pointsFunctorIso` sends a point of `GL(V)` to its automorphism of
`A ⊗[R] V`, as an element of the general linear group. -/
@[simp]
theorem pointsFunctorIso_hom_app_apply (V : Type u) [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) A) :
    (pointsFunctorIso V).hom.app A p =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] V)).symm
        (pointsMulEquiv R V A p) :=
  (rfl)

/-- The inverse component of `pointsFunctorIso` sends an element of the general linear group of
`A ⊗[R] V` to the point of `GL(V)` with that automorphism. -/
@[simp]
theorem pointsFunctorIso_inv_app_apply (V : Type u) [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (A : CommAlgCat.{w} R)
    (g : LinearMap.GeneralLinearGroup A (A ⊗[R] V)) :
    (pointsFunctorIso V).inv.app A g =
      (pointsMulEquiv R V A).symm
        (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] V) g) :=
  (rfl)

/-! ### Comparison with `GLₙ` -/

section Basis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- **`GL(V)` in a basis.** For every basis `b` of `V`, the coordinate Hopf algebra of `GLₙ` is
isomorphic to that of `GL(V)`. The isomorphism matches the points with the same action on
`A ⊗[R] V` (`pointsMulEquivOfBasis_comp_isoOfBasis_hom`). -/
noncomputable def isoOfBasis :
    GeneralLinear.coordinateHopfAlgebra R n ≅ coordinateHopfAlgebra R V :=
  isoOfLinearEquiv (.refl R V) b (Module.Free.chooseFinBasis R V)

/-- **The comparison with `GLₙ` preserves the action on `A ⊗[R] V`**: a point of `GL(V)` and the
point of `GLₙ` that it induces through the basis `b` are the same automorphism. -/
@[simp]
theorem pointsMulEquivOfBasis_comp_isoOfBasis_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    pointsMulEquivOfBasis b A (toConv (p.ofConv.comp ((isoOfBasis b).hom.hom :
        GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R V))) =
      pointsMulEquiv R V A p := by
  have h := autCongr_pointsMulEquivOfBasis_comp_isoOfLinearEquiv (.refl R V) b
    (Module.Free.chooseFinBasis R V) A p
  rw [LinearEquiv.baseChange_refl, LinearEquiv.autCongr_refl, MulEquiv.refl_apply] at h
  exact h

/-- **The point of `GL(V)` induced by a matrix**: through the basis `b`, a point of `GLₙ` induces
the point of `GL(V)` with the same action on `A ⊗[R] V`. -/
@[simp]
theorem pointsMulEquiv_comp_isoOfBasis_inv (A : Type w) [CommRing A] [Algebra R A]
    (x : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    pointsMulEquiv R V A (toConv (x.ofConv.comp ((isoOfBasis b).inv.hom :
        coordinateHopfAlgebra R V →ₐ[R] GeneralLinear.coordinateHopfAlgebra R n))) =
      pointsMulEquivOfBasis b A x :=
  (pointsMulEquivOfBasis_comp_isoOfBasis_hom b A _).symm.trans
    (congrArg _ (CommHopfAlgCat.toConv_comp_inv_comp_hom (isoOfBasis b) x))

/-- **`GL(V)` is the matrix group scheme `GLₙ` through every basis** `b` of `V`. -/
noncomputable def groupSchemeIsoOfBasis : groupScheme R V ≅ GeneralLinear.groupScheme R n :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis b).op ≪≫
    eqToIso (groupScheme_def R n).symm

/-- The comparison of group schemes is the spectrum of the comparison of coordinate algebras,
followed by the presentation of `GLₙ` as a spectrum. -/
theorem groupSchemeIsoOfBasis_def :
    groupSchemeIsoOfBasis b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis b).op ≪≫
        eqToIso (groupScheme_def R n).symm :=
  (rfl)

end Basis

/-! ### Transport along linear equivalences -/

section Congr

variable {V'' : Type v''} [AddCommGroup V''] [Module R V''] [Module.Free R V'']
  [Module.Finite R V'']

/-- **Isomorphic modules have isomorphic general linear groups**, on coordinate Hopf algebras. On
points it is conjugation by the linear equivalence (`autCongr_pointsMulEquiv_comp_congr_hom`). -/
noncomputable def congr (e : V ≃ₗ[R] V') : coordinateHopfAlgebra R V ≅ coordinateHopfAlgebra R V' :=
  isoOfLinearEquiv e (Module.Free.chooseFinBasis R V) (Module.Free.chooseFinBasis R V')

/-- **Transport along a linear equivalence is conjugation on points**: a point of `GL(V')` is the
conjugate by `e` of the point of `GL(V)` that it induces. -/
@[simp]
theorem autCongr_pointsMulEquiv_comp_congr_hom (e : V ≃ₗ[R] V') (A : Type w) [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V') (CommAlgCat.of R A)) :
    LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquiv R V A
      (toConv (p.ofConv.comp ((congr e).hom.hom :
        coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V')))) =
      pointsMulEquiv R V' A p :=
  autCongr_pointsMulEquivOfBasis_comp_isoOfLinearEquiv e (Module.Free.chooseFinBasis R V)
    (Module.Free.chooseFinBasis R V') A p

variable (R V) in
/-- Transport along the identity is the identity. -/
@[simp]
theorem congr_refl : congr (.refl R V) = Iso.refl (coordinateHopfAlgebra R V) :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ pointsMulEquiv R V A)
    (fun A ↦ (pointsMulEquiv R V A).injective) fun A p ↦ by
      have h := autCongr_pointsMulEquiv_comp_congr_hom (.refl R V) A p
      rw [LinearEquiv.baseChange_refl, LinearEquiv.autCongr_refl, MulEquiv.refl_apply] at h
      exact h

/-- Transport respects composition of linear equivalences. -/
@[simp]
theorem congr_trans (e : V ≃ₗ[R] V') (e' : V' ≃ₗ[R] V'') :
    congr (e.trans e') = congr e ≪≫ congr e' :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points
    (fun A x ↦ LinearEquiv.autCongr ((e.trans e').baseChange R A V V'') (pointsMulEquiv R V A x))
    (fun A ↦ (MulEquiv.injective _).comp (pointsMulEquiv R V A).injective) fun A p ↦ by
      have h := autCongr_pointsMulEquiv_comp_congr_hom e A
        (toConv (p.ofConv.comp ((congr e').hom.hom :
          coordinateHopfAlgebra R V' →ₐ[R] coordinateHopfAlgebra R V'')))
      rw [autCongr_pointsMulEquiv_comp_congr_hom, LinearEquiv.baseChange_trans,
        ← LinearEquiv.autCongr_trans, MulEquiv.trans_apply,
        ← autCongr_pointsMulEquiv_comp_congr_hom e' A p, ← h]
      -- By definition, restricting `p` along the composite is restricting it twice.
      rfl

/-- The inverse of transport along `e` is transport along `e.symm`. -/
@[simp]
theorem congr_symm (e : V ≃ₗ[R] V') : (congr e).symm = congr e.symm :=
  Iso.ext ((Iso.hom_comp_eq_id (congr e)).1 (by
    rw [← Iso.trans_hom, ← congr_trans, LinearEquiv.self_trans_symm, congr_refl,
      Iso.refl_hom])).symm

/-- **Isomorphic modules have isomorphic general linear group schemes.** -/
noncomputable def groupSchemeCongr (e : V ≃ₗ[R] V') : groupScheme R V ≅ groupScheme R V' :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op

/-- The isomorphism of general linear group schemes is the spectrum of the one of coordinate
algebras. -/
theorem groupSchemeCongr_def (e : V ≃ₗ[R] V') :
    groupSchemeCongr e =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op :=
  (rfl)

variable (R V) in
/-- Transport of group schemes along the identity is the identity. -/
@[simp]
theorem groupSchemeCongr_refl : groupSchemeCongr (.refl R V) = Iso.refl (groupScheme R V) := by
  rw [groupSchemeCongr_def, congr_refl, Iso.refl_symm, Iso.op_refl, Functor.mapIso_refl]

/-- Transport of group schemes respects composition of linear equivalences. -/
@[simp]
theorem groupSchemeCongr_trans (e : V ≃ₗ[R] V') (e' : V' ≃ₗ[R] V'') :
    groupSchemeCongr (e.trans e') = groupSchemeCongr e ≪≫ groupSchemeCongr e' := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, groupSchemeCongr_def, congr_trans,
    Iso.trans_symm, Iso.op_trans, Functor.mapIso_trans]

/-- The inverse of transport of group schemes along `e` is transport along `e.symm`. -/
@[simp]
theorem groupSchemeCongr_symm (e : V ≃ₗ[R] V') :
    (groupSchemeCongr e).symm = groupSchemeCongr e.symm := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, ← congr_symm, ← Functor.mapIso_symm,
    ← Iso.op_symm]

end Congr

/-! ### Base change -/

section BaseChange

section Points

variable {K : Type t} [CommRing K] [Algebra R K]

variable (R V K) in
/-- **The points of the base change of `GL(V)`** along `R → K`, over a `K`-algebra `A`: the points
of `GL(V)` over `A`, read as automorphisms of `A ⊗[K] (K ⊗[R] V)` through the canonical equivalence
with `A ⊗[R] V`. -/
noncomputable def baseChangePointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] :
    HopfAlgebra.points (R := K)
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A) ≃*
      ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) :=
  (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := coordinateHopfAlgebra R V)
      (R := A)).symm.trans <|
    (pointsMulEquiv R V A).trans
      (LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm)

variable {A : Type w} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

/-- The automorphism attached to a point of the base change of `GL(V)` is that of its restriction
to `GL(V)`, conjugated by the canonical equivalence. -/
theorem baseChangePointsMulEquiv_apply
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    baseChangePointsMulEquiv R V K A p =
      LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm
        (pointsMulEquiv R V A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
          (A := coordinateHopfAlgebra R V) (R := A)).symm p)) :=
  (rfl)

/-- **The points of the base change of `GL(V)` are natural in the value algebra.** -/
theorem baseChangePointsMulEquiv_mapValue_rTensor {B : Type*} [CommRing B] [Algebra R B]
    [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A))
    (x : A ⊗[K] (K ⊗[R] V)) :
    baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ p)
        (φ.toLinearMap.rTensor (K ⊗[R] V) x) =
      φ.toLinearMap.rTensor (K ⊗[R] V) (baseChangePointsMulEquiv R V K A p x) := by
  rw [baseChangePointsMulEquiv_apply, baseChangePointsMulEquiv_apply,
    AlgHom.baseChangePointsMulEquiv_symm_mapValue]
  exact LinearEquiv.autCongr_cancelBaseChange_symm_apply_rTensor
    (pointsMulEquiv_mapValue_rTensor (φ.restrictScalars R) _) x

/-- Points of `GL(K ⊗[R] V)` and of the base change of `GL(V)` with the same automorphism still have
the same automorphism after changing the value algebra. -/
private theorem baseChangePointsMulEquiv_mapValue_congr {B : Type*} [CommRing B] [Algebra R B]
    [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V)) (CommAlgCat.of K A))
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A))
    (h : pointsMulEquiv K (K ⊗[R] V) A x = baseChangePointsMulEquiv R V K A y) :
    pointsMulEquiv K (K ⊗[R] V) B
        (AlgHom.mapValue (H := coordinateHopfAlgebra K (K ⊗[R] V)) φ x) =
      baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ y) := by
  refine LinearEquiv.eq_of_forall_apply_rTensor (pointsMulEquiv_mapValue_rTensor φ x) ?_
  rw [h]
  exact baseChangePointsMulEquiv_mapValue_rTensor φ y

end Points

variable (R V) (K : Type max u t) [CommRing K] [Algebra R K]

/-- **Base change of `GL(V)`**: the scalar extension along `R → K` of the coordinate Hopf algebra of
`GL(V)` is that of `GL(K ⊗[R] V)`. The isomorphism matches the points with the same action on
`A ⊗[K] (K ⊗[R] V)` (`baseChangePointsMulEquiv_comp_baseChangeIso_hom`). -/
noncomputable def baseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) ≅
      coordinateHopfAlgebra K (K ⊗[R] V) :=
  CommHopfAlgCat.isoOfPointsTower (S := R)
    (fun A [CommRing A] [Algebra K A] ↦ (A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V)))
    (fun A ↦ pointsMulEquiv K (K ⊗[R] V) A) (fun A ↦ baseChangePointsMulEquiv R V K A)
    baseChangePointsMulEquiv_mapValue_congr

/-- **The base-change isomorphism preserves the action on `A ⊗[K] (K ⊗[R] V)`**: a point of
`GL(K ⊗[R] V)` and the point of the base change of `GL(V)` that it induces are the same
automorphism. -/
@[simp]
theorem baseChangePointsMulEquiv_comp_baseChangeIso_hom (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V))
      (CommAlgCat.of K A)) :
    baseChangePointsMulEquiv R V K A (toConv (p.ofConv.comp ((baseChangeIso R V K).hom.hom :
        CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) →ₐ[K]
          coordinateHopfAlgebra K (K ⊗[R] V)))) =
      pointsMulEquiv K (K ⊗[R] V) A p := by
  unfold baseChangeIso
  exact CommHopfAlgCat.apply_comp_isoOfPointsTower_hom _ _ _
    baseChangePointsMulEquiv_mapValue_congr (pointsMulEquiv K (K ⊗[R] V) A)
    (baseChangePointsMulEquiv R V K A)
    (fun _ ↦ baseChangePointsMulEquiv_mapValue_congr) p

/-- **The point of `GL(K ⊗[R] V)` induced by a point of the base change of `GL(V)`** has the same
action on `A ⊗[K] (K ⊗[R] V)`. -/
@[simp]
theorem pointsMulEquiv_comp_baseChangeIso_inv (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (x : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    pointsMulEquiv K (K ⊗[R] V) A (toConv (x.ofConv.comp ((baseChangeIso R V K).inv.hom :
        coordinateHopfAlgebra K (K ⊗[R] V) →ₐ[K]
          CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)))) =
      baseChangePointsMulEquiv R V K A x :=
  (baseChangePointsMulEquiv_comp_baseChangeIso_hom R V K A _).symm.trans
    (congrArg _ (CommHopfAlgCat.toConv_comp_inv_comp_hom (baseChangeIso R V K) x))

end BaseChange

section GroupSchemeBaseChange

variable (R V) (K : Type u) [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `GL(V)`** along `R → K` is `GL(K ⊗[R] V)`. -/
noncomputable def groupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj (groupScheme R V) ≅
      groupScheme K (K ⊗[R] V) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso (baseChangeIso.{u, v, u} R V K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem groupSchemeBaseChangeIso_def :
    groupSchemeBaseChangeIso R V K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (baseChangeIso.{u, v, u} R V K).symm.op :=
  (rfl)

end GroupSchemeBaseChange

end FreeModule

end TauCeti.GeneralLinear
