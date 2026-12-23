/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.LinearAlgebra.Basis.MatrixLinearEquiv
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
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
  `A ⊗[R] V`, naturally in `A` (`pointsMulEquiv_mapValue_rTensor`).
* `TauCeti.GeneralLinear.FreeModule.isoOfBasis`: the comparison with `GLₙ` for a basis.
* `TauCeti.GeneralLinear.FreeModule.congr`: transport along a linear equivalence, which is
  conjugation on points (`autCongr_pointsMulEquiv_comp_congr_hom`).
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

universe u v v' w t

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
    fun φ x y h ↦ pointsMulEquivOfBasis_mapValue_congr e b b' φ.hom x y h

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
    (fun φ x y h ↦ pointsMulEquivOfBasis_mapValue_congr e b b' φ.hom x y h) (CommAlgCat.of R A) x
    (pointsMulEquivOfBasis b' A)
    (fun y ↦ LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquivOfBasis b A y))
    fun y hy ↦ pointsMulEquivOfBasis_mapValue_congr e b b' x.ofConv _ y hy

end Compare

/-! ### The general linear group scheme of a module -/

namespace FreeModule

variable [Module.Free R V] [Module.Finite R V] [Module.Free R V'] [Module.Finite R V']

variable (R V) in
/-- A basis of a finite free module `V` indexed by `Fin n`. It is only used to define `GL(V)`, which
does not depend on it. Unlike `Module.finBasis`, it does not need the strong rank condition, so `R`
may be the zero ring. -/
private noncomputable def finBasis :
    Module.Basis (Fin (Fintype.card (Module.Free.ChooseBasisIndex R V))) R V :=
  (Module.Free.chooseBasis R V).reindex (Fintype.equivFin _)

variable (R V) in
/-- **The coordinate Hopf algebra of `GL(V)`**, for a finite free module `V`. Its points over `A`
are the automorphisms of `A ⊗[R] V` (`pointsMulEquiv`), and it is the coordinate Hopf algebra of
`GLₙ` through every basis of `V` (`isoOfBasis`). -/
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
  pointsMulEquivOfBasis (finBasis R V) A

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
  pointsMulEquivOfBasis_mapValue_rTensor (finBasis R V) φ p x

/-- The image of a point of `GL(V)` along `φ : A →ₐ[R] B`, on a vector `v` of `V`. -/
theorem pointsMulEquiv_mapValue_one_tmul {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) (v : V) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p) (1 ⊗ₜ v) =
      φ.toLinearMap.rTensor V (pointsMulEquiv R V A p (1 ⊗ₜ v)) := by
  rw [← pointsMulEquiv_mapValue_rTensor]
  simp

/-! ### Comparison with `GLₙ` -/

section Basis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- **`GL(V)` in a basis.** For every basis `b` of `V`, the coordinate Hopf algebra of `GLₙ` is
isomorphic to that of `GL(V)`. The isomorphism matches the points with the same action on
`A ⊗[R] V` (`pointsMulEquivOfBasis_comp_isoOfBasis_hom`). -/
noncomputable def isoOfBasis :
    GeneralLinear.coordinateHopfAlgebra R n ≅ coordinateHopfAlgebra R V :=
  isoOfLinearEquiv (.refl R V) b (finBasis R V)

/-- **The comparison with `GLₙ` preserves the action on `A ⊗[R] V`**: a point of `GL(V)` and the
point of `GLₙ` that it induces through the basis `b` are the same automorphism. -/
@[simp]
theorem pointsMulEquivOfBasis_comp_isoOfBasis_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    pointsMulEquivOfBasis b A (toConv (p.ofConv.comp ((isoOfBasis b).hom.hom :
        GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R V))) =
      pointsMulEquiv R V A p := by
  have h := autCongr_pointsMulEquivOfBasis_comp_isoOfLinearEquiv (.refl R V) b (finBasis R V) A p
  rw [← LinearEquiv.one_eq_refl, LinearEquiv.baseChange_one, LinearEquiv.one_eq_refl,
    LinearEquiv.one_eq_refl, LinearEquiv.autCongr_refl, MulEquiv.refl_apply] at h
  exact h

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

/-- **Isomorphic modules have isomorphic general linear groups**, on coordinate Hopf algebras. On
points it is conjugation by the linear equivalence (`autCongr_pointsMulEquiv_comp_congr_hom`). -/
noncomputable def congr (e : V ≃ₗ[R] V') : coordinateHopfAlgebra R V ≅ coordinateHopfAlgebra R V' :=
  isoOfLinearEquiv e (finBasis R V) (finBasis R V')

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
  autCongr_pointsMulEquivOfBasis_comp_isoOfLinearEquiv e (finBasis R V) (finBasis R V') A p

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

/-- The points of the base change of `GL(V)` over a `K`-algebra given as an object of
`CommAlgCat K`, with its scalars restricted to `R`. -/
private noncomputable def baseChangePointsMulEquivOf (A : CommAlgCat.{w} K) :
    HopfAlgebra.points (R := K)
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) A ≃*
      ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) :=
  letI : Algebra R A := Algebra.compHom A (algebraMap R K)
  letI : IsScalarTower R K A := .of_algebraMap_eq' rfl
  baseChangePointsMulEquiv R V K A

/-- The version of `baseChangePointsMulEquiv_mapValue_congr` for a source algebra in
`CommAlgCat K`. -/
private theorem baseChangePointsMulEquivOf_mapValue_congr {A : CommAlgCat.{w} K} {B : Type*}
    [CommRing B] [Algebra R B] [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V)) A)
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) A)
    (h : pointsMulEquiv K (K ⊗[R] V) A x = baseChangePointsMulEquivOf R V K A y) :
    pointsMulEquiv K (K ⊗[R] V) B
        (AlgHom.mapValue (H := coordinateHopfAlgebra K (K ⊗[R] V)) φ x) =
      baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ y) :=
  letI : Algebra R A := Algebra.compHom A (algebraMap R K)
  letI : IsScalarTower R K A := .of_algebraMap_eq' rfl
  baseChangePointsMulEquiv_mapValue_congr φ x y h

/-- The version of `baseChangePointsMulEquiv_mapValue_congr` for algebras in `CommAlgCat K`. -/
private theorem baseChangePointsMulEquivOf_naturality {A B : CommAlgCat.{w} K} (φ : A ⟶ B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V)) A)
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) A)
    (h : pointsMulEquiv K (K ⊗[R] V) A x = baseChangePointsMulEquivOf R V K A y) :
    pointsMulEquiv K (K ⊗[R] V) B
        (AlgHom.mapValue (H := coordinateHopfAlgebra K (K ⊗[R] V)) φ.hom x) =
      baseChangePointsMulEquivOf R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ.hom y) :=
  letI : Algebra R B := Algebra.compHom B (algebraMap R K)
  letI : IsScalarTower R K B := .of_algebraMap_eq' rfl
  baseChangePointsMulEquivOf_mapValue_congr R V K φ.hom x y h

/-- **Base change of `GL(V)`**: the scalar extension along `R → K` of the coordinate Hopf algebra of
`GL(V)` is that of `GL(K ⊗[R] V)`. The isomorphism matches the points with the same action on
`A ⊗[K] (K ⊗[R] V)` (`baseChangePointsMulEquiv_comp_baseChangeIso_hom`). -/
noncomputable def baseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) ≅
      coordinateHopfAlgebra K (K ⊗[R] V) :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ (A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V)))
    (fun A ↦ pointsMulEquiv K (K ⊗[R] V) A) (baseChangePointsMulEquivOf R V K)
    (baseChangePointsMulEquivOf_naturality R V K)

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
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (baseChangePointsMulEquivOf_naturality R V K) (CommAlgCat.of K A) p
    (pointsMulEquiv K (K ⊗[R] V) A) (baseChangePointsMulEquiv R V K A)
    fun y hy ↦ baseChangePointsMulEquivOf_mapValue_congr R V K
      (A := CommAlgCat.of K (coordinateHopfAlgebra K (K ⊗[R] V))) p.ofConv _ y hy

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
