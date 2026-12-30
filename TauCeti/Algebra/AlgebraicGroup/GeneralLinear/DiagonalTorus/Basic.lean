/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.Group.FreeAbelianCharacter

/-!
# The diagonal torus of the general linear group scheme

The rank-`N` split torus has `A`-points `Fin N → Aˣ`, while the general linear group has
`A`-points `GL (Fin N) A`.  The diagonal embedding

```text
(t₀, …, tₙ₋₁) ↦ diag(t₀, …, tₙ₋₁)
```

is natural in the commutative `R`-algebra `A`.  This file uses full faithfulness of the functor of
points to recover its coordinate Hopf-algebra morphism, then applies relative spectrum to obtain
the group-scheme morphism `TauCeti.GeneralLinear.diagonalTorus`.

The diagonal torus acts on the root subgroup for `εᵢ - εⱼ` with that character.  On
algebra-valued points the pinning equation is

```text
t xᵢⱼ(c) t⁻¹ = xᵢⱼ(tᵢ c tⱼ⁻¹).
```

Thus the split maximal torus and the root subgroups of the worked `GLₙ` construction are linked
by the same equation required of a pinned Chevalley--Demazure group scheme.

## Main declarations

* `TauCeti.GeneralLinear.diagonalTorusPoints`: the diagonal embedding on algebra-valued points.
* `TauCeti.GeneralLinear.diagonalTorusCoordinateMap`: its coordinate Hopf-algebra morphism.
* `TauCeti.GeneralLinear.mapDomain_diagonalTorusCoordinateMap`: precomposition by this morphism is
  the diagonal embedding on points.
* `TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X`: its value on each generic matrix entry.
* `TauCeti.GeneralLinear.map_genericMatrix_diagonalTorusCoordinateMap`: the generic matrix
  restricts to the diagonal matrix of coordinate characters.
* `TauCeti.GeneralLinear.diagonalTorusCoordinateMap_baseChange`: compatibility with scalar
  extension and the canonical coordinate Hopf-algebra base-change isomorphisms.
* `TauCeti.GeneralLinear.diagonalTorus`: the corresponding group-scheme morphism.
* `TauCeti.GeneralLinear.diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv`: the root-character
  conjugation equation.
* `TauCeti.GeneralLinear.diagonalPoint`: the point of `GL_N` given by a diagonal matrix of units,
  without the universe lift of the torus coordinates.
* `TauCeti.GeneralLinear.diagonalTorusPoints_eq_diagonalPoint`: diagonal-torus points are the
  diagonal points of their coordinates.
* `TauCeti.GeneralLinear.schemePointsMulEquiv_diagonalTorus`: on scheme-valued points, composing
  with the diagonal torus morphism is the diagonal matrix of the coordinates.
* `TauCeti.GeneralLinear.tupleCocharacter`: the homomorphism `x ↦ ∑ xₐ νₐ` on the characters of the
  diagonal torus that a tuple `ν` defines.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3.
* The points-map, natural-transformation, coordinate-morphism, and relative-spectrum
  constructions are adapted from the formal template in
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Subgroup`.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.GeneralLinear

universe u w w'

variable {R : Type u} [CommRing R] {N : ℕ}

/-- Restrict a same-universe coordinate family on `ULift (Fin N)` to the canonical copy of
`Fin N`.  The universe lift is required only by the current same-universe group-scheme API. -/
def diagonalTorusCoordinates {A : Type w} [Monoid A] :
    (ULift.{u} (Fin N) → Aˣ) →* (Fin N → Aˣ) where
  toFun t i := t (ULift.up i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restricting a universe-lifted coordinate family evaluates it at the canonical lift. -/
@[simp]
theorem diagonalTorusCoordinates_apply {A : Type w} [Monoid A]
    (t : ULift.{u} (Fin N) → Aˣ) (i : Fin N) :
    diagonalTorusCoordinates t i = t (ULift.up i) :=
  (rfl)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The diagonal-torus homomorphism on `A`-points.  Under the split-torus and general-linear
points equivalences it is the diagonal embedding
`Matrix.GeneralLinearGroup.diagonal : (Fin N → Aˣ) →* GL (Fin N) A`. -/
noncomputable def diagonalTorusPoints :
    WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R N →ₐ[R] A) :=
  (pointsMulEquiv (R := R) (A := A) N).symm.toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.diagonal (R := A)).comp
      ((diagonalTorusCoordinates (N := N) (A := A)).comp
        (SplitTorus.pointsMulEquiv (R := R) (A := A)).toMonoidHom))

/-- Reading the image of a split-torus point as an invertible matrix gives the diagonal matrix
whose diagonal entries are the coordinates of that point. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side, so `simpNF`
-- rejects this higher-level equation as not being in normal form.
theorem pointsMulEquiv_diagonalTorusPoints
    (f : WithConv
      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    pointsMulEquiv N (diagonalTorusPoints f) =
      Matrix.GeneralLinearGroup.diagonal (diagonalTorusCoordinates (SplitTorus.pointsMulEquiv
          f)) := by
  simp [diagonalTorusPoints]

/-- The diagonal-torus homomorphism on points is injective. -/
theorem diagonalTorusPoints_injective :
    Function.Injective (diagonalTorusPoints (R := R) (N := N) (A := A)) := by
  intro f g h
  have hdiag :
      Matrix.GeneralLinearGroup.diagonal (diagonalTorusCoordinates (SplitTorus.pointsMulEquiv f)) =
        Matrix.GeneralLinearGroup.diagonal (diagonalTorusCoordinates
            (SplitTorus.pointsMulEquiv g)) := by
    rw [← pointsMulEquiv_diagonalTorusPoints, ← pointsMulEquiv_diagonalTorusPoints, h]
  have hcoordinates := Matrix.GeneralLinearGroup.diagonal_injective hdiag
  apply (SplitTorus.pointsMulEquiv (R := R) (A := A)).injective
  funext i
  simpa only [diagonalTorusCoordinates, MonoidHom.coe_mk, OneHom.coe_mk, ULift.up_down] using
    congrFun hcoordinates i.down

variable {B : Type w'} [CommRing B] [Algebra R B]

/-- The diagonal embedding is natural in the value algebra. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side, so `simpNF`
-- rejects this higher-level equation as not being in normal form.
theorem mapValue_diagonalTorusPoints (phi : A →ₐ[R] B)
    (f : WithConv
      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R N) phi (diagonalTorusPoints f) =
      diagonalTorusPoints
        (AlgHom.mapValue
          (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) phi f) := by
  apply (pointsMulEquiv (R := R) (A := B) N).injective
  rw [pointsMulEquiv_mapValue N phi (diagonalTorusPoints f),
    pointsMulEquiv_diagonalTorusPoints, pointsMulEquiv_diagonalTorusPoints, map_diagGL]
  exact congrArg Matrix.GeneralLinearGroup.diagonal
    (funext fun i ↦ (SplitTorus.pointsMulEquiv_mapValue phi f (ULift.up i)).symm)

/-- The point of `GL_N` with values in `A` given by the invertible diagonal matrix with entries
`t`. -/
noncomputable def diagonalPoint (t : Fin N → Aˣ) :
    WithConv (coordinateHopfAlgebra R N →ₐ[R] A) :=
  (pointsMulEquiv N).symm (Matrix.GeneralLinearGroup.diagonal t)

/-- `diagonalPoint t` is the point of the invertible diagonal matrix
`Matrix.GeneralLinearGroup.diagonal t`. -/
theorem diagonalPoint_def (t : Fin N → Aˣ) :
    diagonalPoint (R := R) t = (pointsMulEquiv N).symm (Matrix.GeneralLinearGroup.diagonal t) :=
  (rfl)

/-- Read as an invertible matrix through `pointsMulEquiv`, `diagonalPoint t` is
`Matrix.GeneralLinearGroup.diagonal t`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side, and
-- `pointToGeneralLinear_diagonalPoint` is the `simp` form.
theorem pointsMulEquiv_diagonalPoint (t : Fin N → Aˣ) :
    pointsMulEquiv N (diagonalPoint (R := R) t) = Matrix.GeneralLinearGroup.diagonal t :=
  MulEquiv.apply_symm_apply _ _

/-- Read as an invertible matrix, `diagonalPoint t` is `Matrix.GeneralLinearGroup.diagonal t`. -/
@[simp]
theorem pointToGeneralLinear_diagonalPoint (t : Fin N → Aˣ) :
    pointToGeneralLinear N (diagonalPoint (R := R) t) = Matrix.GeneralLinearGroup.diagonal t := by
  rw [← pointsMulEquiv_apply, pointsMulEquiv_diagonalPoint]

/-- The diagonal point of the constant family `1` is the identity point. -/
@[simp]
theorem diagonalPoint_one : diagonalPoint (R := R) (1 : Fin N → Aˣ) = 1 := by
  rw [diagonalPoint_def, map_one, map_one]

/-- Diagonal points multiply entrywise. -/
@[simp]
theorem diagonalPoint_mul (s t : Fin N → Aˣ) :
    diagonalPoint (R := R) (s * t) = diagonalPoint s * diagonalPoint t := by
  rw [diagonalPoint_def, diagonalPoint_def, diagonalPoint_def, map_mul, map_mul]

/-- The inverse of a diagonal point is the diagonal point of the entrywise inverses. -/
@[simp]
theorem diagonalPoint_inv (t : Fin N → Aˣ) :
    diagonalPoint (R := R) t⁻¹ = (diagonalPoint t)⁻¹ := by
  rw [diagonalPoint_def, diagonalPoint_def, map_inv, map_inv]

/-- A diagonal point determines its diagonal entries. -/
theorem diagonalPoint_injective :
    Function.Injective (diagonalPoint (R := R) (N := N) (A := A)) :=
  (pointsMulEquiv N).symm.injective.comp Matrix.GeneralLinearGroup.diagonal_injective

/-- The diagonal-torus point of a split-torus point `f` is the diagonal point of the coordinates
of `f`. -/
theorem diagonalTorusPoints_eq_diagonalPoint
    (f : WithConv
      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    diagonalTorusPoints f =
      diagonalPoint (diagonalTorusCoordinates (SplitTorus.pointsMulEquiv f)) := by
  apply (pointsMulEquiv (R := R) (A := A) N).injective
  rw [pointsMulEquiv_diagonalTorusPoints, pointsMulEquiv_diagonalPoint]

/-- The generic matrix evaluated at `diagonalPoint t` is the diagonal matrix with entries `t`. -/
@[simp]
theorem map_genericMatrix_diagonalPoint (t : Fin N → Aˣ) :
    (genericMatrix R N).map (diagonalPoint (R := R) t).ofConv =
      Matrix.diagonal fun i ↦ (t i : A) := by
  rw [map_genericMatrix_eq_coe_pointToGeneralLinear, toConv_ofConv,
    pointToGeneralLinear_diagonalPoint, Matrix.GeneralLinearGroup.coe_diagonal_apply]

/-- Diagonal points are natural in the value algebra. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side, so `simpNF`
-- rejects this higher-level equation as not being in normal form.
theorem mapValue_diagonalPoint (phi : A →ₐ[R] B) (t : Fin N → Aˣ) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R N) phi (diagonalPoint t) =
      diagonalPoint fun i ↦ Units.map (phi : A →+* B) (t i) := by
  rw [diagonalPoint_def, diagonalPoint_def, mapValue_pointsMulEquiv_symm_apply, map_diagGL]

/-- Conjugation by a diagonal-torus point acts on the root subgroup for `εᵢ - εⱼ` by
the corresponding character `t ↦ tᵢ tⱼ⁻¹`. -/
theorem diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv {i j : Fin N} (hij : i ≠ j)
    (t : WithConv
      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A))
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    diagonalTorusPoints t * rootSubgroupPoints hij c * (diagonalTorusPoints t)⁻¹ =
      rootSubgroupPoints hij
        ((AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).symm <|
          Multiplicative.ofAdd
            ((SplitTorus.pointsMulEquiv (R := R) (A := A) t (ULift.up i) : A) *
              Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv c) *
              (((SplitTorus.pointsMulEquiv (R := R) (A := A) t
                (ULift.up j))⁻¹ : Aˣ) : A))) := by
  apply (pointsMulEquiv (R := R) (A := A) N).injective
  rw [map_mul, map_mul, map_inv, pointsMulEquiv_diagonalTorusPoints,
    pointsMulEquiv_rootSubgroupPoints, pointsMulEquiv_rootSubgroupPoints]
  rw [MulEquiv.apply_symm_apply]
  simpa only [diagonalTorusCoordinates, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using
    diagGL_mul_transvectionUnit_mul_inv hij
      (diagonalTorusCoordinates (SplitTorus.pointsMulEquiv t))
      (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv c))

end Points

section Functor

/-- The natural transformation of group-valued functors whose component sends a coordinate
family of units to the corresponding diagonal invertible matrix. -/
noncomputable def diagonalTorusPointsMap :
    HopfAlgebra.pointsFunctor
        (R := R)
        (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R N) where
  app A := GrpCat.ofHom (diagonalTorusPoints (A := A))
  naturality _ _ phi := by
    ext f
    exact (mapValue_diagonalTorusPoints phi.hom f).symm

/-- The component of the natural diagonal-torus map at a value algebra is
`diagonalTorusPoints`. -/
@[simp]
theorem diagonalTorusPointsMap_app (A : CommAlgCat.{w} R) :
    (diagonalTorusPointsMap (R := R) (N := N)).app A =
      GrpCat.ofHom diagonalTorusPoints :=
  (rfl)

end Functor

section Scheme

/-- The coordinate morphism of the diagonal torus, recovered from its natural action on points.
Its direction is opposite to the represented group-scheme morphism. -/
noncomputable def diagonalTorusCoordinateMap :
    coordinateHopfAlgebra R N ⟶
      _root_.CommHopfAlgCat.of R
        (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) :=
  CommHopfAlgCat.homOfPointsMap
    (H := _root_.CommHopfAlgCat.of R
      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))))
    (K := coordinateHopfAlgebra R N)
    (diagonalTorusPointsMap.{u, u} (R := R) (N := N))

/-- Precomposition by the diagonal-torus coordinate morphism is the previously constructed
natural map on convolution points. -/
theorem mapPointsFunctor_diagonalTorusCoordinateMap :
    (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (diagonalTorusCoordinateMap (R := R) (N := N)) :
      HopfAlgebra.pointsFunctor
          (R := R)
          (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) ⟶
        HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R N)) =
      (diagonalTorusPointsMap.{u, u} (R := R) (N := N) :
        HopfAlgebra.pointsFunctor
            (R := R)
            (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) ⟶
          HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R N)) :=
  CommHopfAlgCat.mapPointsFunctor_homOfPointsMap _

/-- On every value algebra, the map induced by the diagonal-torus coordinate morphism is
`diagonalTorusPoints`. -/
@[simp]
theorem mapPointsFunctor_diagonalTorusCoordinateMap_app
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points
      (R := R)
      (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor
      (diagonalTorusCoordinateMap (R := R) (N := N))).app A f =
      diagonalTorusPoints f := by
  -- Transport the same-universe computation at the generic point `id_K` to `f` by naturality.
  let K := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))
  let p : WithConv (K →ₐ[R] K) := toConv (AlgHom.id R K)
  have hp :
      (CommHopfAlgCat.Hom.mapPointsFunctor
        (diagonalTorusCoordinateMap (R := R) (N := N))).app (CommAlgCat.of R K) p =
        diagonalTorusPoints p := by
    rw [mapPointsFunctor_diagonalTorusCoordinateMap, diagonalTorusPointsMap_app]
    exact GrpCat.ofHom_apply diagonalTorusPoints p
  have hfp : AlgHom.mapValue (H := K) f.ofConv p = f := by
    simp only [AlgHom.mapValue_apply, p, AlgHom.comp_id, WithConv.toConv_ofConv]
  have hnat :
      AlgHom.mapValue (H := coordinateHopfAlgebra R N) f.ofConv
          ((CommHopfAlgCat.Hom.mapPointsFunctor
            (diagonalTorusCoordinateMap (R := R) (N := N))).app (CommAlgCat.of R K) p) =
        (CommHopfAlgCat.Hom.mapPointsFunctor
          (diagonalTorusCoordinateMap (R := R) (N := N))).app A
            (AlgHom.mapValue (H := K) f.ofConv p) := by
    have h := DFunLike.congr_fun
      (BialgHom.mapValue_mapDomain
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom f.ofConv).symm p
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at h
    exact h
  rw [← hfp, ← hnat, hp, mapValue_diagonalTorusPoints]

/-- **Precomposition by the diagonal-torus coordinate morphism** sends a point of the split torus to
the point of `GL_N` given by the diagonal matrix of its coordinates. -/
theorem mapDomain_diagonalTorusCoordinateMap {A : Type w} [CommRing A] [Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    BialgHom.mapDomain (diagonalTorusCoordinateMap (R := R) (N := N)).hom f =
      diagonalTorusPoints f :=
  (BialgHom.mapDomain_apply _ f).trans <|
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply diagonalTorusCoordinateMap (.of R A)
      f).symm.trans (mapPointsFunctor_diagonalTorusCoordinateMap_app (.of R A) f)

/-- The diagonal-torus coordinate morphism sends a generic matrix entry to the corresponding
coordinate character on the diagonal, and to zero off the diagonal. -/
@[simp]
theorem diagonalTorusCoordinateMap_X (i j : Fin N) :
    (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (coordinateHopfAlgebraAlgEquiv R N
          (coordinateRingMap R N (MvPolynomial.X (i, j)))) =
      if i = j then
        MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1
      else 0 := by
  let K := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))
  let p : WithConv (K →ₐ[R] K) := toConv (AlgHom.id R K)
  have hpoints := mapPointsFunctor_diagonalTorusCoordinateMap_app
    (R := R) (N := N) (CommAlgCat.of R K) p
  have heval := congrArg
    (fun q : WithConv (coordinateHopfAlgebra R N →ₐ[R] K) ↦ q.ofConv
      (coordinateHopfAlgebraAlgEquiv R N
        (coordinateRingMap R N (MvPolynomial.X (i, j))))) hpoints
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at heval
  have hdiag := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin N) K ↦ g i j)
      (pointsMulEquiv_diagonalTorusPoints p)
  rw [pointsMulEquiv_apply, pointToGeneralLinear_apply,
      Matrix.GeneralLinearGroup.coe_diagonal_apply_apply,
    diagonalTorusCoordinates_apply, SplitTorus.pointsMulEquiv_apply_coe] at hdiag
  have h := heval.trans hdiag
  dsimp only [p, WithConv.toConv_ofConv, AlgHom.id_apply] at h
  exact h

/-- The generic matrix restricts to the diagonal matrix of the coordinate characters. -/
-- Match the mapped matrix before simplifying the coordinate morphism's coercion.
@[simp↓]
theorem map_genericMatrix_diagonalTorusCoordinateMap :
    (genericMatrix R N).map (diagonalTorusCoordinateMap (R := R) (N := N)).hom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1 := by
  ext i j : 1
  rw [Matrix.map_apply, genericMatrix_apply, Matrix.diagonal_apply]
  exact diagonalTorusCoordinateMap_X (R := R) i j

/-- **The diagonal-torus coordinate morphism commutes with base change.** After identifying the
base changes of the general-linear and split-torus coordinate Hopf algebras with their direct
constructions over the new base, scalar extension of the diagonal embedding is the diagonal
embedding over the new base. -/
theorem diagonalTorusCoordinateMap_baseChange
    (R K : Type u) [CommRing R] [CommRing K] [Algebra R K] :
    (coordinateHopfAlgebraBaseChangeIso R K N).inv ≫
        CommHopfAlgCat.baseChangeMap (diagonalTorusCoordinateMap (R := R) (N := N)) ≫
        (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R K
          (SplitTorus.characterGroup (ULift.{u} (Fin N)))).hom =
      diagonalTorusCoordinateMap (R := K) (N := N) := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply coordinateHopfAlgebra_bialgHom_ext K N
  intro i j
  rw [coordinateHopfAlgebraBaseChangeMap_X]
  rw [DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply,
    diagonalTorusCoordinateMap_X, diagonalTorusCoordinateMap_X]
  split_ifs <;> simp

/-- The diagonal torus of `GLₙ`, as a morphism from the rank-`N` split torus group scheme. -/
noncomputable def diagonalTorus :
    SplitTorus.groupScheme R (ULift.{u} (Fin N)) ⟶ groupScheme R N :=
  eqToHom
      (DiagonalizableGroup.groupScheme_def R
        (SplitTorus.characterGroup (ULift.{u} (Fin N)))) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
      (diagonalTorusCoordinateMap (R := R) (N := N)).op ≫
    eqToHom (groupScheme_def R N).symm

/-- The diagonal torus is relative spectrum applied contravariantly to its coordinate morphism,
transported across the named presentations of the split torus and general linear group. -/
theorem diagonalTorus_def :
    diagonalTorus (R := R) (N := N) =
      eqToHom
          (DiagonalizableGroup.groupScheme_def R
            (SplitTorus.characterGroup (ULift.{u} (Fin N)))) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (diagonalTorusCoordinateMap (R := R) (N := N)).op ≫
        eqToHom (groupScheme_def R N).symm := by
  unfold diagonalTorus
  rfl

section SchemePoints

variable (A : Type u) [CommRing A] [Algebra R A]

private lemma groupSchemePointsMulEquiv_comp_diagonalTorus
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (SplitTorus.groupScheme R (ULift.{u} (Fin N))).X) :
    p ≫ (diagonalTorus (R := R) (N := N)).hom.hom =
      groupSchemePointMulEquiv N A
        (diagonalTorusPoints
          (DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A)
            (SplitTorus.characterGroup (ULift.{u} (Fin N))) p)) := by
  let q := DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A)
    (SplitTorus.characterGroup (ULift.{u} (Fin N))) p
  have hmap : AlgebraicGeometry.Spec.mapMulEquiv
      ((CommHopfAlgCat.Hom.mapPointsFunctor
        (diagonalTorusCoordinateMap (R := R) (N := N))).app (CommAlgCat.of R A) q) =
      AlgebraicGeometry.Spec.mapMulEquiv q ≫
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (diagonalTorusCoordinateMap (R := R) (N := N)).op).hom.hom :=
    CommHopfAlgCat.mapMulEquiv_mapDomain (CommAlgCat.of R A)
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom q
  rw [mapPointsFunctor_diagonalTorusCoordinateMap_app] at hmap
  apply Over.OverMorphism.ext
  rw [groupSchemePointMulEquiv_apply_left, Over.comp_left]
  unfold diagonalTorus
  -- Taking the underlying morphism of schemes distributes over composition definitionally, but
  -- `Grp (Over _)` has no rewrite lemma stating it, so the distribution is made explicit here.
  rw [show ((eqToHom (DiagonalizableGroup.groupScheme_def R
        (SplitTorus.characterGroup (ULift.{u} (Fin N)))) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (diagonalTorusCoordinateMap (R := R) (N := N)).op ≫
        eqToHom (groupScheme_def R N).symm)).hom.hom.left =
      (eqToHom (DiagonalizableGroup.groupScheme_def R
        (SplitTorus.characterGroup (ULift.{u} (Fin N))))).hom.hom.left ≫
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (diagonalTorusCoordinateMap (R := R) (N := N)).op).hom.hom.left ≫
        (eqToHom (groupScheme_def R N).symm).hom.hom.left from rfl]
  rw [DiagonalizableGroup.eqToHom_hom_hom_left, DiagonalizableGroup.eqToHom_hom_hom_left]
  change p.left ≫ eqToHom (DiagonalizableGroup.groupScheme_X_left R
      (SplitTorus.characterGroup (ULift.{u} (Fin N)))) ≫
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
        (diagonalTorusCoordinateMap (R := R) (N := N)).op).hom.hom.left ≫
      eqToHom (groupScheme_X_left R N).symm =
    (AlgebraicGeometry.Spec.mapMulEquiv (diagonalTorusPoints q)).left ≫
      eqToHom (groupScheme_X_left R N).symm
  rw [← Category.assoc p.left,
    DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp]
  -- The source of the composite is displayed through its over-category wrapper after the
  -- preceding transport; restate the two spectrum maps at their definitionally equal schemes.
  change Spec.map (CommRingCat.ofHom q.ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom.toRingHom) ≫
      eqToHom (groupScheme_X_left R N).symm =
    Spec.map (CommRingCat.ofHom (diagonalTorusPoints q).ofConv.toRingHom) ≫
      eqToHom (groupScheme_X_left R N).symm
  have hmapLeft :
      (AlgebraicGeometry.Spec.mapMulEquiv (diagonalTorusPoints q)).left =
        (AlgebraicGeometry.Spec.mapMulEquiv q).left ≫
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
            (diagonalTorusCoordinateMap (R := R) (N := N)).op).hom.hom.left :=
    congrArg Over.Hom.left hmap
  change Spec.map (CommRingCat.ofHom (diagonalTorusPoints q).ofConv.toRingHom) =
    Spec.map (CommRingCat.ofHom q.ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom.toRingHom) at hmapLeft
  rw [← Category.assoc, ← hmapLeft]

/-- **The diagonal torus on scheme-valued points**: composing an `A`-point of the split torus
with the diagonal torus morphism gives the diagonal invertible matrix whose diagonal entries are
the coordinates of that point. -/
@[simp]
theorem schemePointsMulEquiv_diagonalTorus
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (SplitTorus.groupScheme R (ULift.{u} (Fin N))).X) :
    schemePointsMulEquiv N A (p ≫ (diagonalTorus (R := R) (N := N)).hom.hom) =
      Matrix.GeneralLinearGroup.diagonal (diagonalTorusCoordinates
          (SplitTorus.schemePointsMulEquiv (R := R) (A := A) p)) := by
  let q := DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A)
    (SplitTorus.characterGroup (ULift.{u} (Fin N))) p
  have hTorus : SplitTorus.schemePointsMulEquiv (R := R) (A := A) p =
      SplitTorus.pointsMulEquiv q := by
    ext i
    exact (SplitTorus.schemePointsMulEquiv_apply_coe p i).trans
      (SplitTorus.pointsMulEquiv_apply_coe q i).symm
  rw [groupSchemePointsMulEquiv_comp_diagonalTorus, schemePointsMulEquiv_groupSchemePointMulEquiv,
    hTorus, pointsMulEquiv_diagonalTorusPoints]

end SchemePoints

end Scheme

section TupleCocharacter

variable {n : ℕ} {M : Type*} [AddCommGroup M]

/-- The homomorphism `x ↦ ∑ xₐ νₐ` on the characters `x = (x₀, …, xₙ₋₁)` of the diagonal torus of
`GLₙ` that a tuple `ν` in an additive group defines. For an integral tuple it is the cocharacter
`t ↦ diag(t ^ ν₀, …, t ^ νₙ₋₁)`, and for a rational tuple a rational cocharacter. -/
noncomputable def tupleCocharacter (ν : Fin n → M) :
    Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative M :=
  freeAbelianCharEquiv.symm fun a : ULift.{u} (Fin n) ↦ Multiplicative.ofAdd (ν a.down)

/-- The value of the homomorphism of `ν` at the character `x` is `∑ xₐ νₐ`. -/
theorem toAdd_tupleCocharacter (ν : Fin n → M) (x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
    (tupleCocharacter ν x).toAdd = ∑ a, x.toAdd (ULift.up a) • ν a := by
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [tupleCocharacter, freeAbelianCharEquiv_symm_apply_ofAdd,
    Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _, toAdd_prod]
  exact (Equiv.sum_comp Equiv.ulift.symm fun a : ULift.{u} (Fin n) ↦ x a • ν a.down).symm

/-- The value of the homomorphism of `ν` at the `a`-th coordinate character is `νₐ`. -/
@[simp]
theorem tupleCocharacter_ofAdd_single (ν : Fin n → M) (a : ULift.{u} (Fin n)) :
    tupleCocharacter ν (Multiplicative.ofAdd (Finsupp.single a 1)) =
      Multiplicative.ofAdd (ν a.down) :=
  freeAbelianCharEquiv_symm_apply_ofAdd_single _ a

end TupleCocharacter

end TauCeti.GeneralLinear
