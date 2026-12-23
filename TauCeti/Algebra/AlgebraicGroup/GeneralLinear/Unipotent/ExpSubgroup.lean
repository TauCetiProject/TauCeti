/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.OneParameter
public import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# The one-parameter subgroup `𝔾ₐ → GLₙ` of a nilpotent matrix

Over a commutative `ℚ`-algebra `R`, a nilpotent matrix `X` defines the homomorphism of affine
group schemes

`t ↦ exp (t X) : 𝔾ₐ → GLₙ`.

On the `A`-points of `𝔾ₐ`, the additive group of an `R`-algebra `A`, it sends `t` to the value
at `t` of the polynomial matrix `exp (T X)` of
`TauCeti.GeneralLinear.nilpotentOneParameterCoordinateMap`. This needs no `ℚ`-algebra structure
on `A`, since the factorials are inverted in `R`; when `A` carries one, the value is the finite
exponential `exp (t X)` computed in `A`. The natural family of point maps determines a coordinate
Hopf-algebra morphism `O(GLₙ) → O(𝔾ₐ)` by full faithfulness of the functor of points, as for the
root subgroups `TauCeti.GeneralLinear.rootSubgroupCoordinateMap`, where `X` is an elementary
matrix `Eᵢⱼ` with `i ≠ j`, so that `exp (t Eᵢⱼ) = 1 + t Eᵢⱼ`.

These one-parameter subgroups generate the subgroup schemes of `GLₙ` attached to families of
nilpotent matrices, such as the group scheme of inner automorphisms of a Lie algebra.

## Main definitions

* `TauCeti.GeneralLinear.nilpotentExpPoints`: the homomorphism on `A`-points, from the additive
  group of `A` to `GL n A`.
* `TauCeti.GeneralLinear.nilpotentExpCoordinateMap`: the coordinate Hopf-algebra morphism
  `O(GLₙ) → O(𝔾ₐ)`.

## Main results

* `TauCeti.GeneralLinear.pointsMulEquiv_nilpotentExpPoints`: over a `ℚ`-algebra `A`, the
  homomorphism on points is `t ↦ exp (t X)`.
* `TauCeti.GeneralLinear.mapValue_nilpotentExpPoints`: it is natural in the value algebra.
* `TauCeti.GeneralLinear.mapDomain_nilpotentExpCoordinateMap`: precomposition by the coordinate
  morphism is the homomorphism on points.
* `TauCeti.GeneralLinear.equivPolynomial_nilpotentExpCoordinateMap`: under `O(𝔾ₐ) ≃ R[X]`, the
  coordinate morphism is the polynomial curve `nilpotentOneParameterCoordinateMap`.
* `TauCeti.GeneralLinear.toIdeal_le_ker_nilpotentExpCoordinateMap_iff`: a closed subgroup scheme
  of `GLₙ` contains the one-parameter subgroup exactly when it contains the point `exp X`.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.3.
* J. S. Milne, *Algebraic Groups* (2017), §14.c.
-/

public section

open CategoryTheory WithConv
open scoped Polynomial

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] [Algebra ℚ R] {n : ℕ} {X : Matrix (Fin n) (Fin n) R}

section Points

variable {A : Type w} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- The homomorphism on `A`-points of the one-parameter subgroup `t ↦ exp (t X)`: it sends the
`A`-point `t` of `𝔾ₐ` to the value at `t` of the polynomial exponential curve of `X`. -/
noncomputable def nilpotentExpPoints (hX : IsNilpotent X) :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R n →ₐ[R] A) where
  toFun F := toConv ((Polynomial.aeval (Multiplicative.toAdd
    (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) F))).comp
      (nilpotentOneParameterCoordinateMap n hX))
  map_one' := by
    -- The exponential formula needs a `ℚ`-algebra structure on `A`; it is induced from `R`.
    let : Algebra ℚ A := ((algebraMap R A).comp (algebraMap ℚ R)).toAlgebra
    rw [map_one, toAdd_one, toConv_aeval_comp_nilpotentOneParameterCoordinateMap, ofAdd_zero,
      map_one, ← pointsMulEquiv_symm_apply, map_one]
  map_mul' F G := by
    let : Algebra ℚ A := ((algebraMap R A).comp (algebraMap ℚ R)).toAlgebra
    simp only [map_mul, toAdd_mul, toConv_aeval_comp_nilpotentOneParameterCoordinateMap,
      ofAdd_add, ← pointsMulEquiv_symm_apply]

/-- The homomorphism on points evaluates the polynomial exponential curve at the parameter. -/
theorem nilpotentExpPoints_apply (hX : IsNilpotent X)
    (F : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    nilpotentExpPoints hX F =
      toConv ((Polynomial.aeval (Multiplicative.toAdd
        (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) F))).comp
          (nilpotentOneParameterCoordinateMap n hX)) :=
  (rfl)

/-- **On `ℚ`-algebra-valued points, the one-parameter subgroup is `t ↦ exp (t X)`.** It is a
pre-`simp` lemma, so that it fires before `TauCeti.GeneralLinear.pointsMulEquiv_apply` unfolds the
left-hand side. -/
@[simp↓]
theorem pointsMulEquiv_nilpotentExpPoints [Algebra ℚ A] (hX : IsNilpotent X)
    (F : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv n (nilpotentExpPoints hX F) =
      expSMulHom A (hX.map (algebraMap R A).mapMatrix)
        (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) F) := by
  rw [nilpotentExpPoints_apply, toConv_aeval_comp_nilpotentOneParameterCoordinateMap n hX,
    ofAdd_toAdd, ← pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]

/-- On `R`-valued points, the one-parameter subgroup sends the parameter `t` to `exp (t X)`. -/
theorem pointsMulEquiv_nilpotentExpPoints_self (hX : IsNilpotent X)
    (F : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] R)) :
    pointsMulEquiv n (nilpotentExpPoints hX F) =
      expSMulHom R hX (AdditiveGroup.gaPointsMulEquiv (R := R) (A := R) F) := by
  simp

/-- The one-parameter subgroup is natural in the value algebra. -/
theorem mapValue_nilpotentExpPoints (φ : A →ₐ[R] B) (hX : IsNilpotent X)
    (F : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R n) φ (nilpotentExpPoints hX F) =
      nilpotentExpPoints hX (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) φ F) := by
  rw [nilpotentExpPoints_apply, nilpotentExpPoints_apply, AlgHom.mapValue_apply,
    AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue, ofConv_toConv, ← AlgHom.comp_assoc,
    Polynomial.aeval_algHom]

end Points

section Functor

/-- The natural transformation of group-valued functors whose component at `A` is the
homomorphism `nilpotentExpPoints` on `A`-points. -/
noncomputable def nilpotentExpPointsMap (hX : IsNilpotent X) :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n) where
  app A := GrpCat.ofHom (nilpotentExpPoints (A := A) hX)
  naturality _ _ φ := by
    ext F
    -- After `ext`, both sides unfold `GrpCat.ofHom` and `pointsFunctor.map` to `mapValue φ`
    -- applied before or after `nilpotentExpPoints`.
    exact (mapValue_nilpotentExpPoints φ.hom hX F).symm

/-- The component of the natural points map at a value algebra is `nilpotentExpPoints`. -/
@[simp]
theorem nilpotentExpPointsMap_app (hX : IsNilpotent X) (A : CommAlgCat.{w} R) :
    (nilpotentExpPointsMap hX).app A = GrpCat.ofHom (nilpotentExpPoints hX) :=
  (rfl)

/-- The natural points map sends a point `F` to `nilpotentExpPoints hX F`. -/
theorem nilpotentExpPointsMap_app_apply (hX : IsNilpotent X) (A : CommAlgCat.{w} R)
    (F : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (nilpotentExpPointsMap hX).app A F = nilpotentExpPoints hX F :=
  -- `rw [GrpCat.ofHom_apply]` cannot fire here, as the source of the component is spelled
  -- `pointsFunctor.obj A` rather than as the group of convolution points.
  GrpCat.ofHom_apply (nilpotentExpPoints hX) F

end Functor

section Scheme

/-- **The coordinate morphism of the one-parameter subgroup `t ↦ exp (t X)`**, recovered from its
natural action on points. Its direction is `O(GLₙ) → O(𝔾ₐ)`, opposite to the represented
group-scheme morphism `𝔾ₐ → GLₙ`. -/
noncomputable def nilpotentExpCoordinateMap (hX : IsNilpotent X) :
    coordinateHopfAlgebra R n ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.homOfPointsMap (nilpotentExpPointsMap.{u, u} hX)

/-- On every value algebra, the map induced by the coordinate morphism is the homomorphism
`nilpotentExpPoints` on points. -/
@[simp]
theorem mapPointsFunctor_nilpotentExpCoordinateMap_app (hX : IsNilpotent X)
    (A : CommAlgCat.{w} R)
    (F : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (nilpotentExpCoordinateMap hX)).app A F =
      nilpotentExpPoints hX F := by
  rw [nilpotentExpCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
    nilpotentExpPointsMap_app_apply, mapValue_nilpotentExpPoints,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- **Precomposition by the coordinate morphism** sends a point `t` of `𝔾ₐ` to the point
`nilpotentExpPoints hX t` of `GLₙ`. -/
theorem mapDomain_nilpotentExpCoordinateMap (hX : IsNilpotent X) {A : Type w} [CommRing A]
    [Algebra R A] (F : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    BialgHom.mapDomain (nilpotentExpCoordinateMap hX).hom F = nilpotentExpPoints hX F := by
  rw [BialgHom.mapDomain_apply,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ (CommAlgCat.of R A) F]
  exact mapPointsFunctor_nilpotentExpCoordinateMap_app hX (CommAlgCat.of R A) F

/-- **The coordinate morphism in coordinates**: it sends a coordinate function `a` on `GLₙ` to the
polynomial `nilpotentOneParameterCoordinateMap n hX a` in the coordinate `ι R R 1` of `𝔾ₐ`. -/
theorem nilpotentExpCoordinateMap_apply (hX : IsNilpotent X) (a : coordinateHopfAlgebra R n) :
    (nilpotentExpCoordinateMap hX).hom a =
      Polynomial.aeval (SymmetricAlgebra.ι R R 1) (nilpotentOneParameterCoordinateMap n hX a) := by
  have h := congrArg
    (fun F : WithConv (coordinateHopfAlgebra R n →ₐ[R] AdditiveGroup.coordinateHopfAlgebra R) ↦
      ofConv F a) (mapDomain_nilpotentExpCoordinateMap hX
    (toConv (AlgHom.id R (AdditiveGroup.coordinateHopfAlgebra R))))
  rwa [BialgHom.mapDomain_apply_apply, ofConv_toConv, AlgHom.id_apply, nilpotentExpPoints_apply,
    ofConv_toConv, AlgHom.comp_apply, AdditiveGroup.gaPointsMulEquiv_toConv_id, toAdd_ofAdd] at h

/-- Under the identification `O(𝔾ₐ) ≃ R[X]`, the coordinate morphism of `t ↦ exp (t X)` is the
polynomial coordinate map `nilpotentOneParameterCoordinateMap`. -/
theorem equivPolynomial_nilpotentExpCoordinateMap (hX : IsNilpotent X)
    (a : coordinateHopfAlgebra R n) :
    SymmetricAlgebra.equivPolynomial ((nilpotentExpCoordinateMap hX).hom a) =
      nilpotentOneParameterCoordinateMap n hX a := by
  rw [nilpotentExpCoordinateMap_apply, ← SymmetricAlgebra.equivPolynomial_symm_apply,
    AlgEquiv.apply_symm_apply]

/-- A generic matrix entry pulls back to the corresponding entry of the polynomial exponential
matrix `exp (T X)`, evaluated at the coordinate `ι R R 1` of `𝔾ₐ`. -/
@[simp]
theorem nilpotentExpCoordinateMap_apply_X (hX : IsNilpotent X) (i j : Fin n) :
    (nilpotentExpCoordinateMap hX).hom
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      Polynomial.aeval (SymmetricAlgebra.ι R R 1)
        (IsNilpotent.exp ((Polynomial.X : R[X]) • Polynomial.C.mapMatrix X) i j) := by
  rw [nilpotentExpCoordinateMap_apply, nilpotentOneParameterCoordinateMap_apply_X]

/-- **The kernel of the coordinate morphism.** A Hopf ideal `I` of `O(GLₙ)` is killed by the
coordinate morphism of `t ↦ exp (t X)`, that is, the closed subgroup scheme cut out by `I` contains
the one-parameter subgroup, exactly when `exp X` is an `R`-point of `I`. -/
theorem toIdeal_le_ker_nilpotentExpCoordinateMap_iff (hX : IsNilpotent X)
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) :
    I.toIdeal ≤ RingHom.ker (nilpotentExpCoordinateMap hX).hom.toAlgHom.toRingHom ↔
      nilpotentExpUnit hX ∈ hopfIdealPointsSubgroup n I R := by
  refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
  · rw [mem_hopfIdealPointsSubgroup_iff, ← expSMulHom_ofAdd_one R hX]
    intro a ha
    rw [pointsMulEquiv_symm_apply, ← aeval_comp_nilpotentOneParameterCoordinateMap,
      AlgHom.comp_apply, ← equivPolynomial_nilpotentExpCoordinateMap,
      BialgHom.mem_ker_toAlgHom_toRingHom.mp (h (HopfIdeal.mem_toIdeal.mpr ha)), map_zero,
      map_zero]
  · -- The whole polynomial curve `t ↦ exp (t X)` lies in the subgroup scheme cut out by `I`.
    have hcurve := expSMulHom_ofAdd_X_mem_hopfIdealPointsSubgroup n I hX h
    rw [mem_hopfIdealPointsSubgroup_iff, pointsMulEquiv_symm_apply,
      ← toConv_nilpotentOneParameterCoordinateMap n hX, ofConv_toConv] at hcurve
    rw [BialgHom.mem_ker_toAlgHom_toRingHom,
      ← map_eq_zero_iff _ SymmetricAlgebra.equivPolynomial.injective,
      equivPolynomial_nilpotentExpCoordinateMap]
    exact hcurve a (HopfIdeal.mem_toIdeal.mp ha)

end Scheme

end TauCeti.GeneralLinear
