/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# The reflection of a torus given by a homomorphism from `SL₂`

Let `φ : SL₂ → G` and `D(X) → G` be homomorphisms of affine groups over a commutative ring, and
let `α` be a character of `D(X)`. Suppose that `D(X)` normalizes the images `x₊` and `x₋` of the
upper and the lower root subgroup of `SL₂` through `α` and `α⁻¹`, and that the image `λ` of the
coroot `u ↦ diag(u, u⁻¹)` of `SL₂` comes from a cocharacter `ψ` of `D(X)`. Then the image `w` of
the Weyl point `[[0, -1], [1, 0]]` satisfies

`w · t · w⁻¹ = λ(α(t))⁻¹ · t`

for all points `t` of `D(X)` with values in a commutative algebra. Hence `w` normalizes `D(X)` and
acts on its characters by `χ ↦ χ / α ^ ⟨χ, ψ⟩`.

The proof is a computation with matrices: `[[0, -1], [1, 0]] = x₊(-1) x₋(1) x₊(-1)`, and moving
`t` past this product gives `x₊(-u) x₋(u⁻¹) x₊(-u) = diag(u, u⁻¹) · [[0, -1], [1, 0]]` with
`u = α(t)`.

## Main results

* `TauCeti.SpecialLinear.coe_pointsMulEquiv_inv_weylPoint`: the matrix of the inverse of the Weyl
  point.
* `TauCeti.SpecialLinear.mapDomain_weylPoint_mul_mapDomain_mul_inv`: the relation
  `w · t · w⁻¹ = λ(α(t))⁻¹ · t` on points.
* `TauCeti.SpecialLinear.comp_pointConjugationAlgHom_mapDomain_weylPoint`: the same relation as an
  equation of coordinate maps, in the form used for normalizers of diagonalizable subgroups.

## References

* J. S. Milne, *Algebraic Groups* (2017), §20.b and Theorem 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §8.1.
-/

public section

open TauCeti WithConv

namespace TauCeti.SpecialLinear

universe u

variable {R H X : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]

/-- The three-term factorization of the Weyl point, rescaled by a unit: `x₊(-u) x₋(u⁻¹) x₊(-u)`
is `diag(u, u⁻¹)` times the Weyl point. -/
private theorem rootSubgroupPoints_mul_mul {A : Type u} [CommRing A] [Algebra R A] (u : Aˣ) :
    rootSubgroupPoints (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)
          (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd (-(u : A)))) *
        rootSubgroupPoints (one_ne_zero : (1 : Fin 2) ≠ 0)
          (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd ((u⁻¹ : Aˣ) : A))) *
        rootSubgroupPoints (zero_ne_one : (0 : Fin 2) ≠ 1)
          (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd (-(u : A)))) =
      Cocharacter.pointsHom A (simpleCorootCocharacter 1 R 0) u *
        AlgHom.mapValue (H := coordinateHopfAlgebra R 2) (Algebra.ofId R A) (weylPoint R) := by
  have hc := pointsMulEquiv_pointsHom_simpleCorootCocharacter (R := R) (r := 1) 0 u
  apply (pointsMulEquiv (R := R) (A := A) 2).injective
  rw [map_mul, map_mul, map_mul, pointsMulEquiv_rootSubgroupPoints,
    pointsMulEquiv_rootSubgroupPoints, pointsMulEquiv_mapValue_weylPoint, hc]
  simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The inverse of the Weyl point has matrix `[[0, 1], [-1, 0]]`. -/
theorem coe_pointsMulEquiv_inv_weylPoint (R : Type u) [CommRing R] :
    (pointsMulEquiv (R := R) (A := R) 2 (weylPoint R)⁻¹ : Matrix (Fin 2) (Fin 2) R) =
      !![0, 1; -1, 0] := by
  rw [map_inv, pointsMulEquiv_weylPoint]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

variable {φ : H →ₐc[R] coordinateHopfAlgebra R 2} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
  {ψ : X →* Multiplicative ℤ}

private theorem mapDomain_rootSubgroup_comp {A : Type u} [CommRing A] [Algebra R A] {i j : Fin 2}
    (hij : i ≠ j) (c : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ((rootSubgroupCoordinateMap (R := R) hij).hom.comp φ).mapDomain c =
      φ.mapDomain (rootSubgroupPoints hij c) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  exact congrArg _ (mapPointsFunctor_rootSubgroupCoordinateMap_app hij (CommAlgCat.of R A) c)

/-- **Conjugation of a torus by the image of the Weyl point.** Let `φ : SL₂ → G` be a homomorphism
such that `D(X) → G` normalizes the images of the upper and the lower root subgroup through `α` and
`α⁻¹`, and such that the image of the coroot of `SL₂` is the cocharacter `ψ` of `D(X)`. Then the
image `w` of the Weyl point satisfies `w · t · w⁻¹ = ψ(α(t))⁻¹ · t` for every point `t` of `D(X)`
with values in a commutative algebra. -/
theorem mapDomain_weylPoint_mul_mapDomain_mul_inv
    (hpos : ((rootSubgroupCoordinateMap (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom.comp
      φ).HasConjugationWeight π α)
    (hneg : ((rootSubgroupCoordinateMap (R := R) (one_ne_zero : (1 : Fin 2) ≠ 0)).hom.comp
      φ).HasConjugationWeight π α⁻¹)
    (hψ : π.cocharacter ψ = (simpleCorootCocharacter 1 R 0).comp φ)
    {A : Type u} [CommRing A] [Algebra R A] (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    AlgHom.mapValue (Algebra.ofId R A) (φ.mapDomain (weylPoint R)) * π.mapDomain t *
        (AlgHom.mapValue (Algebra.ofId R A) (φ.mapDomain (weylPoint R)))⁻¹ =
      (Cocharacter.pointsHom A (π.cocharacter ψ) (DiagonalizableGroup.pointsMulEquiv t α))⁻¹ *
        π.mapDomain t := by
  set u := DiagonalizableGroup.pointsMulEquiv t α
  have hu1 : t.ofConv (MonoidAlgebra.single α 1) = (u : A) :=
    (DiagonalizableGroup.charOfPoint_apply_coe t.ofConv α).symm
  have hu2 : t.ofConv (MonoidAlgebra.single α⁻¹ 1) = ((u⁻¹ : Aˣ) : A) :=
    (DiagonalizableGroup.charOfPoint_apply_inv_coe t.ofConv α).symm
  have h1 := hpos.mapDomain_mul_mapDomain t (-1)
  have h2 := hneg.mapDomain_mul_mapDomain t 1
  rw [mapDomain_rootSubgroup_comp, mapDomain_rootSubgroup_comp, hu1, mul_neg_one] at h1
  rw [mapDomain_rootSubgroup_comp, mapDomain_rootSubgroup_comp, hu2, mul_one] at h2
  have hw := congrArg φ.mapDomain (rootSubgroupPoints_mul_mul (R := R) (1 : Aˣ))
  have hwu := congrArg φ.mapDomain (rootSubgroupPoints_mul_mul (R := R) u)
  rw [map_one, one_mul, map_mul, map_mul, inv_one, Units.val_one] at hw
  rw [map_mul, map_mul, map_mul] at hwu
  have hφ : φ.mapDomain (Cocharacter.pointsHom A (simpleCorootCocharacter 1 R 0) u) =
      Cocharacter.pointsHom A (π.cocharacter ψ) u := by
    rw [hψ, Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]
  have hv : AlgHom.mapValue (Algebra.ofId R A) (φ.mapDomain (weylPoint R)) =
      φ.mapDomain (AlgHom.mapValue (H := coordinateHopfAlgebra R 2) (Algebra.ofId R A)
        (weylPoint R)) := (BialgHom.mapDomain_mapValue_apply _ _ _).symm
  have key : π.mapDomain t * φ.mapDomain (AlgHom.mapValue (H := coordinateHopfAlgebra R 2)
      (Algebra.ofId R A) (weylPoint R)) = Cocharacter.pointsHom A (π.cocharacter ψ) u *
        φ.mapDomain (AlgHom.mapValue (H := coordinateHopfAlgebra R 2)
          (Algebra.ofId R A) (weylPoint R)) * π.mapDomain t := by
    rw [← hφ, ← hwu, ← hw, ← mul_assoc, ← mul_assoc, h1, mul_assoc _ (π.mapDomain t), h2,
      mul_assoc, mul_assoc _ (π.mapDomain t), h1]
    simp only [mul_assoc]
  rw [hv, mul_inv_eq_iff_eq_mul, mul_assoc, key, mul_assoc, inv_mul_cancel_left]

/-- **The Weyl point acts on characters by a reflection**, as an equation of coordinate maps. Under
the hypotheses of `mapDomain_weylPoint_mul_mapDomain_mul_inv`, conjugation by the image of the Weyl
point restricts to `D(X)` as the automorphism `w : χ ↦ χ / α ^ ⟨χ, ψ⟩` of the characters. -/
theorem comp_pointConjugationAlgHom_mapDomain_weylPoint
    (hpos : ((rootSubgroupCoordinateMap (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom.comp
      φ).HasConjugationWeight π α)
    (hneg : ((rootSubgroupCoordinateMap (R := R) (one_ne_zero : (1 : Fin 2) ≠ 0)).hom.comp
      φ).HasConjugationWeight π α⁻¹)
    (hψ : π.cocharacter ψ = (simpleCorootCocharacter 1 R 0).comp φ) (w : X ≃* X)
    (hw : ∀ χ, w χ = χ / α ^ (ψ χ).toAdd) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (φ.mapDomain (weylPoint R))) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom := by
  have h := mapDomain_weylPoint_mul_mapDomain_mul_inv hpos hneg hψ
    (toConv (AlgHom.id R (MonoidAlgebra R X)))
  have hid : (π.mapDomain (toConv (AlgHom.id R (MonoidAlgebra R X)))).ofConv = π.toAlgHom := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv, AlgHom.id_comp]
  rw [← HopfAlgebra.comp_pointConjugationAlgHom, hid, BialgHom.pointsHom_cocharacter,
    ← map_inv, ← map_mul] at h
  refine toConv_injective (h.trans ?_)
  suffices hpt : (DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm
        (zpowersHom (MonoidAlgebra R X)ˣ (DiagonalizableGroup.pointsMulEquiv
        (toConv (AlgHom.id R (MonoidAlgebra R X))) α))))⁻¹ *
          toConv (AlgHom.id R (MonoidAlgebra R X)) =
      toConv (MonoidAlgebra.domCongr R R w).toAlgHom by
    rw [hpt, BialgHom.mapDomain_apply, ofConv_toConv]
  apply (DiagonalizableGroup.pointsMulEquiv (R := R)).injective
  refine MonoidHom.ext fun χ ↦ ?_
  rw [map_mul, map_inv, _root_.mul_apply, _root_.inv_apply,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints, MulEquiv.apply_symm_apply, zpowersHom_apply,
    toAdd_ofAdd, zpow_one, ← map_zpow, ← map_inv, ← map_mul, mul_comm, ← div_eq_mul_inv, ← hw]
  refine Units.ext ?_
  simp

end TauCeti.SpecialLinear
