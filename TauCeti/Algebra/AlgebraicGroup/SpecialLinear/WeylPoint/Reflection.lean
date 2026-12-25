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
upper and the lower root subgroup of `SL₂` through `α` and `α⁻¹`. Let `λ` be the image of the
coroot `u ↦ diag(u, u⁻¹)` of `SL₂` and `w` the image of the Weyl point `[[0, -1], [1, 0]]`. Then

`w · t · w⁻¹ = λ(α(t))⁻¹ · t`

for all points `t` of `D(X)` with values in a commutative algebra. Suppose moreover that `λ` is the
cocharacter of `D(X)` given by `ψ : X → ℤ`, and that an automorphism of `X` is given by the formula
`χ ↦ χ / α ^ ⟨χ, ψ⟩`. Then conjugation by `w` is compatible with this automorphism on coordinate
rings. When `D(X)` is a closed subgroup, this says that `w` normalizes it and acts on its characters
by the formula. When `⟨α, ψ⟩ = 2`, the automorphism exists and is
`TauCeti.DiagonalizableGroup.reflection`.

The proof is a computation with matrices: `[[0, -1], [1, 0]] = x₊(-1) x₋(1) x₊(-1)`, and moving
`t` past this product gives `x₊(-u) x₋(u⁻¹) x₊(-u) = diag(u, u⁻¹) · [[0, -1], [1, 0]]` with
`u = α(t)`.

## Main results

* `TauCeti.SpecialLinear.rootSubgroupPoints_mul_rootSubgroupPoints_mul_rootSubgroupPoints`: the
  factorization `x₊(-u) x₋(u⁻¹) x₊(-u) = diag(u, u⁻¹) · [[0, -1], [1, 0]]` for a unit `u`.
* `TauCeti.SpecialLinear.mapDomain_weylPoint_mul_mapDomain_mul_inv`: the relation
  `w · t · w⁻¹ = λ(α(t))⁻¹ · t` on points.
* `TauCeti.SpecialLinear.comp_pointConjugationAlgHom_mapDomain_weylPoint`: the same relation as an
  equation of coordinate maps, for a supplied automorphism of `X` given by the formula, in the form
  used for normalizers of diagonalizable subgroups.

## References

* J. S. Milne, *Algebraic Groups* (2017), §20.b and Theorem 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §8.1.
-/

public section

open TauCeti WithConv

namespace TauCeti.SpecialLinear

universe u v w

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X]

/-- **The three-term factorization of the Weyl point**, rescaled by a unit: `x₊(-u) x₋(u⁻¹) x₊(-u)`
is `diag(u, u⁻¹)` times the Weyl point `[[0, -1], [1, 0]]`, for the upper and the lower root
subgroups `x₊` and `x₋` of `SL₂`. For `u = 1` it is the factorization of the Weyl point itself. -/
theorem rootSubgroupPoints_mul_rootSubgroupPoints_mul_rootSubgroupPoints {A : Type*} [CommRing A]
    [Algebra R A] (u : Aˣ) :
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

variable {φ : H →ₐc[R] coordinateHopfAlgebra R 2} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
  {ψ : X →* Multiplicative ℤ}

private theorem mapDomain_rootSubgroup_comp {A : Type*} [CommRing A] [Algebra R A] {i j : Fin 2}
    (hij : i ≠ j) (c : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ((rootSubgroupCoordinateMap (R := R) hij).hom.comp φ).mapDomain c =
      φ.mapDomain (rootSubgroupPoints hij c) := by
  -- Every point is the image of the universal point, whose value algebra lies in the universe of
  -- `R`.
  have hid := mapPointsFunctor_rootSubgroupCoordinateMap_app hij
    (CommAlgCat.of R (AdditiveGroup.coordinateHopfAlgebra R)) (toConv (AlgHom.id R _))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hid
  have hc : c = AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) c.ofConv
      (toConv (AlgHom.id R _)) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  refine congrArg _ ?_
  rw [hc, BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_apply]
  exact (congrArg _ hid).trans (mapValue_rootSubgroupPoints c.ofConv hij _)

/-- **Conjugation of a torus by the image of the Weyl point.** Let `φ : SL₂ → G` be a homomorphism
such that `D(X) → G` normalizes the images of the upper and the lower root subgroup through `α` and
`α⁻¹`. Then the image `w` of the Weyl point satisfies `w · t · w⁻¹ = λ(α(t))⁻¹ · t` for every point
`t` of `D(X)` with values in a commutative algebra, where `λ` is the image of the coroot
`u ↦ diag(u, u⁻¹)` of `SL₂`. -/
theorem mapDomain_weylPoint_mul_mapDomain_mul_inv
    (hpos : ((rootSubgroupCoordinateMap (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom.comp
      φ).HasConjugationWeight π α)
    (hneg : ((rootSubgroupCoordinateMap (R := R) (one_ne_zero : (1 : Fin 2) ≠ 0)).hom.comp
      φ).HasConjugationWeight π α⁻¹)
    {A : Type*} [CommRing A] [Algebra R A] (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    AlgHom.mapValue (Algebra.ofId R A) (φ.mapDomain (weylPoint R)) * π.mapDomain t *
        (AlgHom.mapValue (Algebra.ofId R A) (φ.mapDomain (weylPoint R)))⁻¹ =
      (Cocharacter.pointsHom A ((simpleCorootCocharacter 1 R 0).comp φ)
        (DiagonalizableGroup.pointsMulEquiv t α))⁻¹ * π.mapDomain t := by
  set u := DiagonalizableGroup.pointsMulEquiv t α
  have hu1 : t.ofConv (MonoidAlgebra.single α 1) = (u : A) :=
    (DiagonalizableGroup.charOfPoint_apply_coe t.ofConv α).symm
  have hu2 : t.ofConv (MonoidAlgebra.single α⁻¹ 1) = ((u⁻¹ : Aˣ) : A) :=
    (DiagonalizableGroup.charOfPoint_apply_inv_coe t.ofConv α).symm
  have h1 : SemiconjBy (π.mapDomain t) _ _ := hpos.mapDomain_mul_mapDomain t (-1)
  have h2 : SemiconjBy (π.mapDomain t) _ _ := hneg.mapDomain_mul_mapDomain t 1
  rw [mapDomain_rootSubgroup_comp, mapDomain_rootSubgroup_comp, hu1, mul_neg_one] at h1
  rw [mapDomain_rootSubgroup_comp, mapDomain_rootSubgroup_comp, hu2, mul_one] at h2
  -- Conjugation by `t` sends the factorization of the Weyl point to its rescaling by `u = α(t)`.
  have key := (h1.mul_right h2).mul_right h1
  have hw := rootSubgroupPoints_mul_rootSubgroupPoints_mul_rootSubgroupPoints (R := R) (1 : Aˣ)
  rw [map_one, one_mul, inv_one, Units.val_one] at hw
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hw,
    rootSubgroupPoints_mul_rootSubgroupPoints_mul_rootSubgroupPoints, map_mul,
    BialgHom.mapDomain_mapValue_apply] at key
  have hφ : Cocharacter.pointsHom A ((simpleCorootCocharacter 1 R 0).comp φ) u =
      φ.mapDomain (Cocharacter.pointsHom A (simpleCorootCocharacter 1 R 0) u) := by
    rw [Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, key.eq, hφ, mul_assoc, inv_mul_cancel_left]

/-- **The Weyl point acts on characters by a reflection**, as an equation of coordinate maps. Under
the hypotheses of `mapDomain_weylPoint_mul_mapDomain_mul_inv`, suppose that the image of the coroot
of `SL₂` is the cocharacter `ψ` of `D(X)`, and let `w` be an automorphism of `X` with
`w χ = χ / α ^ ⟨χ, ψ⟩` for all `χ`. Then conjugation by the image of the Weyl point corresponds to
`w` on the coordinate ring of `D(X)`. -/
theorem comp_pointConjugationAlgHom_mapDomain_weylPoint
    (hpos : ((rootSubgroupCoordinateMap (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom.comp
      φ).HasConjugationWeight π α)
    (hneg : ((rootSubgroupCoordinateMap (R := R) (one_ne_zero : (1 : Fin 2) ≠ 0)).hom.comp
      φ).HasConjugationWeight π α⁻¹)
    (hψ : π.cocharacter ψ = (simpleCorootCocharacter 1 R 0).comp φ) (w : X ≃* X)
    (hw : ∀ χ, w χ = χ / α ^ (ψ χ).toAdd) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (φ.mapDomain (weylPoint R))) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom := by
  have h := mapDomain_weylPoint_mul_mapDomain_mul_inv hpos hneg
    (toConv (AlgHom.id R (MonoidAlgebra R X)))
  have hid : (π.mapDomain (toConv (AlgHom.id R (MonoidAlgebra R X)))).ofConv = π.toAlgHom := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv, AlgHom.id_comp]
  rw [← hψ, ← HopfAlgebra.comp_pointConjugationAlgHom, hid, BialgHom.pointsHom_cocharacter,
    ← map_inv, ← map_mul] at h
  refine toConv_injective (h.trans ?_)
  -- The remaining equation is between points of `D(X)`, which are determined by their characters.
  suffices hpt : (DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm
        (zpowersHom (MonoidAlgebra R X)ˣ (DiagonalizableGroup.pointsMulEquiv
        (toConv (AlgHom.id R (MonoidAlgebra R X))) α))))⁻¹ *
          toConv (AlgHom.id R (MonoidAlgebra R X)) =
      toConv (MonoidAlgebra.domCongr R R w).toAlgHom by
    rw [hpt, BialgHom.mapDomain_apply, ofConv_toConv]
  apply (DiagonalizableGroup.pointsMulEquiv (R := R)).injective
  refine MonoidHom.ext fun χ ↦ ?_
  set θ := DiagonalizableGroup.pointsMulEquiv (toConv (AlgHom.id R (MonoidAlgebra R X)))
  -- The character of the cocharacter point is `χ ↦ θ(α) ^ ⟨χ, ψ⟩`.
  have hval : DiagonalizableGroup.pointsMulEquiv (DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm
        (zpowersHom (MonoidAlgebra R X)ˣ (θ α)))) χ = θ α ^ (ψ χ).toAdd := by
    simp only [DiagonalizableGroup.pointsMulEquiv_cocharPoints, MulEquiv.apply_symm_apply,
      zpowersHom_apply, toAdd_ofAdd, zpow_one]
  calc _ = (θ α ^ (ψ χ).toAdd)⁻¹ * θ χ := by
        rw [map_mul, map_inv, _root_.mul_apply, _root_.inv_apply, hval]
    _ = θ (w χ) := by rw [hw, map_div, map_zpow, inv_mul_eq_div]
    _ = _ := Units.ext (by simp [θ])

end TauCeti.SpecialLinear
