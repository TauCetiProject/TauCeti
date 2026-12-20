/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum

/-!
# The root subgroups of `GLₙ` are normalized by the diagonal torus through the roots

For `i ≠ j` the elementary root subgroup `xᵢⱼ : 𝔾ₐ → GLₙ` is normalized by the diagonal torus
through the root `εᵢ - εⱼ`: on points, `t · xᵢⱼ(c) = xᵢⱼ((tᵢ tⱼ⁻¹) c) · t`. This file records the
relation in the form `BialgHom.HasConjugationWeight` on the coordinate morphisms, which makes
the weight shift of the divided-power operators available on every `GLₙ`-comodule: the operator
`Eᵢⱼ⁽ᵐ⁾` maps the `χ`-weight submodule into the `χ + m (εᵢ - εⱼ)`-weight submodule.

## Main results

* `TauCeti.GeneralLinear.diagonalTorusPoints_mul_rootSubgroupPoints`: the commutation relation
  `t · xᵢⱼ(c) = xᵢⱼ((tᵢ tⱼ⁻¹) c) · t` on points, with the factor `tᵢ tⱼ⁻¹` written as the value of
  the point `t` at the character `matrixUnitWeight i j`.
* `TauCeti.GeneralLinear.hasConjugationWeight_rootSubgroupCoordinateMap`: the diagonal torus
  normalizes `xᵢⱼ` through `matrixUnitWeight i j`.
* `TauCeti.GeneralLinear.dividedPower_rootSubgroupCoordinateMap_mem_weightSpace`: the divided-power
  operators of `xᵢⱼ` shift diagonal-torus weights by multiples of `εᵢ - εⱼ`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups* (2nd ed., 2003), II.1.19.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] {N : ℕ}

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **A diagonal-torus point commutes with a root-subgroup point up to the root character.**
On points, `t · xᵢⱼ(c) = xᵢⱼ((tᵢ tⱼ⁻¹) c) · t`, where `tᵢ tⱼ⁻¹` is the value of `t` at the
character `matrixUnitWeight i j`. This is
`diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv` without the inverse and with the root
character evaluated on the point. -/
theorem diagonalTorusPoints_mul_rootSubgroupPoints {i j : Fin N} (hij : i ≠ j)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A))
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    diagonalTorusPoints t * rootSubgroupPoints hij c =
      rootSubgroupPoints hij ((AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).symm
          (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single (matrixUnitWeight i j) 1) *
            Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv c)))) *
        diagonalTorusPoints t := by
  -- The character `εᵢ - εⱼ` evaluated on `t` is the quotient of the coordinates of `t`.
  have hw : (matrixUnitWeight i j : Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) =
      Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1) *
        (Multiplicative.ofAdd (Finsupp.single (ULift.up j) 1))⁻¹ := by
    rw [← ofAdd_diagonalRoot, diagonalRoot_eq_coordinateRoot, SplitTorus.coordinateRoot_def,
      ofAdd_sub, div_eq_mul_inv]
  have ht : t.ofConv (MonoidAlgebra.single (matrixUnitWeight i j) 1) =
      (SplitTorus.pointsMulEquiv t (ULift.up i) : A) *
        (((SplitTorus.pointsMulEquiv t (ULift.up j))⁻¹ : Aˣ) : A) := by
    rw [← DiagonalizableGroup.charOfPoint_apply_coe, hw, map_mul, map_inv, Units.val_mul,
      SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
      freeAbelianCharEquiv_apply, DiagonalizableGroup.pointsMulEquiv_apply]
  rw [← mul_inv_eq_iff_eq_mul, diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv, ht,
    mul_right_comm]

end Points

/-- **The diagonal torus of `GLₙ` normalizes the root subgroup `xᵢⱼ` through the root
`εᵢ - εⱼ`.** Here the root is the character `matrixUnitWeight i j` of the diagonal torus, which
is `Multiplicative.ofAdd (diagonalRoot i j)`. -/
theorem hasConjugationWeight_rootSubgroupCoordinateMap {i j : Fin N} (hij : i ≠ j) :
    (rootSubgroupCoordinateMap (R := R) (N := N) hij).hom.HasConjugationWeight
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom (matrixUnitWeight i j) := by
  -- The coordinate morphism of the diagonal torus sends its universal point `t` to
  -- `diagonalTorusPoints t`, and that of the root subgroup sends `c` to `rootSubgroupPoints c`.
  have ht : (diagonalTorusCoordinateMap (R := R) (N := N)).hom.mapDomain
        (toConv (Algebra.TensorProduct.includeLeft :
          MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R]
            MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) ⊗[R]
              SymmetricAlgebra R R)) =
      diagonalTorusPoints (toConv Algebra.TensorProduct.includeLeft) := by
    rw [BialgHom.mapDomain_apply,
      ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ (CommAlgCat.of R _),
      mapPointsFunctor_diagonalTorusCoordinateMap_app]
  rw [BialgHom.hasConjugationWeight_iff, mapDomain_rootSubgroupCoordinateMap,
    mapDomain_rootSubgroupCoordinateMap, ht, diagonalTorusPoints_mul_rootSubgroupPoints]
  simp

/-- **The divided-power operators of the root subgroup `xᵢⱼ` of `GLₙ` shift weights by
multiples of the root `εᵢ - εⱼ`.** On every `GLₙ`-comodule, `Eᵢⱼ⁽ᵐ⁾` maps the `χ`-weight
submodule of the diagonal torus into the weight submodule of `χ + m (εᵢ - εⱼ)`, written
multiplicatively. -/
theorem dividedPower_rootSubgroupCoordinateMap_mem_weightSpace {i j : Fin N} (hij : i ≠ j)
    {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R (coordinateHopfAlgebra R N) V] (m : ℕ)
    {χ : Multiplicative (ULift.{u} (Fin N) →₀ ℤ)} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toCoalgHom χ) :
    AdditiveGroup.dividedPower V (rootSubgroupCoordinateMap (R := R) (N := N) hij).hom.toCoalgHom
        m v ∈
      DiagonalizableGroup.weightSpace V
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toCoalgHom
        (χ * matrixUnitWeight i j ^ m) :=
  (hasConjugationWeight_rootSubgroupCoordinateMap hij).dividedPower_mem_weightSpace m hv

end TauCeti.GeneralLinear
