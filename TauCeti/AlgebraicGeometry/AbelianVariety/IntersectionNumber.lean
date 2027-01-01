/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Divisibility
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Translation
import TauCeti.GroupTheory.Divisible.Basic

/-!
# Degrees on curves in an abelian variety are invariant under translation

Let `A` be an abelian variety over an algebraically closed field `K`, let `C` be a proper integral
curve over `K`, possibly singular, with a morphism `i : C ⟶ A`, and let `c` be a line-bundle class
on `A`. Then the degree of `c` along `i` is the degree of `c` along the composite of `i` with every
translation `t_x`, that is the degree of `t_x^* c` along `i`
(`TauCeti.AlgebraicGeometry.AbelianVariety.intersectionNumber_comp_mulRight`).

By the theorem of the cube, the class of `t_x^* c ⊗ c⁻¹` is additive in `x`, so its degree along
`i` is a homomorphism from the group `A(K)` to the integers. The group `A(K)` is divisible, and a
homomorphism from a divisible group to the integers is zero
(`AddMonoidHom.eq_zero_of_isDivisibleBy_nat`).

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (A : AbelianVariety K)
  {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
  [RelativeDimensionLE 1 (C ↘ Spec (.of K))] (i : C ⟶ A.toScheme) (c : LineBundleClass A.toScheme)

/-- The pairing of the identity of an abelian variety with a constant point has degree zero on
every proper integral curve. -/
theorem intersectionNumber_pairing_toUnit_comp (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    intersectionNumber K i (pairing (G := A.toOver) c (𝟙 A.toOver) (toUnit A.toOver ≫ x)) = 0 := by
  have : IsRootableBy (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℕ :=
    ⟨fun x _ hn ↦ A.exists_pow_eq_of_ne_zero hn x⟩
  let f : Additive (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) →+ ℤ :=
    AddMonoidHom.mk' (fun x ↦ intersectionNumber K i
      (pairing (G := A.toOver) c (𝟙 A.toOver) (toUnit A.toOver ≫ x.toMul))) fun x y ↦ by
        rw [toMul_add, MonObj.comp_mul, pairing_mul_right_of_cubeClass_eq_one (cubeClass_eq_one c)]
        exact intersectionNumber_mul_of_isIntegral K i _ _
  exact DFunLike.congr_fun f.eq_zero_of_isDivisibleBy_nat (Additive.ofMul x)

/-- **Degrees are invariant under translation.** On an abelian variety over an algebraically closed
field, a line-bundle class has the same degree along a morphism from a proper integral curve and
along its composite with the translation by a point. -/
@[simp↓]
theorem intersectionNumber_comp_mulRight (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    intersectionNumber K (i ≫ (GrpObj.mulRight x).hom.left) c = intersectionNumber K i c := by
  rw [← intersectionNumber_pullback, pullback_mulRight (G := A.toOver) c x,
    intersectionNumber_mul_of_isIntegral, intersectionNumber_pairing_toUnit_comp, add_zero]

end TauCeti.AlgebraicGeometry.AbelianVariety
