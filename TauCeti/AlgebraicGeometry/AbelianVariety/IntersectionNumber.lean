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

/-!
# Degrees on curves in an abelian variety are invariant under translation

Let `A` be an abelian variety over an algebraically closed field `K`, let `C` be a proper integral
curve over `K`, possibly singular, with a morphism `i : C ⟶ A`, and let `c` be a line-bundle class
on `A`. Then the degree of `c` along `i` is the degree along `i` of every translate `t_x^* c`
(`TauCeti.AlgebraicGeometry.AbelianVariety.intersectionNumber_pullback_mulRight`).

By the theorem of the cube, the class of `t_x^* c ⊗ c⁻¹` is additive in `x`, so its degree along
`i` is a homomorphism from the group `A(K)` to the integers. The group `A(K)` is divisible, and a
homomorphism from a divisible group to the integers is zero.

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
  let f (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : ℤ :=
    intersectionNumber K i (pairing (G := A.toOver) c (𝟙 A.toOver) (toUnit A.toOver ≫ x))
  have hmul (x y) : f (x * y) = f x + f y := by
    simp only [f]
    rw [MonObj.comp_mul, pairing_mul_right_of_cubeClass_eq_one (cubeClass_eq_one c)]
    exact intersectionNumber_mul_of_isIntegral K i _ _
  let φ : (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (f x)) fun x y ↦ by rw [hmul, ofAdd_add]
  have hpow (y) (n : ℕ) : f (y ^ n) = n * f y := by
    have h := congrArg Multiplicative.toAdd (map_pow φ y n)
    simpa only [φ, MonoidHom.mk'_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] using h
  -- The value at `x` is divisible by every positive integer, as `x` is.
  obtain ⟨y, hy⟩ := A.exists_pow_eq_of_ne_zero (Nat.succ_ne_zero (f x).natAbs) x
  refine Int.eq_zero_of_abs_lt_dvd (m := ((f x).natAbs.succ : ℕ)) ⟨f y, ?_⟩ ?_
  · rw [← hpow, hy]
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_self _

/-- **Degrees are invariant under translation.** On an abelian variety over an algebraically closed
field, a line-bundle class and its pullback under translation by a point have the same degree
along every morphism from a proper integral curve. -/
theorem intersectionNumber_pullback_mulRight (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    intersectionNumber K i (pullback (GrpObj.mulRight x).hom.left c) =
      intersectionNumber K i c := by
  rw [pullback_mulRight (G := A.toOver) c x, intersectionNumber_mul_of_isIntegral,
    intersectionNumber_pairing_toUnit_comp, add_zero]

end TauCeti.AlgebraicGeometry.AbelianVariety
