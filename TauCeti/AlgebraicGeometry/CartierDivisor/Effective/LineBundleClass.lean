/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-!
# Effective line-bundle classes

On an integral scheme `X`, the line-bundle classes `[𝒪_X(D)]` of effective Cartier divisors `D`
form an additive submonoid `X.effectiveClasses` of the Picard group, written additively as
`Additive (LineBundleClass X)`. On a projective surface this monoid is the object on which
intersection-theoretic positivity statements are phrased, such as the effective-class condition
in the definition of a Cremona isometry of a rational surface, or the reduction of an effective
class along the curves it meets negatively.

On a Noetherian integral scheme with factorial local rings, Cartier and Weil divisors agree, and
the effective classes are the classes of the nonnegative Weil divisors
(`AlgebraicGeometry.Scheme.mem_effectiveClasses_iff_exists_weilDivisor`). In particular the class
of every prime divisor is effective, and the effective classes generate the Picard group
(`AlgebraicGeometry.Scheme.closure_effectiveClasses`).

## Main declarations

* `AlgebraicGeometry.Scheme.effectiveClasses X`: the submonoid of classes of effective Cartier
  divisors.
* `AlgebraicGeometry.Scheme.mem_effectiveClasses`: membership through an effective Cartier
  divisor; `AlgebraicGeometry.Scheme.ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses`: the
  class `[𝒪_X(C)] = [ℐ_C]⁻¹` of an effective Cartier subscheme `C` is effective.
* `AlgebraicGeometry.Scheme.mem_effectiveClasses_iff_exists_weilDivisor`: on a Noetherian
  integral scheme with factorial local rings, the effective classes are the classes of the
  nonnegative Weil divisors.
* `AlgebraicGeometry.Scheme.ofMul_primeDivisorClass_mem_effectiveClasses`: the class of a prime
  divisor is effective.
* `AlgebraicGeometry.Scheme.closure_effectiveClasses`: the effective classes generate the Picard
  group.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 6 (Proposition 6.11 and the
  correspondence between Cartier divisors and invertible sheaves).
* H. Sakai, *Rational surfaces associated with affine root systems and geometry of the Painlevé
  equations*, Comm. Math. Phys. 220 (2001), §4, for the effective-class condition defining
  Cremona isometries.
* The effective-class submonoid and its Weil-divisor description are adapted from
  [QPainleve's effective Picard classes](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/LineBundle/EffectiveClass.lean)
  (Apache-2.0).
-/

public section

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]

/-- The **effective classes** of an integral scheme `X`: the additive submonoid of the Picard
group `Additive (LineBundleClass X)` formed by the classes `[𝒪_X(D)]` of effective Cartier
divisors `D`. -/
def effectiveClasses : AddSubmonoid (Additive (LineBundleClass X)) :=
  (effectiveSubmonoid X).map toLineBundleClassHom

variable {X}

/-- A class is effective exactly when it is the class of an effective Cartier divisor. -/
theorem mem_effectiveClasses {a : Additive (LineBundleClass X)} :
    a ∈ X.effectiveClasses ↔
      ∃ D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X,
        D.IsEffective ∧ Additive.ofMul D.toLineBundleClass = a := by
  simp only [effectiveClasses, AddSubmonoid.mem_map, mem_effectiveSubmonoid,
    toLineBundleClassHom_apply]

/-- The class of an effective Cartier divisor is effective. -/
theorem ofMul_toLineBundleClass_mem_effectiveClasses
    {D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X}
    (hD : D.IsEffective) : Additive.ofMul D.toLineBundleClass ∈ X.effectiveClasses :=
  mem_effectiveClasses.mpr ⟨D, hD, rfl⟩

/-- The class `[𝒪_X(C)] = [ℐ_C]⁻¹` of an effective Cartier subscheme `C = V(ℐ_C)` is effective. -/
theorem ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) :
    Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ∈ X.effectiveClasses := by
  rw [← hI.toLineBundleClass_toCartierDivisor]
  exact ofMul_toLineBundleClass_mem_effectiveClasses hI.isEffective_toCartierDivisor

/-- The class of the prime divisor `closure {η}` is effective. -/
@[simp]
theorem ofMul_primeDivisorClass_mem_effectiveClasses [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (η : CodimensionOnePoint X) :
    Additive.ofMul (LineBundleClass.primeDivisorClass η) ∈ X.effectiveClasses := by
  rw [LineBundleClass.primeDivisorClass_def]
  exact ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses _

section LocallyFactorial

variable [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- On a Noetherian integral scheme with factorial local rings, a class is effective exactly
when it is the class of a nonnegative Weil divisor. -/
theorem mem_effectiveClasses_iff_exists_weilDivisor {a : Additive (LineBundleClass X)} :
    a ∈ X.effectiveClasses ↔
      ∃ D : SchemeWeilDivisor X, 0 ≤ D ∧ weilToLineBundleClassHom X D = a := by
  have : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  rw [mem_effectiveClasses]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D.toWeilDivisor, (isEffective_iff_toWeilDivisor_nonneg D).mp hD,
      weilToLineBundleClassHom_toWeilDivisor D⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨E, rfl⟩ := (toWeilDivisorAddEquiv X).surjective D
    rw [toWeilDivisorAddEquiv_apply] at hD ⊢
    exact ⟨E, (isEffective_iff_toWeilDivisor_nonneg E).mpr hD,
      (weilToLineBundleClassHom_toWeilDivisor E).symm⟩

/-- On a Noetherian integral scheme with factorial local rings, the effective classes are the
image of the nonnegative Weil divisors. -/
theorem effectiveClasses_eq_map_nonneg :
    X.effectiveClasses = (AddSubmonoid.nonneg (SchemeWeilDivisor X)).map
      (weilToLineBundleClassHom X) := by
  ext a
  simp only [mem_effectiveClasses_iff_exists_weilDivisor, AddSubmonoid.mem_map,
    AddSubmonoid.mem_nonneg]

/-- The class of a nonnegative Weil divisor is effective. -/
theorem weilToLineBundleClassHom_mem_effectiveClasses {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    weilToLineBundleClassHom X D ∈ X.effectiveClasses :=
  mem_effectiveClasses_iff_exists_weilDivisor.mpr ⟨D, hD, rfl⟩

/-- On a Noetherian integral scheme with factorial local rings, the effective classes generate
the Picard group: every class is a difference of effective classes. -/
theorem closure_effectiveClasses :
    AddSubgroup.closure (X.effectiveClasses : Set (Additive (LineBundleClass X))) = ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨D, rfl⟩ := weilToLineBundleClassHom_surjective (X := X) a
  induction D using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using zero_mem _
  | add D E hD hE => simpa only [map_add] using add_mem (hD trivial) (hE trivial)
  | single η n =>
    rw [weilToLineBundleClassHom_single, ← LineBundleClass.primeDivisorClass_def]
    exact zsmul_mem (AddSubgroup.subset_closure
      (ofMul_primeDivisorClass_mem_effectiveClasses η)) n

end LocallyFactorial

end AlgebraicGeometry.Scheme
