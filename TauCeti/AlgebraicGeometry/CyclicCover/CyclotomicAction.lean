/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CyclicCover.ClassGroup
public import TauCeti.AlgebraicGeometry.CyclicCover.Divisor
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Cyclotomic actions on classes of a cyclic cover

For the cover `y ^ p = f(x)` with `p` prime and Dedekind affine coordinate ring,
write `σ` for the ring automorphism
`y ↦ ζ y` for a primitive `p`-th root `ζ`. The vanishing sum of conjugates on ideal
classes gives an action of the cyclotomic order `ℤ[t]/(Φ_p)`. When `p` is coprime
to the degree of `f`, we also construct the action on degree-zero divisor classes
in which `t` acts by the point map `(x, y) ↦ (x, ζ y)`. Affine restriction intertwines
this action with the ideal action for `σ⁻¹`.

In both conventions the descent endomorphism `1 - t` raised to the power `p - 1`
is multiplication by `p` up to a unit from the cyclotomic order. This relates
descent by `1 - t` to descent by `p`. We use `AdjoinRoot.algHomEquiv` to evaluate
in a possibly noncommutative endomorphism ring and
`IsPrimitiveRoot.associated_sub_one_pow_prime` in the order itself.

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
-/

public section

open Polynomial AdjoinRoot

namespace TauCeti.CyclicCover

variable {K : Type*} [Field K] {p : ℕ} {f : K[X]}

local notation "𝓡" => CoordinateRing K p f
local notation "𝓕" => FractionRing 𝓡
local notation "𝓞" => AdjoinRoot (cyclotomic p ℤ)

variable {ζ : K} (hζ : IsPrimitiveRoot ζ p)
  (σ : CoordinateRing K p f ≃ₐ[K[X]] CoordinateRing K p f)
  (hσ : σ (AdjoinRoot.root _) = algebraMap K _ ζ * AdjoinRoot.root _)

include hσ in
/-- The inverse ring automorphism scales the coordinate `y` by the inverse scalar. -/
theorem symm_apply_root_of_apply_root_eq_mul :
    σ.symm (root _) = algebraMap K 𝓡 ζ⁻¹ * root _ := by
  rw [AlgEquiv.symm_apply_eq, map_mul, hσ]
  by_cases h : ζ = 0
  · have hy : (root _ : 𝓡) = 0 := σ.injective (by simp [hσ, h])
    simp [hy]
  rw [← AlgEquiv.restrictScalars_apply K σ (algebraMap K 𝓡 ζ⁻¹), AlgEquiv.commutes,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]

variable [hp : Fact p.Prime] [IsDedekindDomain (CoordinateRing K p f)]

/-- The cyclotomic action on ideal classes with generator acting by covariant
transport of ideals along `σ`. This determines the action by `AdjoinRoot.algHom_ext`.
On a polynomial representative, `AdjoinRoot.algHom_mk` gives evaluation at this
endomorphism. -/
noncomputable def classGroupCyclotomicAction :
    𝓞 →ₐ[ℤ] Module.End ℤ (Additive (ClassGroup 𝓡)) := by
  have hf : f ≠ 0 := by
    -- Otherwise y would be a nonzero nilpotent.
    intro h
    have hy : (root _ : 𝓡) ≠ 0 := by
      rw [← mk_X]
      exact mk_ne_zero_of_natDegree_lt (monic_X_pow_sub_C _ hp.out.ne_zero) X_ne_zero
        (by rw [natDegree_X, natDegree_X_pow_sub_C]; exact hp.out.one_lt)
    apply pow_ne_zero p hy
    rw [AdjoinRoot.root_X_pow_sub_C_pow]
    exact (congrArg (of _) h).trans (map_zero _)
  refine (algHomEquiv _ _).symm
    ⟨(ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.toIntLinearEquiv.toLinearMap, ?_⟩
  rw [cyclotomic_prime, map_sum]
  simpa only [map_pow, aeval_X] using sum_pow_classGroupMulEquiv_eq_zero hf hζ σ hσ

/-- The cyclotomic generator acts on ideal classes by `σ`. -/
@[simp]
theorem classGroupCyclotomicAction_root :
    classGroupCyclotomicAction hζ σ hσ (root _) =
      (ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.toIntLinearEquiv.toLinearMap := by
  simp [classGroupCyclotomicAction]

/-- On ideal classes, `(1 - σ) ^ (p - 1)` is multiplication by `p` times the action
of a unit of the cyclotomic order. -/
theorem exists_one_sub_classGroupMulEquiv_pow_eq_mul :
    ∃ u : 𝓞ˣ, (1 - (ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.toIntLinearEquiv.toLinearMap) ^
      (p - 1) = ↑p * classGroupCyclotomicAction hζ σ hσ u := by
  have h : Associated (1 - root (cyclotomic p ℤ)) (root (cyclotomic p ℤ) - 1) := by
    simpa only [neg_sub] using (Associated.refl (root (cyclotomic p ℤ) - 1)).neg_left
  obtain ⟨u, hu⟩ := (h.pow_pow.trans
    isPrimitiveRoot_root_adjoinRoot_cyclotomic_int.associated_sub_one_pow_prime).symm
  refine ⟨u, ?_⟩
  simpa only [map_mul, map_natCast, map_pow, map_sub, map_one, classGroupCyclotomicAction_root]
    using congrArg (classGroupCyclotomicAction hζ σ hσ) hu.symm

local notation "𝓓" => AddMonoidHom.ker (Divisor.degreeClass
  (isFunctionField_fractionRing (K := K) (n := p) (f := f)))

variable (hc : p.Coprime f.natDegree)

/-- The cyclotomic action on degree-zero divisor classes in the point-map convention. -/
noncomputable def degreeZeroCyclotomicAction : 𝓞 →ₐ[ℤ] Module.End ℤ 𝓓 :=
  ((degreeZeroClassGroupEquiv hc).symm.toIntLinearEquiv.conjAlgEquiv ℤ).toAlgHom.comp
    (classGroupCyclotomicAction hζ.inv σ.symm (symm_apply_root_of_apply_root_eq_mul σ hσ))

/-- Restriction to the affine curve carries the whole cyclotomic action on divisor
classes to the action on ideal classes defined by the inverse ring automorphism. -/
theorem degreeZeroClassGroupEquiv_degreeZeroCyclotomicAction (z : 𝓞) (c : 𝓓) :
    degreeZeroClassGroupEquiv hc (degreeZeroCyclotomicAction hζ σ hσ hc z c) =
      classGroupCyclotomicAction hζ.inv σ.symm (symm_apply_root_of_apply_root_eq_mul σ hσ) z
        (degreeZeroClassGroupEquiv hc c) := by
  simp [degreeZeroCyclotomicAction, LinearEquiv.conjAlgEquiv_apply]

/-- The generator acts on degree-zero classes by pushforward along the point map
whose pullback on functions extends `σ`. -/
@[simp]
theorem degreeZeroCyclotomicAction_root :
    let τ : 𝓕 ≃ₐ[K] 𝓕 := IsFractionRing.algEquivOfAlgEquiv (σ.restrictScalars K)
    let t := Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv
      τ.commutes isFunctionField_fractionRing isFunctionField_fractionRing
    degreeZeroCyclotomicAction hζ σ hσ hc (root _) = t.symm.toIntLinearEquiv.toLinearMap := by
  intro τ t
  apply LinearMap.ext
  intro c
  apply (degreeZeroClassGroupEquiv hc).injective
  rw [degreeZeroClassGroupEquiv_degreeZeroCyclotomicAction, classGroupCyclotomicAction_root]
  simp only [LinearEquiv.coe_toLinearMap, AddEquiv.coe_toIntLinearEquiv, t, τ,
    degreeZeroClassGroupEquiv_degreeZeroClassGroupEquivOfRingEquiv_symm,
    AlgEquiv.toRingEquiv_restrictScalars, AlgEquiv.symm_toRingEquiv, ClassGroup.mulEquiv_symm,
    MulEquiv.toAdditive_apply_apply, MulEquiv.toAdditive_apply_symm_apply]

/-- For the geometric point action on degree-zero classes, the `(p - 1)`-st power
of the descent endomorphism is `p` times the image of a cyclotomic unit. -/
theorem exists_one_sub_degreeZeroClassGroupEquivOfRingEquiv_symm_pow_eq_mul :
    let τ : 𝓕 ≃ₐ[K] 𝓕 := IsFractionRing.algEquivOfAlgEquiv (σ.restrictScalars K)
    let t := Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv
      τ.commutes isFunctionField_fractionRing isFunctionField_fractionRing
    ∃ u : 𝓞ˣ, (1 - t.symm.toIntLinearEquiv.toLinearMap) ^ (p - 1) =
      ↑p * degreeZeroCyclotomicAction hζ σ hσ hc u := by
  intro τ t
  obtain ⟨u, hu⟩ := exists_one_sub_classGroupMulEquiv_pow_eq_mul hζ.inv σ.symm
    (symm_apply_root_of_apply_root_eq_mul σ hσ)
  refine ⟨u, ?_⟩
  rw [← degreeZeroCyclotomicAction_root hζ σ hσ hc, degreeZeroCyclotomicAction,
    AlgHom.comp_apply, AlgHom.comp_apply, classGroupCyclotomicAction_root]
  simpa only [map_pow, map_sub, map_one, map_mul, map_natCast] using
    congrArg ((degreeZeroClassGroupEquiv hc).symm.toIntLinearEquiv.conjAlgEquiv ℤ).toAlgHom hu

end TauCeti.CyclicCover
