/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
public import TauCeti.RingTheory.FractionalIdeal.RelNorm

/-!
# The norm of Weil divisors along an integral extension

Let `B / A` be an integral extension of integral domains. The **norm** of Weil divisors on
`Spec B` (supported on the nonzero primes, `HeightOneSpectrum B`) sends the point divisor `[w]`
of a nonzero prime `w` of `B` to `f(w | v) [v]`, where `v = w ∩ A` is the prime below `w` and
`f(w | v)` is the inertia degree (`Ideal.inertiaDeg`), the dimension of `κ(w)` over `κ(v)`, which
is `0` by convention when that extension of residue fields is infinite. When `A` and `B` are
Dedekind domains and the residue field extensions are finite, for instance when `B` is a finite
`A`-module, this is the proper push-forward of cycles along `Spec B → Spec A`.

For a finite torsion-free extension of Dedekind domains whose extension of fraction fields is
separable, the norm corresponds to the relative norm `FractionalIdeal.relNorm` of invertible
fractional ideals under the Weil ≃ Cartier dictionary
`TauCeti.AlgebraicGeometry.WeilDivisor.fractionalIdealDivisor`, because the relative norm of `w`
is `v ^ f(w | v)`. In particular it carries the principal
divisor of `x ∈ Lˣ` to the principal divisor of its field norm `N_{L/K}(x)`.

## Main definitions

* `TauCeti.AlgebraicGeometry.WeilDivisor.relNorm A`: the norm
  `WeilDivisor (HeightOneSpectrum B) →+ WeilDivisor (HeightOneSpectrum A)`.

## Main results

* `TauCeti.AlgebraicGeometry.WeilDivisor.coeff_relNorm`: the coefficient of the norm at `v` is
  `Σ_{w ∣ v} f(w | v) · coeff_w D`.
* `TauCeti.AlgebraicGeometry.WeilDivisor.relNorm_relNorm`: transitivity in a tower `C / B / A`.
* `TauCeti.AlgebraicGeometry.WeilDivisor.fractionalIdealDivisor_relNorm`: the divisor of the
  relative norm of an invertible fractional ideal is the norm of its divisor.
* `TauCeti.AlgebraicGeometry.WeilDivisor.relNorm_principalDivisor`: the norm of the principal
  divisor of `x` is the principal divisor of `N_{L/K}(x)`.

## References

* W. Fulton, *Intersection theory*, §1.4.
* J. Neukirch, *Algebraic number theory*, Chapter I, §8 and Chapter III, §1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors

namespace TauCeti.AlgebraicGeometry.WeilDivisor

variable (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]

section Integral

variable [IsDomain A] [IsDomain B] [Algebra.IsIntegral A B]

/-- The **norm** of Weil divisors along an integral extension of integral domains `B / A`, which
sends the point divisor `[w]` of a nonzero prime `w` of `B` to `f(w | v) [v]`, for `v = w ∩ A`
the prime below `w` and `f(w | v)` the inertia degree: the dimension of `κ(w)` over `κ(v)`, or `0`
if it is infinite. When `A` and `B` are Dedekind domains and the residue field extensions are
finite (for instance when `B` is a finite `A`-module) this is the proper push-forward of cycles
along `Spec B → Spec A`. -/
noncomputable def relNorm :
    WeilDivisor (HeightOneSpectrum B) →+ WeilDivisor (HeightOneSpectrum A) :=
  Finsupp.liftAddHom fun w ↦ zmultiplesHom _ (w.asIdeal.inertiaDeg A • ofPoint (w.under A))

/-- The norm of the point divisor `[w]` is `f(w | v) [v]` for the prime `v = w ∩ A` below `w`. -/
@[simp]
theorem relNorm_ofPoint (w : HeightOneSpectrum B) :
    relNorm A (ofPoint w) = w.asIdeal.inertiaDeg A • ofPoint (w.under A) := by
  rw [relNorm, ← one_smul ℤ (ofPoint w), ← single_eq_zsmul_ofPoint,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]

/-- **The coefficients of the norm**: the coefficient of the norm of `D` at a prime `v` of `A` is
the sum of the coefficients of `D` at the primes `w` above `v`, weighted by the inertia degrees
`f(w | v)`. -/
theorem coeff_relNorm [DecidableEq (HeightOneSpectrum A)] (D : WeilDivisor (HeightOneSpectrum B))
    (v : HeightOneSpectrum A) :
    coeff (relNorm A D) v =
      ∑ w ∈ D.support with w.under A = v, (w.asIdeal.inertiaDeg A : ℤ) * coeff D w := by
  rw [relNorm, Finsupp.liftAddHom_apply, Finsupp.sum, coeff_eq_apply, _root_.sum_apply,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [zmultiplesHom_apply, ← coeff_eq_apply, coeff_zsmul, coeff_nsmul]
  by_cases h : w.under A = v
  · rw [ite_eq_left h, h, coeff_ofPoint_self, mul_one, coeff_eq_apply, mul_comm]
  · simp [coeff_ofPoint_of_ne (Ne.symm h), h]

/-- **Transitivity of the norm** of Weil divisors in a tower of integral domains `C / B / A`: the
inertia degrees multiply in towers. -/
@[simp]
theorem relNorm_relNorm {C : Type*} [CommRing C] [IsDomain C] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C] [Algebra.IsIntegral B C] [Algebra.IsIntegral A C]
    (D : WeilDivisor (HeightOneSpectrum C)) :
    relNorm A (relNorm B D) = relNorm A D := by
  refine DFunLike.congr_fun (Finsupp.addHom_ext (f := (relNorm A).comp (relNorm B))
    fun w n ↦ ?_) D
  rw [single_eq_zsmul_ofPoint, map_zsmul, map_zsmul]
  congr 1
  have hunder : (w.under B).under A = w.under A := HeightOneSpectrum.ext (Ideal.under_under _)
  simp only [AddMonoidHom.comp_apply, relNorm_ofPoint, map_nsmul, smul_smul, hunder,
    under_asIdeal]
  rw [mul_comm, ← Ideal.inertiaDeg_tower (R := A) (w.asIdeal.under B) w.asIdeal]

end Integral

section FractionalIdeal

attribute [local instance] FractionRing.liftAlgebra

variable {A} [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
  [Module.IsTorsionFree A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
  (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
  {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]

/-- **The divisor of a relative norm is the norm of the divisor.** Under the Weil ≃ Cartier
dictionary, the relative norm of invertible fractional ideals is the norm of Weil divisors: the
relative norm of a prime `w` is `v ^ f(w | v)` for the prime `v` below it. -/
@[simp]
theorem fractionalIdealDivisor_relNorm (I : (FractionalIdeal B⁰ L)ˣ) :
    fractionalIdealDivisor A K (Additive.ofMul (FractionalIdeal.relNorm A K I)) =
      relNorm A (fractionalIdealDivisor B L (Additive.ofMul I)) := by
  -- Compare both sides as homomorphisms of Weil divisors, through the inverse dictionary.
  have h : (fractionalIdealDivisor A K).comp ((FractionalIdeal.relNorm A K).toAdditive.comp
      (fractionalIdealDivisorAddEquiv B L).symm.toAddMonoidHom) = relNorm A := by
    refine Finsupp.addHom_ext fun w n ↦ ?_
    rw [single_eq_zsmul_ofPoint, map_zsmul, map_zsmul]
    congr 1
    have hw : (fractionalIdealDivisorAddEquiv B L).symm (ofPoint w) =
        Additive.ofMul (w.unitOfPrime L) := by
      rw [AddEquiv.symm_apply_eq, fractionalIdealDivisorAddEquiv_apply,
        fractionalIdealDivisor_unitOfPrime]
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hw,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, FractionalIdeal.relNorm_unitOfPrime_eq_pow,
      ofMul_pow, map_nsmul, relNorm_ofPoint, fractionalIdealDivisor_unitOfPrime]
  rw [← h]
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    ← fractionalIdealDivisorAddEquiv_apply, AddEquiv.symm_apply_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul]

/-- **The norm of a principal divisor is principal**: the norm of the principal divisor of
`x ∈ Lˣ` is the principal divisor of the field norm `N_{L/K}(x)`. -/
-- Not `@[simp]`: the field `K` occurs only on the right-hand side, so `simp` cannot infer it.
theorem relNorm_principalDivisor [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] (x : Lˣ) :
    relNorm A ((OrderSystem.ofDedekindDomain B L).principalDivisor (Additive.ofMul x)) =
      (OrderSystem.ofDedekindDomain A K).principalDivisor
        (Additive.ofMul (Units.map (Algebra.norm K : L →* K) x)) := by
  rw [← fractionalIdealDivisor_toPrincipalIdeal, ← fractionalIdealDivisor_toPrincipalIdeal,
    ← fractionalIdealDivisor_relNorm K, FractionalIdeal.relNorm_toPrincipalIdeal]

end FractionalIdeal

end TauCeti.AlgebraicGeometry.WeilDivisor
