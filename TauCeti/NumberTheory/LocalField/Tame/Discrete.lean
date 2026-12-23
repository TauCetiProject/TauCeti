/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.TameGroup
public import TauCeti.NumberTheory.LocalField.Tame.Quotient

/-!
# The discrete tame group in the tame quotient of a local field

Let `K` be a nonarchimedean local field with residue field of order `q`. Let `σ` be an arithmetic
Frobenius lift, and let `τ` be an element of inertia. In the tame quotient `G_K^t` they satisfy the
Iwasawa relation `σ τ σ⁻¹ = τ ^ q`. This file proves that they satisfy no other relation if `τ` is
not in wild inertia: the abstract subgroup of `G_K^t` that they generate is a copy of the group
`TauCeti.TameGroup q`. If the tame character of `τ` topologically generates `ℤ̂^{(p')}(1)`, this
subgroup is dense in `G_K^t`.

Mathematically, `TauCeti.TameGroup q` is the group `ℤ[1/q] ⋊ ℤ`, where `arithFrob` acts by
multiplication by `q`. This identification is not proved here.

This is the first step in the discretization of the Weil group, which replaces the tame quotient by
this finitely presented group.

## Main results

* `TauCeti.IsArithFrobeniusLift.tameGroupLift_injective`: the homomorphism from the tame group to
  `G_K^t` given by `σ` and `τ` is injective if `τ` is not in wild inertia.
* `TauCeti.IsArithFrobeniusLift.denseRange_tameGroupLift`: it has dense image if the tame character
  of `τ` topologically generates `ℤ̂^{(p')}(1)`.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
* K. Iwasawa, *On Galois groups of local fields*, Trans. Amer. Math. Soc. 80 (1955).
-/

public section

open ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

namespace IsArithFrobeniusLift

variable {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K}

/-- **The discrete tame group.** Let `σ` be an arithmetic Frobenius lift and let `τ` be an element
of inertia that is not in wild inertia. Their classes satisfy no relation other than the
consequences of `σ τ σ⁻¹ = τ ^ q`: the homomorphism from the tame group to the tame quotient is
injective. -/
theorem tameGroupLift_injective (hσ : IsArithFrobeniusLift K σ)
    (hτ : (τ : Field.absoluteGaloisGroup K) ∉ wildInertiaSubgroup K) :
    Function.Injective
      (TameGroup.lift (hσ.toTameQuotient_mul_toTameQuotient_mul_inv τ.property)) := by
  refine TameGroup.injective_of_not_isOfFinOrder ?_ fun n hn ↦ ?_
  · -- The tame character of `τ` is nontrivial, and the Tate module is torsion-free.
    rw [TameGroup.lift_τ, ← tameInertiaHom_inertiaTameCharacter]
    exact fun h ↦ not_isOfFinOrder_of_isMulTorsionFree
      (mt (inertiaTameCharacter_eq_one_iff τ.property).1 hτ)
      ((Function.Injective.isOfFinOrder_iff (f := (tameInertiaHom K).toMonoidHom)
        (tameInertiaHom_injective K)).1 h)
  · -- The unramified coordinate of a power of `σ` is its exponent, and that of `τ` is zero.
    obtain ⟨k, hk⟩ := hn
    have := congrArg (tameQuotientToZHat K) hk
    simp only [TameGroup.lift_τ, TameGroup.lift_arithFrob, map_zpow, hσ.tameQuotientToZHat_eq_gen,
      ← tameInertiaHom_inertiaTameCharacter, tameQuotientToZHat_tameInertiaHom, one_zpow] at this
    refine Multiplicative.ofAdd.injective (zHat.ofInt_injective ?_)
    rw [zHat.ofInt_ofAdd, ← this, ofAdd_zero, map_one]

/-- **Density.** If the tame character of `τ` topologically generates `ℤ̂^{(p')}(1)`, the image of
the tame group is dense in the tame quotient. -/
theorem denseRange_tameGroupLift (hσ : IsArithFrobeniusLift K σ)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    DenseRange (TameGroup.lift (hσ.toTameQuotient_mul_toTameQuotient_mul_inv τ.property)) := by
  have h := hσ.topologicalClosure_closure_tameQuotient_eq_top hτ
  rw [← toTameQuotient_apply, ← toTameQuotient_apply, Set.pair_comm] at h
  rwa [DenseRange, ← MonoidHom.coe_range, Subgroup.dense_iff_topologicalClosure_eq_top,
    TameGroup.range_eq_closure, TameGroup.lift_τ, TameGroup.lift_arithFrob]

end IsArithFrobeniusLift

end TauCeti
