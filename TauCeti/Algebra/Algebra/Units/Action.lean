/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.Algebra.GroupAction.TypeTags

/-!
# Algebra automorphisms acting on the units

The automorphisms of an `R`-algebra `A` act on `Aˣ`, and through `Additive.distribMulAction` on
`Additive Aˣ`. This file relates that action to the evaluation of the automorphism on `A`, and shows
that it fixes the units coming from `R`.

## Main results

* `AlgEquiv.coe_toMul_smul`: the element of `A` underlying `g • u` is `g u`.
* `AlgEquiv.unitsMap_toRingEquiv`: `g • u` is the image of `u` under the ring automorphism `g`.
* `AlgEquiv.smul_units_eq_self_iff`: a unit is fixed exactly when its underlying element is fixed.
* `AlgEquiv.smul_units_map_algebraMap`: the units coming from `R` are fixed.
-/

public section

/-- The action of an algebra automorphism `g` on a unit `u`, written additively, is evaluation of
`g` at the element underlying `u`. -/
theorem AlgEquiv.coe_toMul_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (g : A ≃ₐ[R] A) (u : Additive Aˣ) : ((g • u).toMul : A) = g (u.toMul : A) := by
  rw [Additive.toMul_smul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]

/-- The map on units induced by the ring automorphism underlying `g` is the action of `g`. -/
theorem AlgEquiv.unitsMap_toRingEquiv {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (g : A ≃ₐ[R] A) (u : Aˣ) : Units.map g.toRingEquiv.toMonoidHom u = g • u :=
  Units.ext <| by simp [AlgEquiv.smul_units_def]

/-- An algebra automorphism fixes a unit if and only if it fixes its underlying element. -/
theorem AlgEquiv.smul_units_eq_self_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (g : A ≃ₐ[R] A) (u : Aˣ) : g • u = u ↔ g • (u : A) = u := by
  rw [← Units.val_injective.eq_iff, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass, AlgEquiv.smul_def]

-- Not a `simp` lemma: the `simp` lemma `AlgEquiv.smul_units_def` rewrites its left-hand side.
/-- An algebra automorphism fixes the units coming from the base ring. -/
theorem AlgEquiv.smul_units_map_algebraMap {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (g : A ≃ₐ[R] A) (a : Rˣ) :
    g • Units.map (algebraMap R A : R →* A) a = Units.map (algebraMap R A : R →* A) a :=
  (g.smul_units_eq_self_iff _).2 <| by simp
