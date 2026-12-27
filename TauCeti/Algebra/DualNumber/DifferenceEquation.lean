/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.DualNumber.Map
import TauCeti.Algebra.DualNumber.Units
import Mathlib.Tactic.LinearCombination

/-!
# Gauge equivalence of rank-one infinitesimal difference systems

The systems `1 + a ε` and `1 + b ε` are gauge equivalent exactly when `b - a` is an
additive coboundary.
-/

public section

open scoped DualNumber
open TrivSqZeroExt TauCeti

namespace AlgHom

variable {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]

/-- Two infinitesimal units are gauge equivalent precisely when the difference of the
parameters is an additive coboundary. -/
theorem exists_dualNumberMap_mul_eq_mul_iff (σ : S →ₐ[R] S) (a b : S) :
    (∃ g : S[ε], IsUnit g ∧ σ.dualNumberMap g * dualNumberUnit a = dualNumberUnit b * g) ↔
      ∃ x : S, σ x - x = b - a := by
  constructor
  · rintro ⟨g, hu, h⟩
    let u := hu.unit
    have e : Units.map σ.toRingHom.toIntAlgHom.dualNumberMap.toRingHom.toMonoidHom u *
        dualNumberUnit a = dualNumberUnit b * u := by
      apply Units.ext
      simp only [u, Units.val_mul, Units.coe_map, IsUnit.unit_spec,
        RingHom.coe_toMonoidHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      have hmap : (σ : S →+* S).toIntAlgHom.dualNumberMap g = σ.dualNumberMap g := by
        ext <;> simp
      rw [hmap]
      exact h
    have hp (x : S) : dualNumberUnitsMulEquiv S (dualNumberUnit x) =
        (1, Multiplicative.ofAdd x) := by
      rw [← dualNumberUnitsMulEquiv_symm_one_ofAdd, MulEquiv.apply_symm_apply]
    have he := congrArg (dualNumberUnitsMulEquiv S) e
    rw [map_mul, map_mul, RingHom.dualNumberUnitsMulEquiv_naturality, hp, hp] at he
    let x := (dualNumberUnitsMulEquiv S u).2.toAdd
    -- The second projection turns multiplication of units into addition, and the
    -- induced endomorphism acts on this coordinate by the underlying map of σ.
    have hx : σ x + a = b + x := by
      simpa [x] using congrArg (fun z ↦ z.2.toAdd) he
    exact ⟨x, by linear_combination hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨_, (dualNumberUnit x).isUnit, ?_⟩
    apply TrivSqZeroExt.ext
    · simp [coe_dualNumberUnit]
    · simp [coe_dualNumberUnit]
      linear_combination hx

/-- Every additive map killing coboundaries is invariant under infinitesimal gauge
equivalence. In particular this applies to invariant coefficient functionals. -/
theorem map_eq_map_of_dualNumberMap_mul_eq_mul {T : Type*} [AddGroup T] (σ : S →ₐ[R] S)
    (φ : S →+ T) (hφ : ∀ x, φ (σ x - x) = 0) {a b : S} (g : S[ε]) (hu : IsUnit g)
    (h : σ.dualNumberMap g * dualNumberUnit a = dualNumberUnit b * g) : φ a = φ b := by
  obtain ⟨x, hx⟩ := (σ.exists_dualNumberMap_mul_eq_mul_iff a b).mp ⟨g, hu, h⟩
  have he := hφ x
  rw [hx, map_sub, sub_eq_zero] at he
  exact he.symm

end AlgHom
