/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Complex conjugates of Brauer characters

The values of a complex Brauer character `φ` are sums of roots of unity, so that
`conj (φ g) = φ g⁻¹`, as for ordinary characters (`Representation.conj_char`). Equivalently, the
complex conjugate of the Brauer character of a representation is the Brauer character of its dual
(`Representation.brauerCharacter_dual`).

## Main results

* `TauCeti.conj_rootsOfUnityLift`: complex conjugation of the lift of a root of unity.
* `Representation.conj_brauerCharacter`: complex conjugation of a Brauer character value inverts
  the group element.
-/

public section

namespace TauCeti

/-- Complex conjugation of the lift of `x` along an identification of roots of unity is the lift of
`x⁻¹`. -/
@[simp]
theorem conj_rootsOfUnityLift {k : Type*} [Field k] {m : ℕ} [NeZero m]
    (τ : rootsOfUnity m k ≃* rootsOfUnity m ℂ) (x : k) :
    (starRingEnd ℂ) (rootsOfUnityLift τ x) = rootsOfUnityLift τ x⁻¹ := by
  by_cases hx : x ^ m = 1
  · rw [rootsOfUnityLift_of_pow_eq_one τ hx,
      rootsOfUnityLift_of_pow_eq_one τ (by rw [inv_pow, hx, inv_one] : x⁻¹ ^ m = 1),
      Complex.conj_rootsOfUnity (Subtype.property _), ← Subgroup.coe_inv, ← map_inv]
    congr 3
    ext
    simp
  · rw [rootsOfUnityLift_of_pow_ne_one τ hx,
      rootsOfUnityLift_of_pow_ne_one τ (by rwa [inv_pow, ne_eq, inv_eq_one]), map_zero]

end TauCeti

namespace Representation

open TauCeti

/-- **Complex conjugation of a Brauer character value inverts the group element.** -/
@[simp]
theorem conj_brauerCharacter {k G V : Type*} [Field k] {m : ℕ} [NeZero m] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (p : ℕ)
    (τ : rootsOfUnity m k ≃* rootsOfUnity m ℂ) (ρ : Representation k G V) (g : G) :
    (starRingEnd ℂ) (ρ.brauerCharacter p τ g) = ρ.brauerCharacter p τ g⁻¹ := by
  have hroots : (ρ g⁻¹).charpoly.roots = (ρ g).charpoly.roots.map (·⁻¹) := by
    simpa [Polynomial.aroots_def] using ρ.aroots_charpoly_apply_inv (S := k) g
  by_cases hg : p.Coprime (orderOf g)
  · rw [brauerCharacter_of_coprime p τ ρ hg,
      brauerCharacter_of_coprime p τ ρ (by rwa [orderOf_inv]),
      hroots, Multiset.map_map, map_multiset_sum, Multiset.map_map]
    simp only [Function.comp_def, conj_rootsOfUnityLift]
  · rw [brauerCharacter_of_not_coprime p τ ρ hg,
      brauerCharacter_of_not_coprime p τ ρ (by rwa [orderOf_inv]), map_zero]

end Representation
