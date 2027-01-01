/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.Examples.LinearAlgebra.RootSystem.HodgeInvariants
import TauCeti.LinearAlgebra.RootSystem.ComponentCoset
import TauCeti.RepresentationTheory.Cyclic.ComponentCoset

/-!
# Checks for component cosets

* For `τ = 1`, a nonempty component coset requires the difference `0`, and it is everything.
* On `ℤ` with `τ = -1`, the equation `-2 x = 2` has the unique solution `x = -1`. The difference `1`
  has no solution, and the classes modulo `2` differ.
* For the norm-one torus of a ramified quadratic extension, inertia acts on the cocharacter lattice
  `ℤ` by the sign and Frobenius acts trivially on the inertia coinvariants `ℤ/2`. The component
  coset of the generator `1`, for an element `b` whose Kottwitz class is the nonzero one, is all of
  `ℤ/2`.
* The component maps for the second projection `ℤ² → ℤ` and the reduction `ℤ → ℤ/2`, both with
  trivial action, are surjective. For the sum `ℤ² → ℤ`, where `τ` exchanges the coordinates, the
  component map is not surjective, since `1` is not in its image. Here `τ` acts on the kernel by the
  sign, with coinvariants `ℤ/2`.
-/

open Representation RootPairing

/-! ### The trivial action -/

section Trivial

variable {G A : Type*} [Group G] [AddCommGroup A] (κ : G →* Multiplicative A) (m : A) (b : G)

example (h : (κ.componentCoset (LinearMap.id : A →ₗ[ℤ] A) m b : Set A).Nonempty) :
    m - (κ b).toAdd = 0 ∧ κ.componentCoset (LinearMap.id : A →ₗ[ℤ] A) m b = ⊤ := by
  rw [MonoidHom.nonempty_componentCoset_id_iff] at h
  exact ⟨by simp [h], MonoidHom.componentCoset_id_eq_top h⟩

end Trivial

/-! ### The sign on `ℤ` -/

section Sign

-- The equation `-2 x = 2` has the unique solution `-1`.
example (x : ℤ) :
    x ∈ (MonoidHom.id (Multiplicative ℤ)).componentCoset
      ((AddEquiv.neg ℤ).toIntLinearEquiv : ℤ →ₗ[ℤ] ℤ) 2 1 ↔ x = -1 := by
  simp
  omega

-- The equation `-2 x = 1` has no solution.
example : ¬((MonoidHom.id (Multiplicative ℤ)).componentCoset
    ((AddEquiv.neg ℤ).toIntLinearEquiv : ℤ →ₗ[ℤ] ℤ) 1 1 : Set ℤ).Nonempty := by
  rintro ⟨x, hx⟩
  simp at hx
  omega

-- Accordingly the classes of `0` and `1` in the coinvariants differ.
example : ((MonoidHom.id (Multiplicative ℤ)).toCoinvariants
    (AddEquiv.neg ℤ).zpowersRepresentation 1).toAdd ≠
      Coinvariants.mk (AddEquiv.neg ℤ).zpowersRepresentation 1 := fun h ↦ by
  simpa using congr(TauCeti.intZPowersRepresentationNegCoinvariantsEquiv $h)

end Sign

/-! ### The ramified norm-one torus -/

section NormOneTorus

open TauCeti.Examples.HodgeInvariants

variable {ι G : Type*} [IsEmpty ι] [Group G] (P : RootPairing ι ℤ ℤ ℤ)
  (κ : G →* Multiplicative
    (Coinvariants (P.fundamentalGroupRepresentation ((normOneTorusAction P).comp
      (⊤ : Subgroup ℤˣ).subtype))))

-- The class of the generator `1` in the inertia coinvariants is not zero.
example : P.hodgeSharp ((normOneTorusAction P).comp (⊤ : Subgroup ℤˣ).subtype) 1 ≠ 0 := fun h ↦ by
  obtain ⟨-, -, h1⟩ := exists_coinvariants_normOneTorusAction_equiv P
  rw [← compMap_hodgeSharp_comp (f := (⊤ : Subgroup ℤˣ).subtype), h, map_zero] at h1
  exact h1 rfl

-- If `b` has this class, its component coset is everything.
example (b : G)
    (hb : (κ b).toAdd = P.hodgeSharp ((normOneTorusAction P).comp (⊤ : Subgroup ℤˣ).subtype) 1) :
    P.componentCoset (normOneTorusAction P) ⊤ 1 κ 1 b = ⊤ := by
  ext
  simp [hb]

end NormOneTorus

/-! ### Component maps -/

section Lifting

-- The second projection gives the surjection `ℤ² → ℤ`.
example : ((MonoidHom.id (Multiplicative (ℤ × ℤ))).componentCoset
    (LinearMap.id : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) 0 1).map (LinearMap.snd ℤ ℤ ℤ).toAffineMap = ⊤ := by
  rw [MonoidHom.componentCoset_id_eq_top (by simp)]
  exact AffineMap.map_top_of_surjective _ (LinearMap.snd_surjective (R := ℤ))

-- The reduction modulo `2` gives the surjection `ℤ → ℤ/2`, with torsion in the target.
example : ((MonoidHom.id (Multiplicative ℤ)).componentCoset (LinearMap.id : ℤ →ₗ[ℤ] ℤ) 0 1).map
    (Int.castAddHom (ZMod 2)).toIntLinearMap.toAffineMap = ⊤ := by
  rw [MonoidHom.componentCoset_id_eq_top (by simp)]
  exact AffineMap.map_top_of_surjective _ ZMod.intCast_surjective

-- For the sum `ℤ² → ℤ` and the exchange of coordinates, `1` is not in the image.
example : ((MonoidHom.id (Multiplicative (ℤ × ℤ))).componentCoset
      (LinearEquiv.prodComm ℤ ℤ ℤ : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) 0 1).map
        (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).toAffineMap ≠
    (MonoidHom.id (Multiplicative ℤ)).componentCoset (LinearMap.id : ℤ →ₗ[ℤ] ℤ) 0 1 := fun h ↦ by
  have h1 : (1 : ℤ) ∈ (MonoidHom.id (Multiplicative ℤ)).componentCoset
      (LinearMap.id : ℤ →ₗ[ℤ] ℤ) 0 1 := by simp
  rw [← h, AffineSubspace.mem_map] at h1
  obtain ⟨⟨x, y⟩, hxy, h1⟩ := h1
  simp at hxy h1
  omega

end Lifting
