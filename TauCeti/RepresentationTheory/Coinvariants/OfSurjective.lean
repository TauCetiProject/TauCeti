/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Recognition of the module of coinvariants

Let `ρ` be a representation of a monoid `G` on `V`. A surjective linear map `T : V → W` that is
constant on the orbits of `G`, and whose kernel is contained in the kernel of `V → V_G`, identifies
the module of coinvariants `V_G` with `W`.

## Main definitions

* `Representation.Coinvariants.equivOfSurjective`: the linear equivalence `V_G ≃ W` induced by `T`.

## Main results

* `Representation.Coinvariants.equivOfSurjective_mk`: it sends the class of `v` to `T v`.
* `Representation.Coinvariants.equivOfSurjective_symm_apply`: its inverse sends `T v` to the class
  of `v`.
-/

public section

namespace Representation.Coinvariants

variable {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} (T : V →ₗ[k] W) (hT : ∀ g v, T (ρ g v) = T v)
  (hker : ∀ v, T v = 0 → v ∈ ker ρ) (hsurj : Function.Surjective T)

/-- A surjective linear map `T : V → W` that is constant on the orbits of `G`, and whose kernel is
contained in the kernel of `V → V_G`, induces a linear equivalence `V_G ≃ W`. -/
noncomputable def equivOfSurjective : Coinvariants ρ ≃ₗ[k] W :=
  .ofBijective (lift ρ T fun g ↦ LinearMap.ext (hT g)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := mk_surjective ρ x
      exact (mk_eq_zero ρ).2 (hker v ((lift_mk _ _ _ v).symm.trans hx))
    · obtain ⟨v, rfl⟩ := hsurj w
      exact ⟨mk ρ v, lift_mk _ _ _ v⟩

/-- `Representation.Coinvariants.equivOfSurjective` sends the class of `v` to `T v`. -/
@[simp]
theorem equivOfSurjective_mk (v : V) : equivOfSurjective T hT hker hsurj (mk ρ v) = T v := by
  rw [equivOfSurjective]
  exact (LinearEquiv.ofBijective_apply _ _).trans (lift_mk ρ T _ v)

/-- The inverse of `Representation.Coinvariants.equivOfSurjective` sends `T v` to the class of
`v`. -/
@[simp]
theorem equivOfSurjective_symm_apply (v : V) :
    (equivOfSurjective T hT hker hsurj).symm (T v) = mk ρ v :=
  (LinearEquiv.symm_apply_eq _).2 (equivOfSurjective_mk T hT hker hsurj v).symm

end Representation.Coinvariants
