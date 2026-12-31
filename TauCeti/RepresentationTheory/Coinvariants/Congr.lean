/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Coinvariants

/-!
# Isomorphisms on coinvariants

An equivalence `e` between two representations of a monoid `G` induces an isomorphism between their
coinvariants. Its underlying linear map is Mathlib's `Representation.Coinvariants.map`, so the
results on that map apply to it, and it is compatible with identities, composites and inverses.

## Main definitions

* `Representation.Coinvariants.congr e`: the isomorphism of coinvariants induced by an equivalence
  of representations `e`.
-/

public section

namespace Representation.Coinvariants

variable {k G V W U : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] {ρ : Representation k G V}
  {σ : Representation k G W} {τ : Representation k G U}

/-- **An equivalence of representations induces an isomorphism on coinvariants.** -/
noncomputable def congr (e : ρ.Equiv σ) : Coinvariants ρ ≃ₗ[k] Coinvariants σ :=
  .ofBijective (map ρ σ e.toIntertwiningMap)
    (e.toIntertwiningMap.coinvariantsMap_bijective e.toLinearEquiv.bijective)

/-- The linear map underlying the isomorphism on coinvariants is the one induced by the
intertwining map underlying the equivalence. -/
@[simp]
theorem toLinearMap_congr (e : ρ.Equiv σ) :
    (congr e).toLinearMap = map ρ σ e.toIntertwiningMap :=
  LinearMap.ext fun c ↦ by rw [congr, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply]

/-- The isomorphism on coinvariants sends the class of `v` to the class of `e v`. -/
@[simp]
theorem congr_mk (e : ρ.Equiv σ) (v : V) : congr e (mk ρ v) = mk σ (e v) := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_congr, map_mk, Equiv.coe_toIntertwiningMap]

variable (ρ) in
/-- The identity induces the identity on coinvariants. -/
@[simp]
theorem congr_refl : congr (.refl ρ) = LinearEquiv.refl k (Coinvariants ρ) :=
  LinearEquiv.toLinearMap_injective <| hom_ext <| LinearMap.ext fun v ↦ by simp

/-- A composite equivalence induces the composite on coinvariants. -/
@[simp]
theorem congr_trans (e : ρ.Equiv σ) (e' : σ.Equiv τ) :
    congr (e.trans e') = (congr e).trans (congr e') :=
  LinearEquiv.toLinearMap_injective <| hom_ext <| LinearMap.ext fun v ↦ by simp

/-- The inverse equivalence induces the inverse on coinvariants. -/
@[simp]
theorem congr_symm (e : ρ.Equiv σ) : congr e.symm = (congr e).symm := by
  ext c
  obtain ⟨w, rfl⟩ := mk_surjective σ c
  simp [LinearEquiv.eq_symm_apply]

/-- The inverse of the isomorphism on coinvariants sends the class of `w` to the class of
`e.symm w`. -/
@[simp]
theorem congr_symm_mk (e : ρ.Equiv σ) (w : W) : (congr e).symm (mk σ w) = mk ρ (e.symm w) := by
  rw [← congr_symm, congr_mk]

end Representation.Coinvariants
