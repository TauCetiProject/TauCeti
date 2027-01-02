/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Basic

/-!
# Algebra structures on Hecke rings and the ambient submonoid

For submonoids `Δ₁ ≤ Δ₂` of a group `G` that form Hecke pairs with `H`, the homomorphism
`HeckeCosetModule.mapSubmonoidRingHom` between the Hecke rings of `H` respects the algebra
structures over commutative coefficients.

For equal submonoids `Δ₁ = Δ₂` of a group `G` and a Hecke pair `(Δ₁, H)`, the Hecke rings of `H` in
`Δ₁` and in `Δ₂` are the same algebra: the inclusions `Δ₁ ≤ Δ₂` and `Δ₂ ≤ Δ₁` induce mutually
inverse homomorphisms (`HeckeCosetModule.mapSubmonoidRingHom`). This serves submonoids that agree
without being the same expression, such as `(⊤ : Submonoid G).prod ⊤` and `⊤`.

## Main definitions

* `HeckeCosetModule.submonoidCongr`: for `Δ₁ = Δ₂`, the algebra isomorphism of the two Hecke rings
  keeping every double coset.

## Main results

* `HeckeCosetModule.mapSubmonoidRingHom_algebraMap`: enlarging the submonoid respects the algebra
  structures.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open scoped HeckeCosetModule

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ₁ Δ₂ : Submonoid G} {H : Subgroup G}

variable (S : Type*) [CommSemiring S] [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H]

/-- The homomorphism `mapSubmonoidRingHom` between the Hecke rings of `H` in submonoids `Δ₁ ≤ Δ₂`
respects the algebra structures. -/
@[simp]
theorem mapSubmonoidRingHom_algebraMap (hΔ : Δ₁ ≤ Δ₂) (a : S) :
    mapSubmonoidRingHom S hΔ (algebraMap S (𝕋 Δ₁ H S) a) = algebraMap S (𝕋 Δ₂ H S) a := by
  simp only [algebraMap_eq_single, mapSubmonoidRingHom_single, HeckeCoset.map_one]

/-- **Hecke rings of equal submonoids are the same algebra**: for `Δ₁ = Δ₂`, the `S`-algebra
isomorphism `𝕋 Δ₁ H S ≃ₐ[S] 𝕋 Δ₂ H S` keeping every double coset. It serves submonoids that agree
without being the same expression, such as `(⊤ : Submonoid G).prod ⊤` and `⊤`. -/
noncomputable def submonoidCongr (hΔ : Δ₁ = Δ₂) : 𝕋 Δ₁ H S ≃ₐ[S] 𝕋 Δ₂ H S :=
  AlgEquiv.ofCommutes
    (RingEquiv.ofRingHom (mapSubmonoidRingHom S hΔ.le) (mapSubmonoidRingHom S hΔ.ge)
      (by rw [mapSubmonoidRingHom_comp, mapSubmonoidRingHom_id])
      (by rw [mapSubmonoidRingHom_comp, mapSubmonoidRingHom_id]))
    fun a ↦ by rw [RingEquiv.ofRingHom_apply, mapSubmonoidRingHom_algebraMap]

/-- `submonoidCongr` is the homomorphism `mapSubmonoidRingHom` induced by the inclusion
`Δ₁ ≤ Δ₂`. -/
theorem submonoidCongr_apply (hΔ : Δ₁ = Δ₂) (f : 𝕋 Δ₁ H S) :
    submonoidCongr S hΔ f = mapSubmonoidRingHom S hΔ.le f := by
  rw [submonoidCongr, AlgEquiv.ofCommutes_apply, RingEquiv.ofRingHom_apply]

/-- `submonoidCongr` keeps every double coset. -/
@[simp]
theorem submonoidCongr_single (hΔ : Δ₁ = Δ₂) (D : HeckeCoset Δ₁ H H) (b : S) :
    submonoidCongr S hΔ (single S D b) = single S (D.map hΔ.le le_rfl le_rfl) b := by
  rw [submonoidCongr_apply, mapSubmonoidRingHom_single]

/-- The coefficient of the image of `D` in `submonoidCongr S hΔ f` is that of `D` in `f`. -/
@[simp]
theorem submonoidCongr_apply_map (hΔ : Δ₁ = Δ₂) (f : 𝕋 Δ₁ H S) (D : HeckeCoset Δ₁ H H) :
    submonoidCongr S hΔ f (D.map hΔ.le le_rfl le_rfl) = f D := by
  subst hΔ
  rw [HeckeCoset.map_id, submonoidCongr_apply, mapSubmonoidRingHom_id, RingHom.id_apply]

/-- The inverse of `submonoidCongr` is `submonoidCongr` for the reversed equality. -/
@[simp]
theorem submonoidCongr_symm (hΔ : Δ₁ = Δ₂) :
    (submonoidCongr S hΔ : 𝕋 Δ₁ H S ≃ₐ[S] 𝕋 Δ₂ H S).symm = submonoidCongr S hΔ.symm :=
  (rfl)

end HeckeCosetModule
