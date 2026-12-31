/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.One

/-!
# Hecke coset modules along a homomorphism, for preimage subgroups

Let `φ : M → G` be a homomorphism of groups, `H₁` and `H₂` subgroups of `G`, and `Δ` and `Δ'`
submonoids of `M` and `G` with `φ(Δ) ⊆ Δ'`. The map `φ⁻¹(H₁) g φ⁻¹(H₂) ↦ H₁ φ(g) H₂` sends double
cosets in `Δ` to double cosets in `Δ'`. This file defines it and its linear extension to Hecke coset
modules. For the images of subgroups of `M` instead of the preimages of subgroups of `G`, see
`HeckeCoset.mapHom`.

In general the map is not injective and its linear extension is not multiplicative. Both hold for
the positive elements of a Levi subgroup, see `Subgroup.HasIwahoriFactorization.heckeRingHom`.

## Main definitions

* `HeckeCoset.mapComap`: the map on double cosets.
* `HeckeCosetModule.mapComap`: its linear extension.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule

variable {G M : Type*} [Group G] [Group M]

namespace HeckeCoset

variable {φ : M →* G} {Δ : Submonoid M} {Δ' : Submonoid G} {H₁ H₂ H : Subgroup G}

/-- **The map on double cosets along a homomorphism** `φ : M → G`, for the preimages of two
subgroups of `G`: it sends `φ⁻¹(H₁) g φ⁻¹(H₂)` to `H₁ φ(g) H₂`. -/
def mapComap (hΔ : Δ.map φ ≤ Δ') (H₁ H₂ : Subgroup G) (D : HeckeCoset Δ (H₁.comap φ) (H₂.comap φ)) :
    HeckeCoset Δ' H₁ H₂ :=
  (mapHom φ D).map hΔ (map_comap_le φ H₁) (map_comap_le φ H₂)

/-- `mapComap` sends the double coset of `g` to the double coset of `φ g`. -/
@[simp]
theorem mapComap_mk (hΔ : Δ.map φ ≤ Δ') (g : Δ) :
    mapComap hΔ H₁ H₂ (mk _ _ g) = mk H₁ H₂ ⟨φ g, hΔ (Submonoid.mem_map_of_mem φ g.property)⟩ := by
  rw [mapComap, mapHom_mk, map_mk]
  exact mk_congr_val rfl

/-- `mapComap` preserves the identity double coset. -/
@[simp]
theorem mapComap_one (hΔ : Δ.map φ ≤ Δ') :
    mapComap hΔ H H (1 : HeckeCoset Δ (H.comap φ) (H.comap φ)) = 1 := by
  rw [mapComap, mapHom_one, map_one]

/-- The chosen representative of the image of `D` lies in the double coset of the image of the
chosen representative of `D`. -/
theorem rep_mapComap_mem_doubleCoset (hΔ : Δ.map φ ≤ Δ')
    (D : HeckeCoset Δ (H₁.comap φ) (H₂.comap φ)) :
    ((mapComap hΔ H₁ H₂ D).rep : G) ∈ doubleCoset (φ D.rep) H₁ H₂ := by
  have h := rep_mk_mem_doubleCoset (H₁ := H₁) (H₂ := H₂)
    (⟨φ D.rep, hΔ (Submonoid.mem_map_of_mem φ D.rep.property)⟩ : Δ')
  rwa [← mapComap_mk, mk_rep] at h

end HeckeCoset

namespace HeckeCosetModule

variable (R : Type*) [Semiring R] {φ : M →* G} {Δ : Submonoid M} {Δ' : Submonoid G}
  {H₁ H₂ H : Subgroup G}

/-- The `R`-linear extension of `HeckeCoset.mapComap`. -/
noncomputable def mapComap (hΔ : Δ.map φ ≤ Δ') (H₁ H₂ : Subgroup G) :
    HeckeCosetModule Δ (H₁.comap φ) (H₂.comap φ) R →ₗ[R] HeckeCosetModule Δ' H₁ H₂ R :=
  Finsupp.lmapDomain R R (HeckeCoset.mapComap hΔ H₁ H₂)

/-- `mapComap` sends the basis element of `D` to the basis element of its image. -/
@[simp]
theorem mapComap_single (hΔ : Δ.map φ ≤ Δ') (D : HeckeCoset Δ (H₁.comap φ) (H₂.comap φ)) (r : R) :
    mapComap R hΔ H₁ H₂ (single R D r) = single R (HeckeCoset.mapComap hΔ H₁ H₂ D) r :=
  mapDomain_single R _ D r

/-- `mapComap` preserves the identity. -/
@[simp]
theorem mapComap_one (hΔ : Δ.map φ ≤ Δ') :
    mapComap R hΔ H H (1 : 𝕋 Δ (H.comap φ) R) = (1 : 𝕋 Δ' H R) := by
  rw [one_def, one_def, mapComap_single, HeckeCoset.mapComap_one]

/-- If `HeckeCoset.mapComap` is injective, then the coefficient of `mapComap R hΔ H₁ H₂ f` at the
image of `D` is that of `f` at `D`. -/
theorem mapComap_apply_mapComap {hΔ : Δ.map φ ≤ Δ'}
    (hinj : Function.Injective (HeckeCoset.mapComap hΔ H₁ H₂))
    (f : HeckeCosetModule Δ (H₁.comap φ) (H₂.comap φ) R)
    (D : HeckeCoset Δ (H₁.comap φ) (H₂.comap φ)) :
    mapComap R hΔ H₁ H₂ f (HeckeCoset.mapComap hΔ H₁ H₂ D) = f D :=
  Finsupp.mapDomain_apply_of_injective hinj f D

/-- The coefficients of `mapComap R hΔ H₁ H₂ f` outside the image of `HeckeCoset.mapComap` are
zero. -/
theorem mapComap_apply_of_notMem_range (hΔ : Δ.map φ ≤ Δ')
    (f : HeckeCosetModule Δ (H₁.comap φ) (H₂.comap φ) R) {E : HeckeCoset Δ' H₁ H₂}
    (hE : E ∉ Set.range (HeckeCoset.mapComap hΔ H₁ H₂)) : mapComap R hΔ H₁ H₂ f E = 0 :=
  Finsupp.mapDomain_of_notMem_range f E hE

/-- If `HeckeCoset.mapComap` is injective, then so is its linear extension. -/
theorem mapComap_injective {hΔ : Δ.map φ ≤ Δ'}
    (hinj : Function.Injective (HeckeCoset.mapComap hΔ H₁ H₂)) :
    Function.Injective (mapComap R hΔ H₁ H₂) :=
  Finsupp.mapDomain_injective hinj

end HeckeCosetModule
