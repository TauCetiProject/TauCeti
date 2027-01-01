/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Degree

import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

/-!
# Transporting Hecke rings along an injective group homomorphism

A group homomorphism `φ : G →* K` carries a Hecke triple `(Δ, H₁, H₂)` of `G` to the Hecke triple
`(φ Δ, φ H₁, φ H₂)` of `K` (`IsHeckeTriple.map`), and the double coset `H₁ g H₂` to
`φ(H₁) φ(g) φ(H₂)` (`HeckeCoset.mapHom`). When `φ` is injective, it carries the double cosets of
`Δ` bijectively to those of `φ Δ`, and Shimura's multiplicities to the same numbers
(`DoubleCoset.multiplicity_map_of_injective`), so pushing coefficients forward is a ring
isomorphism `𝕋 Δ H R ≃+* 𝕋 (φ Δ) (φ H) R` that preserves degrees.

This is the step from a Hecke ring of a group to the same Hecke ring inside a bigger group, such
as `GL_n(ℚ) ⊆ GL_n(ℚ_p)`, where the subgroup-extension isomorphism
`HeckeCosetModule.mapSubgroupRingEquiv` can then be applied.

## Main definitions

* `HeckeCoset.mapHomEquiv`: `HeckeCoset.mapHom` as an equivalence, for injective `φ`.
* `HeckeCosetModule.mapHomRingEquiv`: the ring isomorphism `𝕋 Δ H R ≃+* 𝕋 (φ Δ) (φ H) R`.

## Main results

* `HeckeCoset.mapHom_bijective`, `HeckeCoset.degree_mapHom`: for injective `φ`,
  `HeckeCoset.mapHom` is a bijection preserving degrees.
* `HeckeCosetModule.deg_mapHomRingEquiv`: the degree homomorphisms agree.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule

variable {G K : Type*} [Group G] [Group K] {φ : G →* K}

namespace HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- `mapHom φ` is injective for injective `φ`. -/
theorem mapHom_injective (hφ : Function.Injective φ) :
    Function.Injective (mapHom φ : HeckeCoset Δ H₁ H₂ → _) := by
  intro D₁ D₂ h
  induction D₁ using HeckeCoset.induction with
  | h g₁ =>
  induction D₂ using HeckeCoset.induction with
  | h g₂ =>
  refine mk_eq_mk_of_mem ((mem_doubleCoset_image_iff hφ _ _ _ _).mp ?_)
  rw [← coe_map, ← coe_map]
  rw [mapHom_mk, mapHom_mk] at h
  have h' := (mem_toSet_iff (g := ⟨φ g₁, Submonoid.mem_map_of_mem φ g₁.property⟩)).mpr h
  rwa [toSet_mk] at h'

/-- `mapHom φ` is a bijection for injective `φ`. -/
theorem mapHom_bijective (hφ : Function.Injective φ) :
    Function.Bijective (mapHom φ : HeckeCoset Δ H₁ H₂ → _) :=
  ⟨mapHom_injective hφ, mapHom_surjective φ⟩

/-- `mapHom φ` as an equivalence, for injective `φ`. -/
noncomputable def mapHomEquiv (hφ : Function.Injective φ) :
    HeckeCoset Δ H₁ H₂ ≃ HeckeCoset (Δ.map φ) (H₁.map φ) (H₂.map φ) :=
  Equiv.ofBijective _ (mapHom_bijective hφ)

/-- `mapHomEquiv` acts by `mapHom`. -/
@[simp]
theorem mapHomEquiv_apply (hφ : Function.Injective φ) (D : HeckeCoset Δ H₁ H₂) :
    mapHomEquiv hφ D = mapHom φ D :=
  (rfl)

/-- **`mapHom` preserves degrees**: the decomposition quotients correspond through `φ`. -/
@[simp]
theorem degree_mapHom (hφ : Function.Injective φ) (D : HeckeCoset Δ H₁ H₂) :
    (mapHom φ D).degree = D.degree := by
  induction D using HeckeCoset.induction with
  | h g =>
    rw [mapHom_mk, degree_mk, degree_mk]
    exact Nat.card_congr (decompQuotientEquivMapOfInjective φ hφ H₁ H₂ g).symm

end HeckeCoset

namespace HeckeCosetModule

variable {Δ : Submonoid G} {H₁ H₂ H : Subgroup G}

section LinearEquiv

variable (R : Type*) [Semiring R] (hφ : Function.Injective φ)

/-- Pushing the coefficients of a combination of double cosets forward along
`HeckeCoset.mapHom φ`, an `R`-linear equivalence for injective `φ`. -/
noncomputable def mapHomLinearEquiv :
    HeckeCosetModule Δ H₁ H₂ R ≃ₗ[R] HeckeCosetModule (Δ.map φ) (H₁.map φ) (H₂.map φ) R :=
  Finsupp.mapDomain.linearEquiv R R (HeckeCoset.mapHomEquiv hφ)

/-- Evaluating `mapHomLinearEquiv` at a mapped coset recovers the source coefficient. -/
@[simp]
theorem mapHomLinearEquiv_apply_mapHom (f : HeckeCosetModule Δ H₁ H₂ R)
    (D : HeckeCoset Δ H₁ H₂) : mapHomLinearEquiv R hφ f (HeckeCoset.mapHom φ D) = f D :=
  Finsupp.mapDomain_apply_of_injective (HeckeCoset.mapHom_injective hφ) f D

/-- `mapHomLinearEquiv` sends the basis element of `D` to the basis element of `mapHom φ D`. -/
@[simp]
theorem mapHomLinearEquiv_single (D : HeckeCoset Δ H₁ H₂) (b : R) :
    mapHomLinearEquiv R hφ (single R D b) = single R (HeckeCoset.mapHom φ D) b :=
  mapDomain_single R _ D b

end LinearEquiv

section RingEquiv

variable (R : Type*) [Semiring R] [IsHeckeTriple Δ H H] (hφ : Function.Injective φ)

/-- `mapHomLinearEquiv` sends structure constants to structure constants: the multiplicities
agree by `DoubleCoset.multiplicity_map_of_injective`, after moving the chosen representatives
within their double cosets. -/
theorem mapHomLinearEquiv_structureConstants (D₁ D₂ : HeckeCoset Δ H H) :
    mapHomLinearEquiv R hφ (structureConstants R H H H D₁.rep D₂.rep) =
      structureConstants R (H.map φ) (H.map φ) (H.map φ) (HeckeCoset.mapHom φ D₁).rep
        (HeckeCoset.mapHom φ D₂).rep := by
  ext E
  obtain ⟨D, rfl⟩ := HeckeCoset.mapHom_surjective φ E
  rw [mapHomLinearEquiv_apply_mapHom, structureConstants_apply, structureConstants_apply,
    multiplicity_doubleCoset_congr_first _ _ _ _ _ (HeckeCoset.rep_mapHom_mem_doubleCoset φ D₁),
    multiplicity_doubleCoset_congr_second _ _ _ _ _ (HeckeCoset.rep_mapHom_mem_doubleCoset φ D₂),
    multiplicity_doubleCoset_congr _ _ (HeckeCoset.rep_mapHom_mem_doubleCoset φ D),
    multiplicity_map_of_injective hφ]

/-- `mapHomLinearEquiv` preserves the Hecke product. -/
theorem mapHomLinearEquiv_mul (f g : 𝕋 Δ H R) :
    mapHomLinearEquiv R hφ (f * g) = mapHomLinearEquiv R hφ f * mapHomLinearEquiv R hφ g := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [MulZeroClass.zero_mul, map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [_root_.add_mul, map_add, ih₁, ih₂]
  | hsingle D₁ a =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => simp only [MulZeroClass.mul_zero, map_zero]
    | hadd _ _ ih₁ ih₂ => simp only [_root_.mul_add, map_add, ih₁, ih₂]
    | hsingle D₂ b =>
      rw [single_mul_single, map_smul, map_smul, mapHomLinearEquiv_structureConstants,
        mapHomLinearEquiv_single, mapHomLinearEquiv_single, single_mul_single]

/-- **Hecke rings along an injective homomorphism**: for injective `φ : G →* K`, pushing
coefficients forward along `HeckeCoset.mapHom φ` is a ring isomorphism
`𝕋 Δ H R ≃+* 𝕋 (φ Δ) (φ H) R` over any semiring `R`. The image triple is a Hecke triple by the
instance `IsHeckeTriple.map`. -/
noncomputable def mapHomRingEquiv : 𝕋 Δ H R ≃+* 𝕋 (Δ.map φ) (H.map φ) R :=
  { mapHomLinearEquiv R hφ with map_mul' := mapHomLinearEquiv_mul R hφ }

/-- `mapHomRingEquiv` sends the basis element of `D` to the basis element of `mapHom φ D`. -/
@[simp]
theorem mapHomRingEquiv_single (D : HeckeCoset Δ H H) (b : R) :
    mapHomRingEquiv R hφ (single R D b) = single R (HeckeCoset.mapHom φ D) b :=
  mapHomLinearEquiv_single R hφ D b

/-- Evaluating `mapHomRingEquiv` at a mapped coset recovers the source coefficient. -/
@[simp]
theorem mapHomRingEquiv_apply_mapHom (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    mapHomRingEquiv R hφ f (HeckeCoset.mapHom φ D) = f D :=
  mapHomLinearEquiv_apply_mapHom R hφ f D

/-- **`mapHomRingEquiv` preserves the degree homomorphism.** -/
@[simp]
theorem deg_mapHomRingEquiv (f : 𝕋 Δ H R) :
    LeftCosetModule.deg (Δ.map φ) (H.map φ) R (mapHomRingEquiv R hφ f) =
      LeftCosetModule.deg Δ H R f := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | hsingle D a =>
    rw [mapHomRingEquiv_single, LeftCosetModule.deg_single, LeftCosetModule.deg_single,
      HeckeCoset.degree_mapHom hφ]

end RingEquiv

end HeckeCosetModule
