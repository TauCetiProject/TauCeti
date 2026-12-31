/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.NumberTheory.LocalField.RamificationGroup
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.UnitFiltration.Conjugation

/-!
# Inertia that is central modulo wild inertia

Let `L/K` be a finite Galois extension of nonarchimedean local fields with group `G`, and let
`G_0` and `G_1` be its inertia and wild inertia groups. The tame character embeds `G_0 / G_1` into
the multiplicative group of the residue field of `L`, and conjugation by `g` in `G` becomes the
action of `g` on that residue field. So `G` acts trivially on `G_0 / G_1` exactly when the tame
character takes values in the residue field of `K`, that is, when `[G_0 : G_1]` divides `q - 1`,
where `q` is the number of elements of the residue field of `K`.

In particular this bound holds whenever some homomorphism from `G` to an abelian group has kernel
meeting `G_0` in `G_1`. The residue field in the bound is that of the base field, not of `L`.

## Main results

* `TauCeti.LocalFieldsRamification.relIndex_lowerRamificationGroup_one_dvd_iff`: the index of wild
  inertia divides `q - 1` if and only if `[G, G_0] ≤ G_1`.
* `TauCeti.LocalFieldsRamification.relIndex_lowerRamificationGroup_one_dvd_of_ker_inf_le`: the
  bound from a homomorphism to an abelian group.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
-/

public section

open ValuativeRel TauCeti.IsLocalRing

namespace TauCeti.LocalFieldsRamification

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

/-- The index of wild inertia in inertia divides `q - 1`, for `q` the cardinality of the residue
field of the base, if and only if the Galois group acts trivially on the tame quotient
`G_0 / G_1` by conjugation. -/
theorem relIndex_lowerRamificationGroup_one_dvd_iff :
    (lowerRamificationGroup K L 1).relIndex (lowerRamificationGroup K L 0) ∣ Nat.card 𝓀[K] - 1 ↔
      ⁅(⊤ : Subgroup (L ≃ₐ[K] L)), lowerRamificationGroup K L 0⁆ ≤
        lowerRamificationGroup K L 1 := by
  set t := tameCharacter (L ≃ₐ[K] L) 𝒪[L]
  have hker : t.ker = (ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 1).subgroupOf
      (ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0) :=
    ker_tameCharacter (FixedPoints.subalgebra ℤ 𝒪[L] (L ≃ₐ[K] L))
  -- The index is the order of the image of the tame character, a cyclic group.
  rw [Subgroup.relIndex, lowerRamificationGroup_def, lowerRamificationGroup_def, ← hker,
    Subgroup.index_ker, ← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one,
    Subgroup.commutator_le]
  -- A value of the tame character is a `(q - 1)`-th root of unity exactly when it lies in the
  -- residue field of `K`, that is, when it is fixed by the Galois group.
  have hfix (σ : ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0) :
      t σ ^ (Nat.card 𝓀[K] - 1) = 1 ↔ ∀ g : L ≃ₐ[K] L, t (MulAut.conjNormal g σ) = t σ := by
    let _ := Fintype.ofFinite 𝓀[K]
    have hq : t σ ^ (Nat.card 𝓀[K] - 1) = 1 ↔ (t σ : 𝓀[L]) ^ Fintype.card 𝓀[K] = t σ := by
      rw [← Nat.card_eq_fintype_card, ← Units.val_pow_eq_pow_val, Units.val_inj,
        ← mul_pow_sub_one (Nat.card_pos (α := 𝓀[K])).ne', mul_eq_left]
    rw [hq, TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
      IsGalois.mem_range_algebraMap_iff_fixed, residueField_toAlgAut_surjective.forall]
    refine forall_congr' fun g ↦ ?_
    rw [Units.ext_iff, tameCharacter_conj, MulSemiringAction.toAlgAut_apply,
      MulSemiringAction.toAlgEquiv_apply]
  have hrange : (∀ x : t.range, x ^ (Nat.card 𝓀[K] - 1) = 1) ↔
      ∀ σ, t σ ^ (Nat.card 𝓀[K] - 1) = 1 := by
    simp [Subtype.ext_iff]
  rw [hrange]
  simp only [hfix]
  constructor
  · intro h g _ σ hσ
    have hmem : MulAut.conjNormal g ⟨σ, hσ⟩ * ⟨σ, hσ⟩⁻¹ ∈ t.ker := by
      rw [MonoidHom.mem_ker, map_mul, h, map_inv, mul_inv_cancel]
    rw [hker] at hmem
    simpa [commutatorElement_def] using Subgroup.mem_subgroupOf.1 hmem
  · intro h σ g
    have hmem : MulAut.conjNormal g σ * σ⁻¹ ∈ t.ker := by
      rw [hker, Subgroup.mem_subgroupOf]
      simpa [commutatorElement_def] using h g (Subgroup.mem_top g) σ σ.property
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hmem

variable {K L} in
/-- If the kernel of a homomorphism from the Galois group to an abelian group meets inertia inside
wild inertia, then the index of wild inertia in inertia divides `q - 1`, for `q` the cardinality of
the residue field of the base. -/
theorem relIndex_lowerRamificationGroup_one_dvd_of_ker_inf_le {A : Type*} [CommGroup A]
    (f : (L ≃ₐ[K] L) →* A)
    (hf : f.ker ⊓ lowerRamificationGroup K L 0 ≤ lowerRamificationGroup K L 1) :
    (lowerRamificationGroup K L 1).relIndex (lowerRamificationGroup K L 0) ∣
      Nat.card 𝓀[K] - 1 :=
  (relIndex_lowerRamificationGroup_one_dvd_iff K L).2 <|
    (le_inf (Subgroup.commutator_le.2 fun g _ h _ ↦ by
      simp [MonoidHom.mem_ker, commutatorElement_def])
      (Subgroup.commutator_le_right _ _)).trans hf

end TauCeti.LocalFieldsRamification
