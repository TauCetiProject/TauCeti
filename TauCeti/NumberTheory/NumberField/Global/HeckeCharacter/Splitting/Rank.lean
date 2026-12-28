/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.Algebra.Group.Hom.SplittingTwist

/-!
# Splitting characters of rank `k`

For a splitting character `υ` of a CM field `E`, a Hecke character `χ` is *splitting of rank `k`*,
`k : ℤ`, when it agrees with `υ ^ k` on the ideles fixed by conjugation. This holds exactly when
`χ = ν(· / conj ·) · υ⁻ᵏ` for a unique automorphic character `ν` of the norm-one torus `U(1)`.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplittingOfRank χ υ k`: `χ` agrees with `υ ^ k`
  on the ideles fixed by conjugation.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.isSplittingOfRank_iff_of_sq`: if `υ` squares to one
  on the ideles fixed by conjugation, `χ` is splitting of rank `k` iff
  `χ = ofNormOneHom ν * υ⁻¹ ^ k` for exactly one `ν`; this applies to a splitting character `υ`
  (`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.isSplittingOfRank_iff`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean`:
`New.HeckeChar.IsSplitting` and `New.HeckeChar.isSplitting_iff`.

## References

* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), §1.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- A Hecke character `χ` of a CM field is **splitting of rank `k`** relative to `υ` when it agrees
with `υ ^ k` on the ideles fixed by conjugation. For a splitting character `υ`, whose restriction
there is the quadratic character of `E / E⁺`, this is the condition of Harris, Kudla and Sweet. -/
def IsSplittingOfRank (χ υ : HeckeCharacter E) (k : ℤ) : Prop :=
  ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x →
    χ (QuotientGroup.mk x) = υ (QuotientGroup.mk x) ^ k

/-- Unfolding `IsSplittingOfRank`. -/
theorem isSplittingOfRank_iff {χ υ : HeckeCharacter E} {k : ℤ} :
    χ.IsSplittingOfRank υ k ↔ ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x →
      χ (QuotientGroup.mk x) = υ (QuotientGroup.mk x) ^ k :=
  Iff.rfl

/-- **Splitting characters of rank `k`.** If `υ` squares to one on the ideles fixed by
conjugation, a Hecke character `χ` is splitting of rank `k` relative to `υ` if and only if
`χ = ν(· / conj ·) · υ⁻ᵏ` for exactly one automorphic character `ν` of the norm-one torus. -/
theorem isSplittingOfRank_iff_of_sq {υ : HeckeCharacter E}
    (hυ : ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x → υ (QuotientGroup.mk x) ^ 2 = 1)
    (χ : HeckeCharacter E) (k : ℤ) :
    χ.IsSplittingOfRank υ k ↔ ∃! ν, ofNormOneHom ν * υ⁻¹ ^ k = χ := by
  -- Restriction to the ideles fixed by conjugation; it cuts out the range of `ofNormOneHom`.
  let res : HeckeCharacter E →* ({x : IdeleGroup (𝓞 E) E // complexConj E • x = x} → ℂˣ) :=
    { toFun := fun ψ x ↦ ψ (QuotientGroup.mk x.val)
      map_one' := rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ mul_apply _ _ _ }
  have hres {a b : {x : IdeleGroup (𝓞 E) E // complexConj E • x = x} → ℂˣ} :
      a = b ↔ ∀ x hx, a ⟨x, hx⟩ = b ⟨x, hx⟩ :=
    funext_iff.trans Subtype.forall
  rw [MonoidHom.existsUnique_mul_inv_zpow_eq_iff_map_eq_map_zpow _
    (ofNormOneHom_injective (E := E)) res
    (fun ψ ↦ mem_range_ofNormOneHom_iff.trans (hres (a := res ψ) (b := 1)).symm)
    (funext fun x ↦ hυ x.val x.property)]
  refine Iff.trans (forall₂_congr fun x _ ↦ ?_) (hres (a := res χ) (b := res (υ ^ k))).symm
  exact Eq.congr_right (ContinuousMonoidHom.zpow_apply υ k (QuotientGroup.mk x)).symm

/-- **Splitting characters of rank `k`.** For a splitting character `υ`, a Hecke character `χ` is
splitting of rank `k` if and only if `χ = ν(· / conj ·) · υ⁻ᵏ` for exactly one automorphic
character `ν` of the norm-one torus. -/
theorem IsSplitting.isSplittingOfRank_iff {Φ : CMType E} {υ : HeckeCharacter E}
    (hυ : υ.IsSplitting Φ) (χ : HeckeCharacter E) (k : ℤ) :
    χ.IsSplittingOfRank υ k ↔ ∃! ν, ofNormOneHom ν * υ⁻¹ ^ k = χ := by
  refine isSplittingOfRank_iff_of_sq (fun x hx ↦ ?_) χ k
  -- Conjugation inverts `υ` and fixes `x`, so `υ` squares to one at `x`.
  have h := hυ.apply_conj (QuotientGroup.mk x)
  rw [ideleClass_smul_mk, hx] at h
  exact (pow_two _).trans (mul_eq_one_iff_eq_inv.mpr h)


end TauCeti.GlobalNumberFields.HeckeCharacter
