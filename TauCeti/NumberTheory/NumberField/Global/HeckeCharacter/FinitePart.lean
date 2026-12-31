/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitCompatibility
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrincipalFinite
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence.Basic

/-!
# The finite restriction of an algebraic Hecke character

Two facts hold for every Hecke character `χ` of a number field `K`. Its restriction
`χ.finitePart` to the finite ideles has open kernel, as `χ` is trivial on the finite parts of an
idele congruence subgroup. If the infinity type of `χ` is that of an algebraic infinity type `n`,
then `χ.finitePart` is `a ↦ ∏_τ τ(a)^{-n_τ}` on principal finite ideles. Together these are the
hypotheses of `MonoidHom.exists_pow_eq_prod_of_isOpen_ker`.

## Main results

* `HeckeCharacter.isOpen_ker_finitePart`: the finite restriction has open kernel.
* `HeckeCharacter.coe_finitePart_unitEmbedding_of_infinityType_eq`: the finite restriction of an
  algebraic Hecke character on principal finite ideles.

## Provenance

These are the two general steps of the proof of `New.AutChar.HasWeight.baseChangeAlgebraic` in
`grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC), stated here for an arbitrary Hecke character.
-/

public section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- **The finite restriction of a Hecke character has open kernel.** It contains the finite
ideles in an idele congruence subgroup, on whose finite parts the character is trivial. -/
theorem isOpen_ker_finitePart (χ : HeckeCharacter K) :
    IsOpen ((χ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).ker :
      Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  obtain ⟨𝔪, h𝔪⟩ := χ.exists_modulus_finitePart_eq_one
  refine Subgroup.isOpen_mono (H₁ := (ideleCongruenceSubgroup 𝔪).comap
    (IdeleGroup.ofFiniteIdele (𝓞 K) K)) (fun y hy ↦ ?_)
    ((isOpen_ideleCongruenceSubgroup 𝔪).preimage (IdeleGroup.continuous_ofFiniteIdele _ _))
  have h := h𝔪 _ hy
  rw [IdeleGroup.toFiniteIdele_ofFiniteIdele] at h
  simpa [MonoidHom.mem_ker] using h

/-- **The finite restriction of an algebraic Hecke character on principal finite ideles.** If the
infinity type of `χ` is that of the algebraic infinity type `n`, then at the principal finite idele
of `a ∈ Kˣ` the finite restriction of `χ` is `∏_τ τ(a)^{-n_τ}`. -/
theorem coe_finitePart_unitEmbedding_of_infinityType_eq (χ : HeckeCharacter K)
    {n : AlgebraicInfinityType K} (hn : χ.infinityType = n.toContinuous) (a : Kˣ) :
    (χ.finitePart (FiniteAdeleRing.unitEmbedding (𝓞 K) K a) : ℂ) =
      ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ) := by
  have hagree : χ.infinityType.AgreesOnIdentityComponent n.toContinuous := by
    rw [hn]
    exact (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).2 ⟨rfl, rfl, rfl⟩
  have h := χ.apply_ofFiniteIdele_unitEmbedding a
  rw [finitePart_apply, h, Units.val_inv_eq_inv_val, Units.coe_prod,
    χ.coe_prod_infiniteComponent_eq_embeddingCharacter_of_realParity n hagree a
      (fun w hw ↦ (hw (by rw [hn])).elim),
    AlgebraicInfinityType.coe_embeddingCharacter_apply, ← Finset.prod_inv_distrib]
  simp only [zpow_neg]

end TauCeti.GlobalNumberFields.HeckeCharacter
