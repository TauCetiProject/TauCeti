/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Coefficients
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Gamma1
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Involution
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.NumberTheory.ModularForms.Conjugate

/-!
# Modular symbols with character

For a representation `ρ` of `Γ₀(N)`, the symbols of level `Γ₁(N)` with nebentypus `χ` form
`symbCharSpace ρ χ`. The comparison `symbCharSpaceEquiv` identifies
this submodule with the symbols of level `Γ₀(N)` for the twisted representation on the
same coefficient module. The left action acquires the factor `χ(d)`, so the corresponding
right action acquires `χ(d)⁻¹`. This is the tensor twist by the character line under
`Representation.tprodOfLinearCharacterEquivCharTwist`.

The Hecke operators and the involution at infinity preserve this space. For polynomial
coefficients of degree `k`, the scalar `χ(-1) - (-1)^k` annihilates it. Keeping the scalar
in the statement allows coefficients with torsion.

## References

* G. Wiese, *Computational arithmetic of modular forms*, arXiv:1809.04645, §1.2,
  pp. 8–9, for the character twist.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 Representation
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

section CommSemiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  (ρ : Representation R (Gamma0 N) V) (χ : (ZMod N)ˣ →* Rˣ)

/-- The character twist is trivial on `Γ₁(N)`, so a twisted `Γ₀(N)`-symbol is an
ordinary `Γ₁(N)`-symbol with the original coefficients. -/
theorem symb_charTwist_le_symb_gamma1 :
    symb (charTwist (χ.comp (Gamma0Map N).toHomUnits) ρ) ≤
      symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  intro φ hφ
  rw [mem_symb_iff]
  intro g D
  have hg := (mem_Gamma1_iff_toHomUnits_eq_one
    (Subgroup.inclusion (Gamma1_le_Gamma0 N) g)).mp g.property
  have h := symb_le_symb_comp_inclusion (Gamma1_le_Gamma0 N) hφ
  simpa only [MonoidHom.comp_apply, charTwist_apply_apply, hg, map_one, Units.val_one,
    one_smul] using apply_degreeZeroRep h g D

variable {ρ} {act : Representation R (Sigma0 N)ᵐᵒᵖ V}

/-- The involution at infinity commutes with the diamond operators at level `Γ₁(N)`,
since conjugation by the involution preserves the diamond label. -/
theorem commute_diamondSymb_iotaSymb (hact : IsSlashExtension act ρ) (d : (ZMod N)ˣ) :
    Commute (diamondSymb ρ d)
      (iotaSymb (hact.comp_inclusion (Gamma1_le_Gamma0 N)) (Gamma1_le_Gamma0 N)
        fun _ ↦ TauCeti.conjJ_mem_Gamma1) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_diamondSymb_eq_slash hact g hg,
    coe_iotaSymb_apply, coe_iotaSymb_apply,
    coe_diamondSymb_eq_slash hact _ ((Gamma0Map_conjJ g).trans hg),
    slash_slash, slash_slash, Sigma0.iota_mul_gamma0ToSigma0]

end CommSemiring

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {N : ℕ}
  (ρ : Representation R (Gamma0 N) V) (χ : (ZMod N)ˣ →* Rˣ)

/-- The space of modular symbols of level `Γ₁(N)` and character `χ`. Bundling the diamond
eigenspace here fixes the additive group instance before specialising to polynomial
coefficients, where inference through the nested submodules can fail. -/
noncomputable abbrev symbCharSpace := (diamondSymb ρ).charEigenspace χ

/-- Membership means that every diamond operator acts through `χ`. -/
theorem mem_symbCharSpace_iff
    {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))} :
    φ ∈ symbCharSpace ρ χ ↔ ∀ d, diamondSymb ρ d φ = (χ d : R) • φ :=
  mem_charEigenspace_iff _ χ

/-- A symbol has diamond character `χ` exactly when `φ(g D) = χ(d) • ρ(g) (φ D)`
for every `g ∈ Γ₀(N)` with lower-right entry `d` modulo `N`. -/
theorem mem_symbCharSpace_iff_charTwist
    {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))} :
    φ ∈ symbCharSpace ρ χ ↔
      (φ : degreeZero ℤ →+ V) ∈ symb (charTwist (χ.comp (Gamma0Map N).toHomUnits) ρ) := by
  rw [mem_symbCharSpace_iff, mem_symb_iff]
  rw [Gamma0Map_toHomUnits_surjective.forall]
  refine forall_congr' fun g ↦ ?_
  rw [← Subtype.coe_inj, DFunLike.ext_iff]
  simp only [coe_diamondSymb_apply ρ g rfl, Submodule.coe_smul, AddMonoidHom.smul_apply,
    ρ.inv_apply_eq_iff, map_smul, charTwist_apply_apply, MonoidHom.comp_apply]

/-- Trivial nebentypus recovers exactly the symbols of level `Γ₀(N)`. -/
theorem mem_symbCharSpace_one_iff
    {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))} :
    φ ∈ symbCharSpace ρ 1 ↔ (φ : degreeZero ℤ →+ V) ∈ symb ρ := by
  rw [mem_symbCharSpace_iff, coe_mem_symb_iff_forall_diamondSymb_eq]
  simp

/-- **Symbols with character as twisted symbols at level `Γ₀(N)`**. Both directions
preserve the underlying additive map on integral divisors. -/
noncomputable def symbCharSpaceEquiv :
    symbCharSpace ρ χ ≃ₗ[R]
      symb (charTwist (χ.comp (Gamma0Map N).toHomUnits) ρ) :=
  (LinearEquiv.ofEq _ _ (Submodule.ext fun _ ↦ mem_symbCharSpace_iff_charTwist ρ χ)).trans
    (Submodule.comapSubtypeEquivOfLe (symb_charTwist_le_symb_gamma1 ρ χ))

@[simp]
theorem coe_symbCharSpaceEquiv_apply (φ : symbCharSpace ρ χ) :
    (symbCharSpaceEquiv ρ χ φ : degreeZero ℤ →+ V) = φ.val.val :=
  (rfl)

@[simp]
theorem coe_symbCharSpaceEquiv_symm_apply
    (φ : symb (charTwist (χ.comp (Gamma0Map N).toHomUnits) ρ)) :
    ((symbCharSpaceEquiv ρ χ).symm φ).val.val = (φ : degreeZero ℤ →+ V) :=
  (rfl)

section Operators

variable {ρ χ} {act : Representation R (Sigma0 N)ᵐᵒᵖ V}

variable {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))}

/-- The Hecke operator at every prime preserves the nebentypus. -/
theorem heckeTGamma1Symb_mem_symbCharSpace [NeZero N] (hact : IsSlashExtension act ρ)
    (p : ℕ) [Fact p.Prime] (hφ : φ ∈ symbCharSpace ρ χ) :
    heckeTGamma1Symb hact p φ ∈ symbCharSpace ρ χ :=
  IntertwiningMap.apply_mem_charEigenspace χ
    ⟨heckeTGamma1Symb hact p, fun d ↦ (commute_diamondSymb_heckeTGamma1Symb hact d p).eq.symm⟩ hφ

/-- `U_q` preserves the nebentypus whenever all prime factors of `q` divide the level. -/
theorem heckeUGamma1Symb_mem_symbCharSpace (hact : IsSlashExtension act ρ)
    {q : ℕ} (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors)
    (hφ : φ ∈ symbCharSpace ρ χ) :
    heckeUGamma1Symb hact hq hqN φ ∈ symbCharSpace ρ χ :=
  IntertwiningMap.apply_mem_charEigenspace χ
    ⟨heckeUGamma1Symb hact hq hqN,
      fun d ↦ (commute_diamondSymb_heckeUGamma1Symb hact d hq hqN).eq.symm⟩ hφ

/-- The involution at infinity preserves the nebentypus. -/
theorem iotaSymb_mem_symbCharSpace (hact : IsSlashExtension act ρ)
    (hφ : φ ∈ symbCharSpace ρ χ) :
    iotaSymb (hact.comp_inclusion (Gamma1_le_Gamma0 N)) (Gamma1_le_Gamma0 N)
      (fun _ ↦ TauCeti.conjJ_mem_Gamma1) φ ∈ symbCharSpace ρ χ :=
  IntertwiningMap.apply_mem_charEigenspace χ
    ⟨_, fun d ↦ (commute_diamondSymb_iotaSymb hact d).eq.symm⟩ hφ

end Operators

/-- On polynomial-valued symbols of degree `k`, the diamond at `-1` acts by `(-1)^k`. -/
@[simp]
theorem diamondSymb_vkRep_neg_one (k : ℕ)
    (φ : symb ((vkRep R (Gamma0 N) k).comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    diamondSymb (vkRep R (Gamma0 N) k) (-1) φ = (-1 : R) ^ k • φ := by
  refine Subtype.ext ?_
  rw [coe_diamondSymb_neg_one, vkRep_eq_neg_one_pow_smul_of_coe_eq_neg_one (Gamma0.coe_negOne N)]
  ext D
  simp

/-- The integral parity obstruction for polynomial-valued symbols with character. -/
theorem sub_neg_one_pow_smul_eq_zero_of_mem_symbCharSpace {k : ℕ}
    {φ : symb ((vkRep R (Gamma0 N) k).comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))}
    (hφ : φ ∈ symbCharSpace (vkRep R (Gamma0 N) k) χ) :
    ((χ (-1) : R) - (-1) ^ k) • φ = 0 := by
  have he := (mem_symbCharSpace_iff _ χ).mp hφ (-1)
  rw [diamondSymb_vkRep_neg_one] at he
  refine Subtype.ext <| AddMonoidHom.ext fun D ↦ ?_
  have hD := DFunLike.congr_fun (congrArg Subtype.val he) D
  simp only [Submodule.coe_smul, AddMonoidHom.smul_apply] at hD
  rw [Submodule.coe_smul, AddMonoidHom.smul_apply, sub_smul, hD, sub_self,
    Submodule.coe_zero, AddMonoidHom.zero_apply]

/-- When the parity difference is a unit, the entire character space vanishes. -/
theorem symbCharSpace_vkRep_eq_bot {k : ℕ}
    (h : IsUnit ((χ (-1) : R) - (-1) ^ k)) :
    symbCharSpace (vkRep R (Gamma0 N) k) χ = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hφ ↦
    h.smul_eq_zero.mp (sub_neg_one_pow_smul_eq_zero_of_mem_symbCharSpace χ hφ)

end TauCeti.ModularSymbol
