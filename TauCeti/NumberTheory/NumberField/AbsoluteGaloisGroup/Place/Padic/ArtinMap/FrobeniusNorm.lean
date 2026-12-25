/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Norm
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap.Valuation
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Choosing a Frobenius Artin preimage with the required norm

Let `E ⊆ F ⊆ Ω` be number fields and `e : Ω →+* ℚ_pᵃˡᵍ`, with induced places `v` of `E`, `w` of
`F` and `A` of `Ω`. If `t⁻¹` in the decomposition group of `A` over `F` is a Frobenius of degree
`n`, and `x ∈ E_vˣ` has local Artin symbol the restriction of `t`, then `t` is the local Artin
symbol of some `y ∈ F_wˣ` of normalized valuation `n` and norm `x`.

## Main results

* `TauCeti.PadicAlgCl.exists_normalizedValuation_eq_and_geometricArtinMapAt_eq_and_normUnits_eq`

Adapted from the prime-step argument in
`New.GaloisRep.Attached.local_global_of_eigencharacter_of_pos` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsLocalRing NumberField ValuativeRel
open TauCeti.ClassFieldTheory
open scoped AdicCompletionExtension ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable (E F : Type) {Ω : Type*} [Field E] [Field F] [NumberField E] [NumberField F]
  [Field Ω] [Algebra E F] [Algebra E Ω] [Algebra F Ω] [IsScalarTower E F Ω]
  [Normal E Ω] [Normal F Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
  (e : Ω →+* PadicAlgCl p)

local notation "v" => RingHom.padicPrime (RingHom.comp e (algebraMap E Ω)) p
local notation "w" => RingHom.padicPrime (RingHom.comp e (algebraMap F Ω)) p
local notation "Eᵥ" => HeightOneSpectrum.adicCompletion E v
local notation "F𝓌" => HeightOneSpectrum.adicCompletion F w
local notation "A" => ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e

/-- **A Frobenius Artin preimage with prescribed norm.** Suppose `t⁻¹` in the decomposition
group of `A` over `F` acts as the arithmetic Frobenius of degree `n` (raising residues to the
power `(#𝓞_F/w)^n`), and `x ∈ E_vˣ` has local Artin symbol the restriction `s` of `t` to `E`.
Then `t` is the local Artin symbol of some `y ∈ F_wˣ` of normalized valuation `n` with
`N_{F_w/E_v} y = x`. -/
theorem exists_normalizedValuation_eq_and_geometricArtinMapAt_eq_and_normUnits_eq
    {s : ValuationSubring.decompositionSubgroup E A}
    (t : ValuationSubring.decompositionSubgroup F A)
    (ht : ValuationSubring.decompositionSubgroupRestrictScalars E A t = s)
    {x : Eᵥˣ} (hx : geometricArtinMapAt E e x = (s : TopologicalAbelianization _)) {n : ℕ}
    (hF : ValuationSubring.IsFrob (Ω ≃ₐ[F] Ω) A
      (Nat.card (𝓞 F ⧸ HeightOneSpectrum.asIdeal w) ^ n) t.val⁻¹) :
    ∃ y : F𝓌ˣ, normalizedValuation F𝓌 y = Multiplicative.ofAdd (n : ℤ) ∧
      geometricArtinMapAt F e y = (t : TopologicalAbelianization _) ∧
      Algebra.normUnits Eᵥ y = x := by
  have hq : Nat.card 𝓀[F𝓌] = Nat.card (𝓞 F ⧸ HeightOneSpectrum.asIdeal w) := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  obtain ⟨y, hy, hyArt⟩ := exists_normalizedValuation_eq_and_geometricArtinMapAt_eq F e
      (g := t) (n := n) (fun z ↦ by
        rw [hq]
        exact (ValuationSubring.residue_smul_eq_pow_iff A t⁻¹ z _).2
          (ValuationSubring.IsFrob.sub_pow_mem_nonunits (Ω ≃ₐ[F] Ω) A hF z.property))
  refine ⟨y, hy, hyArt, injective_geometricArtinMapAt E e ?_⟩
  rw [geometricArtinMapAt_normUnits E F e y hyArt (g' := s)
    (by rw [← ht, ValuationSubring.coe_decompositionSubgroupRestrictScalars_apply]), hx]

end TauCeti.PadicAlgCl
