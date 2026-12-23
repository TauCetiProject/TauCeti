/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap.Norm
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap.Valuation
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Choosing an Artin preimage with the required norm character

Adapted from the prime-step argument in New.GaloisRep.Attached.local_global_of_eigencharacter_of_pos
in the community Riemann Hypothesis repository at bc0e48a9c6
(Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- A Frobenius power upstairs has an Artin preimage whose norm has the prescribed
normalized valuation and tame character downstairs. -/
theorem exists_geometricArtinMapAt_eq_and_norm_character {M : Type*} [Group M]
    (χ : Eᵥˣ →* M) (hχ : ∀ u ∈ unitFiltration Eᵥ 1, χ u = 1)
    {s : ValuationSubring.decompositionSubgroup E A}
    (t : ValuationSubring.decompositionSubgroup F A) (ht : t.val.restrictScalars E = s.val)
    {x : Eᵥˣ} (hx : geometricArtinMapAt E e x = (s : TopologicalAbelianization _)) {n : ℕ}
    (hF : ValuationSubring.IsFrob (Ω ≃ₐ[F] Ω) A
      (Nat.card (𝓞 F ⧸ HeightOneSpectrum.asIdeal w) ^ n) t.val⁻¹) :
    let _ : Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal v) :=
      induced_padicPrime_liesOver E F e
    ∃ y : F𝓌ˣ, normalizedValuation F𝓌 y = Multiplicative.ofAdd (n : ℤ) ∧
      geometricArtinMapAt F e y = (t : TopologicalAbelianization _) ∧
      ((normalizedValuation Eᵥ).prod χ) (Algebra.normUnits Eᵥ y) =
        ((normalizedValuation Eᵥ).prod χ) x := by
  let _ : Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal v) :=
    induced_padicPrime_liesOver E F e
  have hq : Nat.card 𝓀[F𝓌] = Nat.card (𝓞 F ⧸ HeightOneSpectrum.asIdeal w) := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  obtain ⟨y, hy, hyArt⟩ := exists_normalizedValuation_eq_and_geometricArtinMapAt_eq F e
      (g := t) (n := n) (fun z ↦ by
        rw [hq]
        rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        rw [IsLocalRing.mem_maximalIdeal]
        apply ValuationSubring.coe_mem_nonunits_iff.1
        exact (ValuationSubring.isFrob_iff _ A).1 hF |>.2 z z.property)
  refine ⟨y, hy, hyArt, normalizedValuation_prod_apply_eq_of_geometricArtinMapAt_eq E e χ hχ ?_⟩
  have hrest : (⟨t.val.restrictScalars E,
      (ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff A t.val).2 t.property⟩ :
      ValuationSubring.decompositionSubgroup E A) = s := Subtype.ext ht
  rw [geometricArtinMapAt_norm E F e y t hyArt, hrest, hx]

end TauCeti.PadicAlgCl
