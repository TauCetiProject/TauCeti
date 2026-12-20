/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.Factor

/-!
# Refining the modulus of a named datum

Refining a modulus can introduce new places as well as higher prime powers. At the new places
the pullback of a residue function names the vacuum projection. The projection fixes the
vacuum, so inserting any real Fock vector gives the same datum before and after refinement.

## Attribution

Adapted from `New.modDatum_factor` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC). Here the residues are taken in `Ô / 𝔪 Ô`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {𝔪 𝔫 : Modulus E}

variable {Φ : CMType E} (W : WeilData Φ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} (hn : 𝔫.IsConjFree) (h : 𝔫.finitePart ≤ 𝔪.finitePart)
  (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)

/-- Refinement of a residue function inserts the vacuum projection on the additional places
before applying the original Schrödinger operator. -/
theorem schrodingerOp_integralBoxResidueLiftRange_factor (f : W.spaceOfData ε) :
    W.schrodingerOp ε hn.indicatorOne_support_mul_star_eq_zero
        (W.integralBoxResidueLiftRange hn.indicatorOne_support_mul_star_eq_zero
          𝔫.finitePart_ne_bot (fun x ↦ Ψ (Ideal.Quotient.factor (completedIdeal_mono E h) ∘ x))) f =
      W.schrodingerOp ε (hn.of_finitePart_le h).indicatorOne_support_mul_star_eq_zero
        (W.integralBoxResidueLiftRange (hn.of_finitePart_le h).indicatorOne_support_mul_star_eq_zero
          𝔪.finitePart_ne_bot Ψ) (W.projOn ε (↑𝔫.support \ ↑𝔪.support) f) := by
  classical
  let S : Set (HeightOneSpectrum (𝓞 E)) := 𝔪.support
  let T : Set (HeightOneSpectrum (𝓞 E)) := ↑𝔫.support \ S
  have hmem (v : HeightOneSpectrum (𝓞 E)) : v ∈ S ↔ 𝔪.finitePart ≤ v.asIdeal := by
    simp [S, Ideal.dvd_iff_le]
  have hsub : S ⊆ (𝔫.support : Set _) := by
    intro v hv
    simpa [Ideal.dvd_iff_le] using h.trans ((hmem v).mp hv)
  have hu : S ∪ T = ↑𝔫.support := Set.union_sdiff_cancel hsub
  have hd : Disjoint S T := Set.disjoint_left.mpr fun _ hS hT ↦ hT.2 hS
  have hc : indicatorOne (K := E) (S ∪ T) * star (indicatorOne (K := E) (S ∪ T)) = 0 := by
    rw [hu]
    exact hn.indicatorOne_support_mul_star_eq_zero
  -- Factor the finer lift into the old lift and the extra box indicator.
  have hΨ := isSchwartzBruhatAbove_integralBoxResidueLift S 𝔪.finitePart_ne_bot Ψ
  have hB := isSchwartzBruhatAbove_integralBox (K := E) (ι := ι) T
  rw [OpenAddSubgroup.coe_toAddSubgroup] at hB
  have he := W.schrodingerOp_mul hc hd hΨ hB f
  have hleft : W.integralBoxResidueLiftRange hc 𝔫.finitePart_ne_bot
      (fun x ↦ Ψ (Ideal.Quotient.factor (completedIdeal_mono E h) ∘ x)) =
      ⟨_, W.mem_range_schrodingerCombination hc (hΨ.mul hB)⟩ := by
    apply Subtype.ext
    rw [coe_integralBoxResidueLiftRange]
    exact integralBoxResidueLift_factor h (fun v hv _ ↦ (hmem v).mpr hv) Ψ
  rw [← hleft, schrodingerOp_indicator] at he
  have hs := indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_left
  have hright : W.integralBoxResidueLiftRange hs 𝔪.finitePart_ne_bot Ψ =
      ⟨_, W.mem_range_schrodingerCombination hs hΨ⟩ :=
    Subtype.ext (W.coe_integralBoxResidueLiftRange hs 𝔪.finitePart_ne_bot Ψ)
  rw [← hright] at he
  -- Transport both the support and its disjointness proof together.
  let F (A : {U : Set (HeightOneSpectrum (𝓞 E)) //
      indicatorOne (K := E) U * star (indicatorOne (K := E) U) = 0}) :=
    W.schrodingerOp ε A.property (W.integralBoxResidueLiftRange A.property
      𝔫.finitePart_ne_bot (fun x ↦ Ψ (Ideal.Quotient.factor (completedIdeal_mono E h) ∘ x))) f
  have heq : F ⟨S ∪ T, hc⟩ = F ⟨_, hn.indicatorOne_support_mul_star_eq_zero⟩ :=
    congrArg F (Subtype.ext hu)
  exact heq.symm.trans he

/-- Pulling a function of residues back from `𝔪` to `𝔫` gives the same datum for every real
Fock vector. -/
theorem modDatum_factor [DecidableEq (InfinitePlace E)]
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum hn (fun x ↦ Ψ (Ideal.Quotient.factor (completedIdeal_mono E h) ∘ x)) v =
      W.modDatum (hn.of_finitePart_le h) Ψ v := by
  rw [modDatum_def, modDatum_def, schrodingerOp_integralBoxResidueLiftRange_factor W hn h Ψ,
    projOn_dataVacuum]

end TauCeti.WeilData
