/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntoComplete

/-!
# Extending number field embeddings to a complete DVR's fraction field

For a complete DVR of positive residue characteristic `p`, the contraction of its maximal ideal
along a number field embedding gives a finite place above `p`. The embedding extends to the
completion at that place and restricts to a local homomorphism of valuation rings.
-/

public section

open IsDedekindDomain IsLocalRing NumberField

namespace RingHom

/-- An embedding into the fraction field of a complete DVR of residue characteristic `p`
extends from the completion at a place above `p`. The extended map is compatible with a local
homomorphism on the valuation rings. -/
theorem exists_adicCompletionHom_of_residueChar
    {F O K : Type*} [Field F] [NumberField F] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field K] [Algebra O K] [IsFractionRing O K] (j : F →+* K)
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] :
    ∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
      ∃ (f : v.adicCompletion F →+* K) (fO : v.adicCompletionIntegers F →+* O),
        IsLocalHom fO ∧ f.comp (algebraMap F (v.adicCompletion F)) = j ∧
        (algebraMap O K).comp fO = f.comp (algebraMap (v.adicCompletionIntegers F) _) := by
  let : Algebra F K := j.toAlgebra
  let : Algebra (𝓞 F) K := (j.comp (algebraMap (𝓞 F) F)).toAlgebra
  let : IsScalarTower (𝓞 F) F K := IsScalarTower.of_algebraMap_eq' rfl
  have hintegral (a : 𝓞 F) : _root_.IsIntegral O (algebraMap (𝓞 F) K a) :=
    (_root_.IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := ℤ) a)).tower_top
  let b := (algebraMap (𝓞 F) K).codRestrictOfInjective (algebraMap O K)
    (FaithfulSMul.algebraMap_injective O K)
    (fun a ↦ IsIntegrallyClosed.algebraMap_eq_of_integral (hintegral a))
  let : Algebra (𝓞 F) O := b.toAlgebra
  let : IsScalarTower (𝓞 F) O K := IsScalarTower.of_algebraMap_eq'
    (RingHom.codRestrictOfInjective_comp ..).symm
  let w := IsDiscreteValuationRing.maximalIdeal O
  have hp : (p : 𝓞 F) ∈ w.asIdeal.under (𝓞 F) := by
    rw [Ideal.mem_under, map_natCast]
    exact (IsLocalRing.charP_residueField_iff Fact.out).mp inferInstance
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨w.asIdeal.under (𝓞 F), Ideal.IsPrime.under _ _, fun h ↦
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (h ▸ hp)⟩
  let : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
  obtain ⟨f, fO, hlocal, hf, hcompat⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_adicCompletionHom (R := O) (E := F) K v
  exact ⟨v, hp, f, fO, hlocal, hf, hcompat⟩

end RingHom
