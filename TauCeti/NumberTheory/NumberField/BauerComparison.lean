/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Bauer
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Comparing embedded fields by their two splitting tests

## Provenance

The final two inclusions in Cox, Theorem 11.1(ii), follow Xiangmiao Yin's
[formalization](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L401-L424).
-/

public section

open Filter IsDedekindDomain Module NumberField
open scoped NumberField

namespace IntermediateField

private theorem primesOver_absNorm (v : HeightOneSpectrum (𝓞 ℚ))
    (L : Type*) [Field L] [NumberField L] :
    v.asIdeal.primesOver (𝓞 L) =
      (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 L) := by
  obtain ⟨Q, hQ⟩ : (v.asIdeal.primesOver (𝓞 L)).Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have := hQ.2
  have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  exact (congrArg (fun J : Ideal (𝓞 ℚ) ↦ J.primesOver (𝓞 L)) (Q.over_def v.asIdeal)).trans
    (Ideal.primesOver_under_ringOfIntegers_rat_eq Q)

/-- The forward Bauer inclusion in terms of ordinary rational primes. -/
theorem le_of_eventually_rational_split {Ω : Type*} [Field Ω] [CharZero Ω]
    (M H : IntermediateField ℚ Ω) [NumberField M] [NumberField H] [Normal ℚ H]
    (hs : ∀ᶠ p : ℕ in cofinite, p.Prime →
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 H)).ncard = finrank ℚ H →
        ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).ncard = finrank ℚ M) : M ≤ H := by
  apply (M.le_iff_eventually_splitCompletely_imp_splitCompletely H).mpr
  have he := Rat.HeightOneSpectrum.absNorm_asIdeal_injective.tendsto_cofinite hs
  filter_upwards [he] with v hv
  rw [primesOver_absNorm v H, primesOver_absNorm v M]
  exact hv (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v)

/-- Complete splitting agrees in a number field and its embedded image. -/
theorem split_fieldRange_iff {L : Type*} [Field L] [NumberField L]
    (e : L →ₐ[ℚ] ℂ) (p : ℕ) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 e.fieldRange)).ncard = finrank ℚ e.fieldRange ↔
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = finrank ℚ L := by
  rw [Ideal.ncard_primesOver_congr
    (RingOfIntegers.mapRingEquiv e.equivFieldRange.toRingEquiv).toIntAlgEquiv,
    ← e.equivFieldRange.toLinearEquiv.finrank_eq]

end IntermediateField
