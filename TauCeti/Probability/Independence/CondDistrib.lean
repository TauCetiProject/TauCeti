/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Conditional
import TauCeti.MeasureTheory.Constructions.Polish.FactorsThrough
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Conditional independence from conditional distributions constant on fibres

Let `φ` be measurable with `φ ∘ X` having countably separated range.
Let the conditional distribution of `Y` given `X` at the point `X ω` depend on `ω`, outside a null
set, only through the value `φ (X ω)` of a function of `X`. Then `Y` is conditionally independent of
`X` given `φ ∘ X`. The function through which the conditional distribution factors is not assumed to
be measurable: on standard Borel spaces, measurability can be arranged by Lusin's separation
theorem.

## Main statements

* `AEMeasurable.condIndepFun_comp_of_condDistrib_eq`: conditional independence of `Y` and `X`
  given `φ ∘ X`, when the conditional distribution of `Y` given `X` is almost surely determined by
  the value of `φ ∘ X`. Here `φ` is measurable and `φ ∘ X` has countably separated range.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 2nd edition, Springer, 2002, Proposition 6.6,
  for the characterization of conditional independence through conditional distributions.
-/

public section

open MeasureTheory MeasurableSpace Set

namespace ProbabilityTheory

variable {Ω β γ δ : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {mβ : MeasurableSpace β}
  [StandardBorelSpace β] [Nonempty β] {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ}
  {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → β} {X : Ω → γ} {φ : γ → δ}
  [CountablySeparated (range (φ ∘ X))]

/-- Suppose `φ` is measurable and `φ ∘ X` has countably separated range.
If the conditional distribution of `Y` given `X` is determined by the value of `φ ∘ X` on a
set `s` of full measure, then `Y` and `X` are conditionally independent given `φ ∘ X`. -/
theorem _root_.AEMeasurable.condIndepFun_comp_of_condDistrib_eq
    (hY : AEMeasurable Y μ) (hX : Measurable X)
    (hφ : Measurable φ) {s : Set Ω} (hs : s ∈ ae μ)
    (h : ∀ ω ∈ s, ∀ ω' ∈ s, φ (X ω) = φ (X ω') →
      condDistrib Y X μ (X ω) = condDistrib Y X μ (X ω')) :
    Y ⟂ᵢ[φ ∘ X, hφ.comp hX; μ] X := by
  -- Replace `Y` by a measurable version.
  wlog hYm : Measurable Y generalizing Y
  · rw [condDistrib_congr_left hY.ae_eq_mk] at h
    exact (this hY.measurable_mk.aemeasurable h hY.measurable_mk).congr hY.ae_eq_mk.symm .rfl
  refine CondIndepFun.symm ?_
  have hle : mδ.comap (φ ∘ X) ≤ mγ.comap X :=
    MeasurableSpace.comap_le_comap_of_eq_comp φ hφ rfl
  refine (condIndepFun_iff_condIndep _ _ _ _ _).2 <|
    TauCeti.Probability.condIndep_of_indicator_condExp_eq hX.comap_le (hφ.comp hX).comap_le
      hYm.comap_le ?_
  rintro _ ⟨S, hS, rfl⟩
  rw [sup_eq_left.2 hle]
  -- On a measurable set of full measure, the conditional probability of `S` given `X` is a
  -- measurable function `k` of `φ ∘ X`.
  obtain ⟨t, hts, ht, hμt⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 hs)
  let g (ω : Ω) : ℝ := (condDistrib Y X μ (X ω)).real S
  have hg : Measurable g := ((condDistrib Y X μ).measurable_coe hS).ennreal_toReal.comp hX
  obtain ⟨k, hk, hgk⟩ := hg.exists_measurable_eqOn_comp (hφ.comp hX) ht.compl
    fun ω hω ω' hω' hωω' ↦ congrArg (fun ν : Measure β ↦ ν.real S) <|
      h ω (compl_subset_comm.1 hts hω) ω' (compl_subset_comm.1 hts hω') hωω'
  have hcond : μ⟦Y ⁻¹' S | mγ.comap X⟧ =ᵐ[μ] k ∘ φ ∘ X := by
    refine (condDistrib_ae_eq_condExp hX hYm hS).symm.trans ?_
    filter_upwards [compl_mem_ae_iff.2 hμt] with ω hω using hgk hω
  exact hcond.trans (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_condExp_ae_eq hle hX.comap_le
    (hk.comp (comap_measurable (φ ∘ X))).stronglyMeasurable hcond).symm

end ProbabilityTheory
