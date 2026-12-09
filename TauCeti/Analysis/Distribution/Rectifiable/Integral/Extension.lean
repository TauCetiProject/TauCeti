/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
public import TauCeti.Analysis.Distribution.Rectifiable.Extension
import TauCeti.Analysis.Distribution.CutoffPushforward

/-!
# Extension by zero of compactly supported integral currents

A compactly supported integral current on an open set extends by zero to any larger open set.
The extension is integral, has the original support, and restricts to the given current.
Support preservation lets an integral competitor on a smaller open domain serve as a competitor
on the larger domain, as needed to pass local mass minimality to smaller open domains.

The extension is the identity case of `TestFunction.cutoffPullbackCLM`.
`Distribution.dsupport_comp_cutoffPullbackCLM_subset` controls its support, while
`ContinuousLinearMap.comp_cutoffPullbackCLM_comp_extDerivCLM` identifies its boundary as the same
extension of the original boundary. Integer rectifiability follows from
`Distribution.IsIntegerRectifiable.comp_cutoffPullbackCLM_id`, using
`Distribution.ae_eq_zero_off_dsupport_frameCurrent` to restrict the frame multiplicity to the
original support.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set TestFunction TopologicalSpace
open scoped Distributions Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Opens E} {k : ℕ}

local notation "Form[" j "]" => E [⋀^Fin j]→L[ℝ] ℝ
local notation "𝒞[" U ", " j "]" => 𝓓(U, Form[j]) →L[ℝ] ℝ

private theorem exists_extension_with_cutoff
    {T : 𝒞[Ω', k]} (hT : IsCompactlySupportedIntegralCurrent T) (hΩ' : Ω' ≤ Ω) :
    ∃ χ : 𝓓(Ω', ℝ), (∀ᶠ x in 𝓝ˢ (dsupport T), χ x = 1) ∧
      IsCompactlySupportedIntegralCurrent
        (T ∘L (cutoffPullbackCLM χ id contDiffOn_id : 𝓓(Ω, Form[k]) →L[ℝ] _)) ∧
      (T ∘L cutoffPullbackCLM χ id contDiffOn_id) ∘L
        (monoCLM ℝ : 𝓓(Ω', Form[k]) →L[ℝ] 𝓓(Ω, Form[k])) = T ∧
      dsupport (T ∘L (cutoffPullbackCLM χ id contDiffOn_id : 𝓓(Ω, Form[k]) →L[ℝ] _)) =
        dsupport T := by
  obtain ⟨χ, hχ, _⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    hT.isCompact_dsupport hT.dsupport_subset
  let S : 𝒞[Ω, k] := T ∘L cutoffPullbackCLM χ id contDiffOn_id
  have hrestrict : S ∘L monoCLM ℝ = T := by
    ext φ : 1
    apply map_eq_map_of_eventuallyEq T
    filter_upwards [hχ] with x hx
    simp [coe_monoCLM_of_le le_rfl hΩ', hx]
  have hsupp : dsupport S = dsupport T := by
    apply Subset.antisymm
    · have h : dsupport (T ∘ (cutoffPullbackCLM χ id contDiffOn_id :
            𝓓(Ω, Form[k]) →L[ℝ] 𝓓(Ω', Form[k]))) ⊆ id '' (tsupport χ ∩ dsupport T) :=
        dsupport_comp_cutoffPullbackCLM_subset T
      rw [image_id] at h
      exact h.trans inter_subset_right
    · rw [← hrestrict]
      exact dsupport_comp_monoCLM_subset S
  have hrect : IsIntegerRectifiable S :=
    hT.isLocallyIntegral.isIntegerRectifiable.comp_cutoffPullbackCLM_id hχ.self_of_nhdsSet
  have hlocal : IsLocallyIntegral S := by
    cases k with
    | zero => exact isLocallyIntegral_finZero_iff.mpr hrect
    | succ k =>
      apply isLocallyIntegral_succ_iff.mpr
      refine ⟨hrect, ?_⟩
      simp only [S, comp_cutoffPullbackCLM_comp_extDerivCLM T hχ]
      exact (isLocallyIntegral_succ_iff.mp hT.isLocallyIntegral).2.comp_cutoffPullbackCLM_id
        (fun x hx ↦ hχ.self_of_nhdsSet x (dsupport_comp_extDerivCLM_subset T hx))
  exact ⟨χ, hχ, hlocal.isCompactlySupportedIntegralCurrent (hsupp.symm ▸ hT.isCompact_dsupport)
    (hsupp.symm ▸ hT.dsupport_subset.trans hΩ'), hrestrict, hsupp⟩

/-- A compactly supported integral current on a smaller open domain extends by zero to the
larger domain. The extension has the same support and restricts to the original current. -/
theorem IsCompactlySupportedIntegralCurrent.exists_extension
    {T : 𝒞[Ω', k]} (hT : IsCompactlySupportedIntegralCurrent T) (hΩ' : Ω' ≤ Ω) :
    ∃ S : 𝒞[Ω, k], IsCompactlySupportedIntegralCurrent S ∧
      S ∘L monoCLM ℝ = T ∧ dsupport S = dsupport T := by
  obtain ⟨χ, -, hS, hrestrict, hsupp⟩ := exists_extension_with_cutoff hT hΩ'
  exact ⟨T ∘L cutoffPullbackCLM χ id contDiffOn_id, hS, hrestrict, hsupp⟩

/-- In positive degree, extension by zero can be chosen so that its boundary is the extension
of the original boundary by the same cutoff, equal to one near the original support. -/
theorem IsCompactlySupportedIntegralCurrent.exists_extension_comp_extDerivCLM
    {T : 𝒞[Ω', k + 1]} (hT : IsCompactlySupportedIntegralCurrent T) (hΩ' : Ω' ≤ Ω) :
    ∃ (S : 𝒞[Ω, k + 1]) (χ : 𝓓(Ω', ℝ)),
      (∀ᶠ x in 𝓝ˢ (dsupport T), χ x = 1) ∧ IsCompactlySupportedIntegralCurrent S ∧
      S ∘L monoCLM ℝ = T ∧ dsupport S = dsupport T ∧
      S ∘L extDerivCLM = (T ∘L extDerivCLM) ∘L cutoffPullbackCLM χ id contDiffOn_id := by
  obtain ⟨χ, hχ, hS, hrestrict, hsupp⟩ := exists_extension_with_cutoff hT hΩ'
  exact ⟨T ∘L cutoffPullbackCLM χ id contDiffOn_id, χ, hχ, hS, hrestrict, hsupp,
    comp_cutoffPullbackCLM_comp_extDerivCLM T hχ⟩

end Distribution
