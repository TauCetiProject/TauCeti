/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral
import TauCeti.Analysis.Distribution.CutoffPushforward
import TauCeti.Analysis.Distribution.Rectifiable.Mass

/-!
# Extension by zero of compactly supported integral currents

A compactly supported integral current on an open set extends by zero to any larger open set.
The extension is integral, has the original support, and restricts to the given current.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set TestFunction TopologicalSpace
open scoped Distributions Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Opens E} {k : ℕ}

local notation "Form[" j "]" => E [⋀^Fin j]→L[ℝ] ℝ
local notation "𝒞[" U ", " j "]" => 𝓓(U, Form[j]) →L[ℝ] ℝ

private theorem isIntegerRectifiable_comp_cutoffPullbackCLM_id {T : 𝒞[Ω', k]}
    (hT : IsIntegerRectifiable T) {χ : 𝓓(Ω', ℝ)} (hχ : ∀ x ∈ dsupport T, χ x = 1) :
    IsIntegerRectifiable (T ∘L
      (cutoffPullbackCLM χ id contDiffOn_id : 𝓓(Ω, Form[k]) →L[ℝ] _)) := by
  let K := dsupport T
  have hKχ : K ⊆ tsupport χ := fun x hx ↦ subset_tsupport χ (by simp [hχ x hx])
  have hK := χ.hasCompactSupport.of_isClosed_subset (isClosed_dsupport (f := T)) hKχ
  have hKΩ' := hKχ.trans χ.tsupport_subset
  obtain ⟨θ, τ, hθm, hτm, hθS, hθi, hτo, ht, rfl⟩ := isIntegerRectifiable_iff.mp hT
  let w := K.indicator θ
  have hw (x : E) (hx : w x ≠ 0) : x ∈ K ∧ θ x ≠ 0 := by
    have hxK := mem_of_indicator_ne_zero hx
    exact ⟨hxK, fun hz ↦ hx (by simp [w, hxK, hz])⟩
  have heq : (fun x ↦ (w x : ℝ)) = K.indicator (fun x ↦ (θ x : ℝ)) := by
    funext x
    by_cases h : x ∈ K <;> simp [w, h]
  have hwi : LocallyIntegrableOn (fun x ↦ (w x : ℝ)) Ω μHE[k] := by
    rw [heq]
    exact ((hθi.integrableOn_compact_subset hKΩ' hK).integrable_indicator hK.measurableSet)
      |>.locallyIntegrable.locallyIntegrableOn _
  have hwo (x : E) (hx : w x ≠ 0) : Orthonormal ℝ (τ x) := hτo x (hw x hx).2
  have hθo (x : E) (hx : (θ x : ℝ) ≠ 0) : Orthonormal ℝ (τ x) :=
    hτo x (by exact_mod_cast hx)
  refine isIntegerRectifiable_iff.mpr ⟨w, τ, hθm.indicator hK.measurableSet, hτm,
    hθS.mono (fun x hx ↦ (hw x hx).2), hwi, hwo, ?_, ?_⟩
  · exact ht.mono fun x hx _ hxw ↦ (hx (hKΩ' (hw x hxw).1) (hw x hxw).2).mono
      (fun y hy ↦ (hw y hy).2)
  · ext φ : 1
    rw [ContinuousLinearMap.comp_apply, frameCurrent_apply hθi hτm hθo,
      frameCurrent_apply hwi hτm (fun x hx ↦ hwo x (by exact_mod_cast hx))]
    apply integral_congr_ae
    filter_upwards [ae_eq_zero_off_dsupport_frameCurrent (n := ⊤) hθi hτm hθo] with x hx
    by_cases hxK : x ∈ K
    · simp [w, hxK, hχ x hxK]
    by_cases hxΩ' : x ∈ Ω'
    · simp [w, hxK, hx hxΩ' hxK]
    · simp [w, hxK, χ.zero_on_compl hxΩ']

/-- A compactly supported integral current on a smaller open domain extends by zero to the
larger domain. The extension has the same support and restricts to the original current. -/
theorem IsCompactlySupportedIntegralCurrent.exists_extension
    {T : 𝒞[Ω', k]} (hT : IsCompactlySupportedIntegralCurrent T) (hΩ' : Ω' ≤ Ω) :
    ∃ S : 𝒞[Ω, k], IsCompactlySupportedIntegralCurrent S ∧
      S ∘L monoCLM ℝ = T ∧ dsupport S = dsupport T := by
  obtain ⟨χ, hχ, _⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    hT.isCompact_dsupport hT.dsupport_subset
  let S : 𝒞[Ω, k] := T ∘L cutoffPullbackCLM χ id contDiffOn_id
  have hχs (x : E) (hx : x ∈ dsupport T) : χ x = 1 := by
    have hxχ : ∀ᶠ y in 𝓝 x, χ y = 1 := eventually_nhdsSet_iff_forall.mp hχ x hx
    exact hxχ.self_of_nhds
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
    isIntegerRectifiable_comp_cutoffPullbackCLM_id hT.isLocallyIntegral.isIntegerRectifiable hχs
  have hlocal : IsLocallyIntegral S := by
    cases k with
    | zero => exact isLocallyIntegral_finZero_iff.mpr hrect
    | succ k =>
      apply isLocallyIntegral_succ_iff.mpr
      refine ⟨hrect, ?_⟩
      change IsIntegerRectifiable ((T ∘L cutoffPullbackCLM χ id contDiffOn_id) ∘L extDerivCLM)
      rw [comp_cutoffPullbackCLM_comp_extDerivCLM T hχ]
      exact isIntegerRectifiable_comp_cutoffPullbackCLM_id
        (isLocallyIntegral_succ_iff.mp hT.isLocallyIntegral).2
        (fun x hx ↦ hχs x (dsupport_comp_extDerivCLM_subset T hx))
  exact ⟨S, hlocal.isCompactlySupportedIntegralCurrent (hsupp.symm ▸ hT.isCompact_dsupport)
    (hsupp.symm ▸ hT.dsupport_subset.trans hΩ'), hrestrict, hsupp⟩

end Distribution
