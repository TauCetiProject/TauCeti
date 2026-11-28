/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Slice.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.Analysis.Distribution.Mass.Pullback

/-!
# Slicing and proper smooth pushforward

For a locally normal `(k + 1)`-current `T` on `Ω ⊆ E`, a smooth map `Φ : E → E'` proper over
`Ω' ⊆ E'`, and a slicing function `u : E' → ℝ`, slicing commutes with proper smooth pushforward:

`⟨Φ_# T, u, t⟩ = Φ_# ⟨T, u ∘ Φ, t⟩`.

## Main declarations

* `Distribution.slice_comp_pullbackCLM_of_measurable_comp`,
  `Distribution.slice_comp_pullbackCLM`,
  `Distribution.slice_comp_pullbackCLM_of_measurable`: compatibility of slicing with proper
  smooth pushforward under domain measurability on `Ω'` and `Ω`, when `Φ` maps `Ω` into `Ω'`,
  or when `u` is globally measurable.

## References

* H. Federer, *Geometric Measure Theory*, §4.3.2.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §5.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter TestFunction ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal NNReal Distributions Topology

namespace Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E} {Ω' : Opens E'} {k : ℕ}

/-- **Slicing commutes with proper smooth pushforward** under domain measurability hypotheses
on `u` and `u ∘ Φ`: `⟨Φ_# T, u, t⟩ = Φ_# ⟨T, u ∘ Φ, t⟩`. -/
theorem slice_comp_pullbackCLM_of_measurable_comp {Φ : E → E'}
    {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
    {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T) {u : E' → ℝ}
    (hu' : Measurable fun y : Ω' => u y) (huΦ : Measurable fun x : Ω => (u ∘ Φ) x) (t : ℝ) :
    slice (T ∘L pullbackCLM Φ hΦ hΦp) u t =
      slice T (u ∘ Φ) t ∘L pullbackCLM Φ hΦ hΦp := by
  obtain ⟨hT₁, hT₂⟩ := isLocallyNormal_succ_iff.1 hT
  have hB : MeasurableSet {y : Ω' | u y < t} := measurableSet_lt hu' (measurable_const (a := t))
  let A₀ : Set Ω := (fun x : Ω => Φ x) ⁻¹' ((↑) '' {y : Ω' | u y < t} : Set E')
  have hA₀ : MeasurableSet A₀ :=
    (Ω'.isOpen.measurableSet.subtype_image hB).preimage hΦ.continuousOn.domRestrict.measurable
  have hA₁ : MeasurableSet {x : Ω | (u ∘ Φ) x < t} := measurableSet_lt huΦ measurable_const
  have heq {m : ℕ} (S : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] F) →L[ℝ] ℝ)
      (η : 𝓓(Ω', E' [⋀^Fin m]→L[ℝ] F)) :
      massRestrict S hA₀ (pullbackCLM Φ hΦ hΦp η) =
        massRestrict S hA₁ (pullbackCLM Φ hΦ hΦp η) := by
    simp only [massRestrict_apply, TestFunction.indicatorToLp_apply]
    refine congrArg (extendL1 S) (MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_))
    by_cases hxΩ' : Φ x ∈ Ω'
    · have hiff : x ∈ A₀ ↔ (u ∘ Φ) x < t := by simp [A₀, Subtype.coe_image, hxΩ']
      by_cases hx1 : (u ∘ Φ) x < t
      · rw [Set.indicator_of_mem (hiff.2 hx1), Set.indicator_of_mem hx1]
      · rw [Set.indicator_of_notMem (mt hiff.1 hx1), Set.indicator_of_notMem hx1]
    · have h0 : pullbackCLM Φ hΦ hΦp η x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hxΩ' (η.tsupport_subset (tsupport_pullbackCLM_subset η h).2)
      refine Eq.trans (b := 0) ?_ (Eq.symm ?_) <;>
        (apply Set.indicator_apply_eq_zero.mpr; exact fun _ => h0)
  ext φ
  rw [slice_apply _ hu', comp_apply, slice_apply _ huΦ, massRestrict_comp_pullbackCLM hT₁ hB,
    comp_pullbackCLM_comp_extDerivCLM T, massRestrict_comp_pullbackCLM hT₂ hB, comp_apply,
    comp_apply, extDerivCLM_pullbackCLM]
  exact congrArg₂ (· - ·) (heq T (extDerivCLM φ)) (heq (T ∘L extDerivCLM) φ)

/-- **Slicing commutes with proper smooth pushforward** when `Φ` maps `Ω` into `Ω'`:
`⟨Φ_# T, u, t⟩ = Φ_# ⟨T, u ∘ Φ, t⟩` for any locally normal `T` and `u` measurable on `Ω'`. -/
theorem slice_comp_pullbackCLM {Φ : E → E'} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
    {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}
    (hmaps : MapsTo Φ Ω Ω') {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) {u : E' → ℝ} (hu : Measurable fun y : Ω' => u y) (t : ℝ) :
    slice (T ∘L pullbackCLM Φ hΦ hΦp) u t =
      slice T (u ∘ Φ) t ∘L pullbackCLM Φ hΦ hΦp :=
  slice_comp_pullbackCLM_of_measurable_comp hT hu
    (hu.comp (hΦ.continuousOn.domRestrict.subtype_mk fun x => hmaps x.property).measurable) t

/-- **Slicing commutes with proper smooth pushforward** for any globally measurable `u : E' → ℝ`,
without assuming `MapsTo Φ Ω Ω'`. -/
theorem slice_comp_pullbackCLM_of_measurable {Φ : E → E'} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
    {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T)
    {u : E' → ℝ} (hu : Measurable u) (t : ℝ) :
    slice (T ∘L pullbackCLM Φ hΦ hΦp) u t =
      slice T (u ∘ Φ) t ∘L pullbackCLM Φ hΦ hΦp :=
  slice_comp_pullbackCLM_of_measurable_comp hT (hu.comp measurable_subtypeVal)
    (hu.comp hΦ.continuousOn.domRestrict.measurable) t

end Distribution
