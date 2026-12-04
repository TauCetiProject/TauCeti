/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.NaturalExtension.HistoryLaw

/-!
# The universal property of the natural extension

Let `R` be an invertible measure-preserving map of `(Z, ρ)` and `π : Z → X` a factor map from
`R` to a measure-preserving endomorphism `T` of a standard Borel probability space `(X, μ)`.
The sequences of past positions `k ↦ π (R.symm^[k] z)` are compatible histories of `T` for almost
every `z`, and after redefining the map on a null set they give a factor map from `R` to the
natural extension of `T` that lifts `π`. Any intertwiner from `R` to the forward shift of
histories that lifts `π` almost everywhere has these coordinates almost everywhere, so the lift
is unique modulo null sets.

* `TauCeti.ae_naturalExtensionCoordinate_eq`: coordinates of an intertwiner lifting `π`.
* `TauCeti.ae_eq_of_naturalExtensionProjection_comp`: uniqueness of the lift.
* `TauCeti.exists_isFactorMap_naturalExtension`: existence of the lift as a factor map.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (2023), Theorem 1.6.
-/

public section

open Filter Function MeasureTheory Set

namespace TauCeti

variable {X Z : Type*} {T : X → X} [MeasurableSpace Z] {ρ : Measure Z}
  {R : Z ≃ᵐ Z} {π : Z → X}

/-- **Coordinates of a lift.** Let `R.symm` be quasi-measure preserving. If `Ψ` intertwines `R`
with the forward shift of histories and lifts `π` almost everywhere, then almost every `Ψ z` is the
history `k ↦ π (R.symm^[k] z)`. -/
theorem ae_naturalExtensionCoordinate_eq (hR : QuasiMeasurePreserving R.symm ρ ρ)
    {Ψ : Z → NaturalExtensionSpace T} (hΨ : Ψ ∘ R =ᵐ[ρ] naturalExtensionForward ∘ Ψ)
    (hπ : naturalExtensionProjection ∘ Ψ =ᵐ[ρ] π) :
    ∀ᵐ z ∂ρ, ∀ k : ℕ, naturalExtensionCoordinate k (Ψ z) = π ((⇑R.symm)^[k] z) := by
  have h₁ : Ψ ∘ R.symm =ᵐ[ρ] naturalExtensionBackward ∘ Ψ := by
    filter_upwards [hR.ae_eq_comp hΨ] with z hz
    simp only [comp_apply, MeasurableEquiv.apply_symm_apply] at hz ⊢
    rw [hz, naturalExtensionBackward_forward]
  rw [ae_all_iff]
  intro k
  filter_upwards [hR.comp_iterate_ae_eq h₁ k, (hR.iterate k).ae_eq_comp hπ] with z hz hz'
  simp only [comp_apply] at hz hz'
  rw [← naturalExtensionProjection_iterate_backward, ← hz, hz']

/-- **Uniqueness of the lift.** Let `R.symm` be quasi-measure preserving. Two intertwiners from
`R` to the forward shift of histories that both lift `π` almost everywhere agree almost
everywhere. -/
theorem ae_eq_of_naturalExtensionProjection_comp (hR : QuasiMeasurePreserving R.symm ρ ρ)
    {Ψ₁ Ψ₂ : Z → NaturalExtensionSpace T} (hΨ₁ : Ψ₁ ∘ R =ᵐ[ρ] naturalExtensionForward ∘ Ψ₁)
    (hΨ₂ : Ψ₂ ∘ R =ᵐ[ρ] naturalExtensionForward ∘ Ψ₂)
    (hπ₁ : naturalExtensionProjection ∘ Ψ₁ =ᵐ[ρ] π)
    (hπ₂ : naturalExtensionProjection ∘ Ψ₂ =ᵐ[ρ] π) : Ψ₁ =ᵐ[ρ] Ψ₂ := by
  filter_upwards [ae_naturalExtensionCoordinate_eq hR hΨ₁ hπ₁,
    ae_naturalExtensionCoordinate_eq hR hΨ₂ hπ₂] with z h₁ h₂
  ext k
  rw [h₁, h₂]

variable [MeasurableSpace X]

/-- Off a null set, the sequences of past positions `k ↦ π (R.symm^[k] z)` are histories of `T`,
and redefining them on that null set gives a measurable intertwiner lifting `π`. -/
private theorem exists_measurable_lift (hR : MeasurePreserving R ρ ρ) (hπm : Measurable π)
    (hπ : π ∘ R =ᵐ[ρ] T ∘ π) (hρ : ρ ≠ 0) :
    ∃ Φ : Z → NaturalExtensionSpace T, Measurable Φ ∧
      Φ ∘ R =ᵐ[ρ] naturalExtensionForward ∘ Φ ∧ naturalExtensionProjection ∘ Φ =ᵐ[ρ] π := by
  classical
  obtain ⟨G, hG, hG0, hmaps, hGE₀⟩ := exists_measurableSet_mapsTo_of_ae R.symm.measurable
    (hR.symm R).quasiMeasurePreserving (p := fun w ↦ π (R w) = T (π w)) hπ
  have hGae : ∀ᵐ z ∂ρ, z ∈ G := mem_ae_iff.2 hG0
  have hGE (z : Z) (hz : z ∈ G) (k : ℕ) :
      π (R ((⇑R.symm)^[k] z)) = T (π ((⇑R.symm)^[k] z)) :=
    hGE₀ _ (hmaps.iterate k hz)
  obtain ⟨z₀, hz₀⟩ : G.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hρ (by simpa [h, ae_iff] using hGae)
  let g : Z → Z := fun z ↦ if z ∈ G then z else z₀
  have hg (z : Z) : g z ∈ G := by
    by_cases hz : z ∈ G <;> simp [g, hz, hz₀]
  have hcompat (w : Z) (hw : w ∈ G) :
      (fun k : ℕ ↦ π ((⇑R.symm)^[k] w)) ∈ naturalExtensionHistories T := by
    refine mem_naturalExtensionHistories.2 fun k ↦ ?_
    rw [← hGE w hw (k + 1), iterate_succ_apply', MeasurableEquiv.apply_symm_apply]
  let Φ : Z → NaturalExtensionSpace T := fun z ↦ ⟨_, hcompat (g z) (hg z)⟩
  have hΦG (z : Z) (hz : z ∈ G) (k : ℕ) :
      naturalExtensionCoordinate k (Φ z) = π ((⇑R.symm)^[k] z) := by
    simp [Φ, g, hz]
  refine ⟨Φ, (measurable_pi_iff.2 fun k ↦ hπm.comp ((R.symm.measurable.iterate k).comp
    (Measurable.ite hG measurable_id measurable_const))).subtype_mk, ?_, ?_⟩
  · filter_upwards [hGae, hR.quasiMeasurePreserving.ae hGae] with z hz hRz
    simp only [comp_apply]
    ext k
    cases k with
    | zero =>
      rw [naturalExtensionCoordinate_zero_forward, hΦG _ hRz, hΦG _ hz]
      simpa using hGE z hz 0
    | succ k =>
      rw [naturalExtensionCoordinate_succ_forward, hΦG _ hRz, hΦG _ hz, iterate_succ_apply,
        MeasurableEquiv.symm_apply_apply]
  · filter_upwards [hGae] with z hz
    simpa [naturalExtensionProjection_eq_coordinate_zero] using hΦG z hz 0

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **Universal property of the natural extension.** A factor map `π` from an invertible
measure-preserving map `R` to `T` lifts to a factor map from `R` to the natural extension of `T`
whose present coordinate is `π` almost everywhere; its coordinates are `π (R.symm^[k] z)`
almost everywhere (`TauCeti.ae_naturalExtensionCoordinate_eq`). -/
theorem exists_isFactorMap_naturalExtension (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R ρ ρ) (hπ : IsFactorMap π R T ρ μ) :
    ∃ Φ : Z → NaturalExtensionSpace T,
      IsFactorMap Φ R (naturalExtensionEquiv hT.measurable) ρ (naturalExtensionHistoryLaw hT) ∧
        naturalExtensionProjection ∘ Φ =ᵐ[ρ] π := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    exact IsProbabilityMeasure.ne_zero μ (by simpa using hπ.measurePreserving.map_eq.symm)
  obtain ⟨Φ, hΦm, hint, hproj⟩ := exists_measurable_lift hR
    hπ.measurePreserving.measurable hπ.comp_ae_eq hρ
  -- The image law is invariant and projects to `μ`, so it is the history law.
  have hFm : Measurable (naturalExtensionEquiv (T := T) hT.measurable) :=
    (naturalExtensionEquiv hT.measurable).measurable
  have hνF : MeasurePreserving (naturalExtensionEquiv hT.measurable) (ρ.map Φ) (ρ.map Φ) := by
    refine ⟨hFm, ?_⟩
    rw [Measure.map_map hFm hΦm, coe_naturalExtensionEquiv,
      Measure.map_congr hint.symm, ← Measure.map_map hΦm R.measurable, hR.map_eq]
  have hνp : MeasurePreserving (naturalExtensionProjection (T := T)) (ρ.map Φ) μ := by
    refine ⟨measurable_naturalExtensionProjection, ?_⟩
    rw [Measure.map_map measurable_naturalExtensionProjection hΦm, Measure.map_congr hproj,
      hπ.measurePreserving.map_eq]
  have hν : ρ.map Φ = naturalExtensionHistoryLaw hT :=
    (existsUnique_naturalExtensionHistoryLaw hT).unique ⟨hνF, hνp⟩
      ⟨measurePreserving_naturalExtensionEquiv hT, measurePreserving_naturalExtensionProjection hT⟩
  refine ⟨Φ, ⟨⟨hΦm, hν⟩, ?_⟩, hproj⟩
  simpa only [coe_naturalExtensionEquiv] using hint

end TauCeti
