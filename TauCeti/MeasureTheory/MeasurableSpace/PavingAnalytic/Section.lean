/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import TauCeti.MeasureTheory.MeasurableSpace.PavingAnalytic.Measurable
import TauCeti.MeasureTheory.Capacity.Measure
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Measurable sections of analytic sets

Let `Ω` be a measurable space with an s-finite measure `μ`, and let `𝓨` be a nonempty standard Borel
space. A subset `s` of `Ω × 𝓨` which is analytic for the paving of measurable sets, for instance a
measurable set, has a measurable section defined almost everywhere on its projection: there are a
measurable `τ : Ω → 𝓨` and a measurable `A ⊆ Ω`, almost everywhere equal to the projection of `s`,
such that `(ω, τ ω) ∈ s` for all `ω ∈ A`. The space `Ω` carries no topology.

If `𝓨` is a linear order `ι`, seen as a set of times, the pair `(τ, A)` is better described by one
random time `Ω → WithTop ι`, equal to `⊤` outside of `A`. The graph of this random time is contained
in `s`, and almost everywhere it is finite exactly on the projection of `s`. In this form `ι` can be
empty.

The set `A` cannot be taken equal to the projection of `s` in general, since the projection of a
Borel subset of `[0, 1] × [0, 1]` need not be a Borel set.

## Main statements

* `TauCeti.IsMeasurableAnalytic.exists_measurable_ae_uniformization`: a measurably analytic subset
  of `Ω × 𝓨` contains `(ω, f ω)` for almost every `ω` in its projection, for some measurable
  `f : Ω → 𝓨`.
* `TauCeti.IsPavingAnalytic.exists_measurable_section_left`,
  `TauCeti.IsPavingAnalytic.exists_measurable_section_right`: the **measurable section theorem**,
  for subsets of `𝓨 × Ω` and of `Ω × 𝓨`.
* `TauCeti.IsPavingAnalytic.exists_measurable_section_left_withTop`,
  `TauCeti.IsPavingAnalytic.exists_measurable_section_right_withTop`: the same with a section in
  `WithTop ι`, for subsets of `ι × Ω` and of `Ω × ι`.

Each of the last four statements also has a version for measurably analytic sets, in the namespace
`TauCeti.IsMeasurableAnalytic`, and a version for measurable sets, in the namespace `MeasurableSet`.

## Implementation notes

A measurably analytic subset of `Ω × 𝓨` is the projection of a measurable subset of `(Ω × 𝓨) × ℝ`.
The first component of a uniformization of the latter, seen as a subset of `Ω × (𝓨 × ℝ)`, is a
uniformization of the former. This reduces the theorem to the uniformization theorem for measurable
sets, `MeasurableSet.exists_measurable_ae_uniformization`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*, CRC Press, 1992,
  Chapter 1.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, North-Holland, 1978, Chapter III,
  Theorem 44.

## Provenance

The statements of the section theorems are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/MeasurableSection.lean` by Rémy Degenne, declarations
`IsPavingAnalytic.exists_measurable_section_left`,
`IsPavingAnalytic.exists_measurable_section_left_nnreal`, their variants `_right`, and the versions
for measurable sets. The proofs are different: that project deduces the theorem from Choquet's
capacitability theorem and proves the version with values in `WithTop ι` for `ι = ℝ≥0`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {Ω 𝓨 ι : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Sections with values in a standard Borel space -/

section StandardBorel

variable [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]

/-- **Measurable uniformization almost everywhere**, for a measurably analytic subset `s` of
`Ω × 𝓨`, with `𝓨` a nonempty standard Borel space, and an s-finite measure `μ` on `Ω`: there is a
measurable `f : Ω → 𝓨` with `(ω, f ω) ∈ s` for almost every `ω` in the projection of `s`. -/
theorem IsMeasurableAnalytic.exists_measurable_ae_uniformization {s : Set (Ω × 𝓨)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ f : Ω → 𝓨, Measurable f ∧ ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' s → (ω, f ω) ∈ s := by
  obtain ⟨t, ht, rfl⟩ := isMeasurableAnalyticFor_iff.mp (isMeasurableAnalytic_iff.mp hs)
  obtain ⟨g, hg, hgt⟩ := (MeasurableEquiv.prodAssoc.symm.measurable ht :
    MeasurableSet (MeasurableEquiv.prodAssoc.symm ⁻¹' t)).exists_measurable_ae_uniformization μ
  refine ⟨fun ω ↦ (g ω).1, hg.fst, ?_⟩
  filter_upwards [hgt] with ω hω
  rintro ⟨_, ⟨⟨⟨ω, y⟩, r⟩, hp, rfl⟩, rfl⟩
  exact ⟨((ω, (g ω).1), (g ω).2), hω ⟨(ω, y, r), hp, rfl⟩, rfl⟩

/-- **Measurable section theorem**, for a measurably analytic subset `s` of `Ω × 𝓨`, with `𝓨` a
nonempty standard Borel space, and an s-finite measure `μ` on `Ω`: there are a measurable
`τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of `s`, with
`(ω, τ ω) ∈ s` for all `ω ∈ A`. -/
theorem IsMeasurableAnalytic.exists_measurable_section_right {s : Set (Ω × 𝓨)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → 𝓨, Measurable τ ∧ ∃ A : Set Ω, MeasurableSet A ∧ A =ᵐ[μ] Prod.fst '' s ∧
      ∀ ω ∈ A, (ω, τ ω) ∈ s := by
  obtain ⟨τ, hτ, hτs⟩ := hs.exists_measurable_ae_uniformization μ
  -- the set where `τ` is a section is almost everywhere equal to the projection of `s`
  have h_eq : Prod.fst '' s =ᵐ[μ] {ω | (ω, τ ω) ∈ s} := by
    filter_upwards [hτs] with ω hω
    exact ⟨hω, fun h ↦ ⟨_, h, rfl⟩⟩
  obtain ⟨A, hAs, hA, hA_eq⟩ :=
    ((hs.nullMeasurableSet_fst (μ := μ)).congr h_eq).exists_measurable_subset_ae_eq
  exact ⟨τ, hτ, A, hA, hA_eq.trans h_eq.symm, fun ω hω ↦ hAs hω⟩

/-- **Measurable section theorem**, for a measurably analytic subset `s` of `𝓨 × Ω`, with `𝓨` a
nonempty standard Borel space, and an s-finite measure `μ` on `Ω`: there are a measurable
`τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of `s`, with
`(τ ω, ω) ∈ s` for all `ω ∈ A`. -/
theorem IsMeasurableAnalytic.exists_measurable_section_left {s : Set (𝓨 × Ω)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → 𝓨, Measurable τ ∧ ∃ A : Set Ω, MeasurableSet A ∧ A =ᵐ[μ] Prod.snd '' s ∧
      ∀ ω ∈ A, (τ ω, ω) ∈ s := by
  have h_snd : Prod.snd '' s = Prod.fst '' (Prod.swap ⁻¹' s) := by ext; simp
  rw [h_snd]
  exact (hs.preimage measurable_swap).exists_measurable_section_right μ

/-- **Measurable section theorem**, for a subset `s` of `𝓨 × Ω` which is analytic for the paving of
measurable sets, with `𝓨` a nonempty standard Borel space, and an s-finite measure `μ` on `Ω`: there
are a measurable `τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of
`s`, with `(τ ω, ω) ∈ s` for all `ω ∈ A`. -/
theorem IsPavingAnalytic.exists_measurable_section_left {s : Set (𝓨 × Ω)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → 𝓨, Measurable τ ∧ ∃ A : Set Ω, MeasurableSet A ∧ A =ᵐ[μ] Prod.snd '' s ∧
      ∀ ω ∈ A, (τ ω, ω) ∈ s :=
  (isPavingAnalytic_measurableSet_iff.mp hs).exists_measurable_section_left μ

/-- **Measurable section theorem**, for a subset `s` of `Ω × 𝓨` which is analytic for the paving of
measurable sets, with `𝓨` a nonempty standard Borel space, and an s-finite measure `μ` on `Ω`: there
are a measurable `τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of
`s`, with `(ω, τ ω) ∈ s` for all `ω ∈ A`. -/
theorem IsPavingAnalytic.exists_measurable_section_right {s : Set (Ω × 𝓨)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → 𝓨, Measurable τ ∧ ∃ A : Set Ω, MeasurableSet A ∧ A =ᵐ[μ] Prod.fst '' s ∧
      ∀ ω ∈ A, (ω, τ ω) ∈ s :=
  (isPavingAnalytic_measurableSet_iff.mp hs).exists_measurable_section_right μ

/-- **Measurable section theorem**, for a measurable subset `s` of `𝓨 × Ω`, with `𝓨` a nonempty
standard Borel space, and an s-finite measure `μ` on `Ω`: there are a measurable `τ : Ω → 𝓨` and a
measurable set `A`, almost everywhere equal to the projection of `s`, with `(τ ω, ω) ∈ s` for all
`ω ∈ A`. -/
theorem _root_.MeasurableSet.exists_measurable_section_left {s : Set (𝓨 × Ω)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → 𝓨, Measurable τ ∧ ∃ A : Set Ω, MeasurableSet A ∧ A =ᵐ[μ] Prod.snd '' s ∧
      ∀ ω ∈ A, (τ ω, ω) ∈ s :=
  hs.isMeasurableAnalytic.exists_measurable_section_left μ

/-- **Measurable section theorem**, for a measurable subset `s` of `Ω × 𝓨`, with `𝓨` a nonempty
standard Borel space, and an s-finite measure `μ` on `Ω`: there are a measurable `τ : Ω → 𝓨` and a
measurable set `A`, almost everywhere equal to the projection of `s`, with `(ω, τ ω) ∈ s` for all
`ω ∈ A`. -/
theorem _root_.MeasurableSet.exists_measurable_section_right {s : Set (Ω × 𝓨)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → 𝓨, Measurable τ ∧ ∃ A : Set Ω, MeasurableSet A ∧ A =ᵐ[μ] Prod.fst '' s ∧
      ∀ ω ∈ A, (ω, τ ω) ∈ s :=
  hs.isMeasurableAnalytic.exists_measurable_section_right μ

end StandardBorel

/-! ### Sections with values in `WithTop ι` -/

section WithTop

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [StandardBorelSpace ι]

/-- **Measurable section theorem** with values in `WithTop ι`, for a measurably analytic subset `s`
of `Ω × ι`, with `ι` a standard Borel linear order, and an s-finite measure `μ` on `Ω`: there is a
measurable `τ : Ω → WithTop ι` whose graph is contained in `s`, and the set where it is finite is
almost everywhere equal to the projection of `s`. -/
theorem IsMeasurableAnalytic.exists_measurable_section_right_withTop {s : Set (Ω × ι)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧ (∀ ω (t : ι), τ ω = t → (ω, t) ∈ s) ∧
      {ω | τ ω ≠ ⊤} =ᵐ[μ] Prod.fst '' s := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ ↦ ⊤, measurable_const, fun _ t ↦ isEmptyElim t, by simp [s.eq_empty_of_isEmpty]⟩
  obtain ⟨τ, hτ, A, hA, hA_eq, hAs⟩ := hs.exists_measurable_section_right μ
  refine ⟨A.piecewise (fun ω ↦ (τ ω : WithTop ι)) fun _ ↦ ⊤,
    hτ.withTop_coe.piecewise hA measurable_const, fun ω t h ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hω, WithTop.coe_inj] at h
      exact h ▸ hAs ω hω
    · simp [hω] at h
  · convert hA_eq using 1
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]

/-- **Measurable section theorem** with values in `WithTop ι`, for a measurably analytic subset `s`
of `ι × Ω`, with `ι` a standard Borel linear order, and an s-finite measure `μ` on `Ω`: there is a
measurable `τ : Ω → WithTop ι` whose graph is contained in `s`, and the set where it is finite is
almost everywhere equal to the projection of `s`. -/
theorem IsMeasurableAnalytic.exists_measurable_section_left_withTop {s : Set (ι × Ω)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧ (∀ ω (t : ι), τ ω = t → (t, ω) ∈ s) ∧
      {ω | τ ω ≠ ⊤} =ᵐ[μ] Prod.snd '' s := by
  have h_snd : Prod.snd '' s = Prod.fst '' (Prod.swap ⁻¹' s) := by ext; simp
  rw [h_snd]
  exact (hs.preimage measurable_swap).exists_measurable_section_right_withTop μ

/-- **Measurable section theorem** with values in `WithTop ι`, for a subset `s` of `ι × Ω` which is
analytic for the paving of measurable sets, with `ι` a standard Borel linear order, and an s-finite
measure `μ` on `Ω`: there is a measurable `τ : Ω → WithTop ι` whose graph is contained in `s`, and
the set where it is finite is almost everywhere equal to the projection of `s`. -/
theorem IsPavingAnalytic.exists_measurable_section_left_withTop {s : Set (ι × Ω)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧ (∀ ω (t : ι), τ ω = t → (t, ω) ∈ s) ∧
      {ω | τ ω ≠ ⊤} =ᵐ[μ] Prod.snd '' s :=
  (isPavingAnalytic_measurableSet_iff.mp hs).exists_measurable_section_left_withTop μ

/-- **Measurable section theorem** with values in `WithTop ι`, for a subset `s` of `Ω × ι` which is
analytic for the paving of measurable sets, with `ι` a standard Borel linear order, and an s-finite
measure `μ` on `Ω`: there is a measurable `τ : Ω → WithTop ι` whose graph is contained in `s`, and
the set where it is finite is almost everywhere equal to the projection of `s`. -/
theorem IsPavingAnalytic.exists_measurable_section_right_withTop {s : Set (Ω × ι)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧ (∀ ω (t : ι), τ ω = t → (ω, t) ∈ s) ∧
      {ω | τ ω ≠ ⊤} =ᵐ[μ] Prod.fst '' s :=
  (isPavingAnalytic_measurableSet_iff.mp hs).exists_measurable_section_right_withTop μ

/-- **Measurable section theorem** with values in `WithTop ι`, for a measurable subset `s` of
`ι × Ω`, with `ι` a standard Borel linear order, and an s-finite measure `μ` on `Ω`: there is a
measurable `τ : Ω → WithTop ι` whose graph is contained in `s`, and the set where it is finite is
almost everywhere equal to the projection of `s`. -/
theorem _root_.MeasurableSet.exists_measurable_section_left_withTop {s : Set (ι × Ω)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧ (∀ ω (t : ι), τ ω = t → (t, ω) ∈ s) ∧
      {ω | τ ω ≠ ⊤} =ᵐ[μ] Prod.snd '' s :=
  hs.isMeasurableAnalytic.exists_measurable_section_left_withTop μ

/-- **Measurable section theorem** with values in `WithTop ι`, for a measurable subset `s` of
`Ω × ι`, with `ι` a standard Borel linear order, and an s-finite measure `μ` on `Ω`: there is a
measurable `τ : Ω → WithTop ι` whose graph is contained in `s`, and the set where it is finite is
almost everywhere equal to the projection of `s`. -/
theorem _root_.MeasurableSet.exists_measurable_section_right_withTop {s : Set (Ω × ι)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧ (∀ ω (t : ι), τ ω = t → (ω, t) ∈ s) ∧
      {ω | τ ω ≠ ⊤} =ᵐ[μ] Prod.fst '' s :=
  hs.isMeasurableAnalytic.exists_measurable_section_right_withTop μ

end WithTop

end TauCeti
