/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Lusin's property (N)

A map has property (N) on a set if it sends every null subset to a null set.
The source and target measures can differ. Neither the map nor the set needs to be measurable.

If a map has a left inverse with property (N) on a set containing its image, almost-everywhere
properties pull back along the map (`TauCeti.HasLusinN.ae_comp_of_leftInvOn`).

## References

* E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, (18.24), for the real line.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ} {f : α → β} {s t : Set α}

/-- Lusin's property (N) on `s`. The image of every `μ`-null subset of `s` is `ν`-null. -/
def HasLusinN (f : α → β) (s : Set α) (μ : Measure α := by volume_tac)
    (ν : Measure β := by volume_tac) : Prop :=
  ∀ t ⊆ s, μ t = 0 → ν (f '' t) = 0

/-- The null-set criterion for Lusin's property (N). -/
theorem hasLusinN_def : HasLusinN f s μ ν ↔ ∀ t ⊆ s, μ t = 0 → ν (f '' t) = 0 :=
  Iff.rfl

/-- Property (N) passes to subsets. -/
theorem HasLusinN.mono (hf : HasLusinN f s μ ν) (ht : t ⊆ s) : HasLusinN f t μ ν :=
  fun _ hu ↦ hf _ (hu.trans ht)

/-- Property (N) on two sets implies property (N) on their union. -/
theorem HasLusinN.union (hs : HasLusinN f s μ ν) (ht : HasLusinN f t μ ν) :
    HasLusinN f (s ∪ t) μ ν := by
  intro u hu h0
  rw [← inter_eq_self_of_subset_left hu, inter_union_distrib_left, image_union]
  exact measure_union_null (hs _ inter_subset_right (measure_mono_null inter_subset_left h0))
    (ht _ inter_subset_right (measure_mono_null inter_subset_left h0))

/-- Property (N) on each member of a countable family implies it on the union. -/
theorem HasLusinN.iUnion {ι : Type*} [Countable ι] {s : ι → Set α}
    (hs : ∀ i, HasLusinN f (s i) μ ν) : HasLusinN f (⋃ i, s i) μ ν := by
  intro u hu h0
  rw [← inter_eq_self_of_subset_left hu, inter_iUnion, image_iUnion]
  exact measure_iUnion_null fun i ↦
    hs i _ inter_subset_right (measure_mono_null inter_subset_left h0)

/-- If `f` maps `s` into `t` and has property (N) on `s`, and `g` has property (N) on `t`,
then `g ∘ f` has property (N) on `s`. -/
theorem HasLusinN.comp {g : β → γ} {t : Set β} (hg : HasLusinN g t ν ρ)
    (hf : HasLusinN f s μ ν) (h : MapsTo f s t) : HasLusinN (g ∘ f) s μ ρ := by
  intro u hu h0
  rw [image_comp]
  exact hg _ (h.mono_left hu).image_subset (hf _ hu h0)

/-- Changing a function outside `s` preserves property (N) on `s`. -/
theorem HasLusinN.congr {g : α → β} (hf : HasLusinN f s μ ν) (h : EqOn f g s) :
    HasLusinN g s μ ν := by
  intro u hu h0
  rw [← image_congr (h.mono hu)]
  exact hf _ hu h0

/-- Under property (N), removing a null subset changes the image only by a null set. -/
theorem HasLusinN.image_ae_eq_image_of_subset (hf : HasLusinN f s μ ν) (ht : t ⊆ s)
    (he : t =ᵐ[μ] s) : f '' t =ᵐ[ν] f '' s :=
  (image_mono ht).eventuallySubset.antisymm <| ae_subset.mpr <|
    measure_mono_null (subset_image_sdiff f s t) (hf _ sdiff_subset (ae_eq_set.mp he).2)

/-- Suppose `g` has Lusin's property (N) on `t` from `ν` to `μ`. If `f` maps `s` into `t` and
`g` is a left inverse of `f` on `s`, then a property holding at `ν`-almost every point of `t`
holds at `f x` for `μ`-almost every `x ∈ s`. -/
theorem HasLusinN.ae_comp_of_leftInvOn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {s : Set X} {t : Set Y} {f : X → Y} {g : Y → X}
    {P : Y → Prop} (hg : HasLusinN g t ν μ) (hmaps : MapsTo f s t)
    (hinv : LeftInvOn g f s) (h : ∀ᵐ y ∂ν, y ∈ t → P y) : ∀ᵐ x ∂μ, x ∈ s → P (f x) := by
  rw [hasLusinN_def] at hg
  rw [ae_iff] at h ⊢
  refine measure_mono_null ?_ (hg _ inter_subset_left (measure_mono_null inter_subset_right h))
  intro x hx
  simp only [mem_ofPred_eq, not_imp] at hx
  exact ⟨f x, ⟨hmaps hx.1, fun h ↦ hx.2 (h (hmaps hx.1))⟩, hinv hx.1⟩

end TauCeti
