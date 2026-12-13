/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
import TauCeti.MeasureTheory.MeasurableSpace.Comap

/-!
# Pulling a filtration back along a measurable map

A filtration `ℱ` on `β` and a measurable map `f : Ω → β` give the filtration on `Ω` whose level
`i` is the pullback `(ℱ i).comap f`. It describes the information about a sample point of `Ω` that
`ℱ` reveals about its image under `f`, for instance on a product space when `f` is the first
projection.

Conversely, when the levels of a filtration `ℱ` on `Ω` up to some time `N` are all pulled back
along `f`, they are the levels of the pullback of a filtration on `β`. Together
with `MeasureTheory.MeasurePreserving.condExp_comap`, this transports conditional expectations of
functions of `f` up to time `N` to the image measure on `β`. When `β` is finite, it reduces a finite
test of a martingale inequality on any probability space to a test on a finite probability space.

## Main definitions

* `MeasureTheory.Filtration.comap`: the pullback of a filtration along a measurable map.

## Main results

* `MeasureTheory.Filtration.comap_id`, `MeasureTheory.Filtration.comap_comap`: pulling back along
  the identity, and along a composite map.
* `MeasureTheory.Filtration.exists_comap_eq_of_le_comap`: levels pulled back along a measurable map
  up to a fixed time are the levels of the pullback of a filtration on its target.
-/

public section

namespace MeasureTheory.Filtration

variable {Ω β ι : Type*} {m : MeasurableSpace Ω} {mβ : MeasurableSpace β}

/-- The pullback of a filtration `ℱ` on `β` along a measurable map `f : Ω → β`: its level `i` is
the σ-algebra `(ℱ i).comap f` of the preimages of `ℱ i`-measurable sets. -/
def comap [Preorder ι] (ℱ : Filtration ι mβ) {f : Ω → β} (hf : Measurable f) : Filtration ι m where
  seq i := (ℱ i).comap f
  mono' _ _ hij := MeasurableSpace.comap_mono (ℱ.mono hij)
  le' i := (MeasurableSpace.comap_mono (ℱ.le i)).trans hf.comap_le

@[simp]
theorem comap_apply [Preorder ι] (ℱ : Filtration ι mβ) {f : Ω → β} (hf : Measurable f) (i : ι) :
    ℱ.comap hf i = (ℱ i).comap f := (rfl)

/-- Pulling a filtration back along the identity does not change it. -/
@[simp]
theorem comap_id [Preorder ι] (ℱ : Filtration ι m) : ℱ.comap (@measurable_id Ω m) = ℱ :=
  Filtration.ext <| funext fun _ => MeasurableSpace.comap_id

/-- Pulling a filtration back along `g` and then along `f` is pulling it back along `g ∘ f`. -/
@[simp]
theorem comap_comap [Preorder ι] {γ : Type*} {mγ : MeasurableSpace γ} (ℱ : Filtration ι mγ)
    {g : β → γ} (hg : Measurable g) {f : Ω → β} (hf : Measurable f) :
    (ℱ.comap hg).comap hf = ℱ.comap (hg.comp hf) :=
  Filtration.ext <| funext fun _ => MeasurableSpace.comap_comp

/-- **Pulled back levels form a pullback filtration.** Let `f : Ω → β` be measurable. If the levels
`ℱ i`, `i ≤ N`, of a filtration on `Ω` are pulled back along `f`, then they are the levels up to
time `N` of the pullback along `f` of a filtration on `β`. -/
theorem exists_comap_eq_of_le_comap [LinearOrder ι]
    (ℱ : Filtration ι m) {f : Ω → β} (hf : Measurable f) {N : ι}
    (h : ∀ i ≤ N, ℱ i ≤ mβ.comap f) : ∃ 𝒢 : Filtration ι mβ, ∀ i ≤ N, 𝒢.comap hf i = ℱ i := by
  -- Push the levels forward and intersect them with `mβ`, freezing them after time `N`.
  refine ⟨{ seq i := (ℱ (min i N)).map f ⊓ mβ
            mono' _ _ hij :=
              inf_le_inf_right mβ (MeasurableSpace.map_mono (ℱ.mono (min_le_min_right N hij)))
            le' _ := inf_le_right }, fun i hi => ?_⟩
  rw [comap_apply]
  exact (congrArg (fun k => ((ℱ k).map f ⊓ mβ).comap f) (min_eq_left hi)).trans
    (MeasurableSpace.comap_map_inf_eq_of_le_comap (h i hi))

end MeasureTheory.Filtration

namespace MeasureTheory.SigmaFiniteFiltration

/-- Pulling a σ-finite filtration back along a measure-preserving map preserves σ-finiteness. -/
theorem comap_of_measurePreserving {Ω β ι : Type*} [Preorder ι]
    {m : MeasurableSpace Ω} {mβ : MeasurableSpace β} {μ : Measure Ω} {ν : Measure β}
    {ℱ : Filtration ι mβ} (hℱ : SigmaFiniteFiltration ν ℱ) {f : Ω → β}
    (hf : MeasurePreserving f μ ν) : SigmaFiniteFiltration μ (ℱ.comap hf.measurable) := by
  let : SigmaFiniteFiltration ν ℱ := hℱ
  refine ⟨fun j ↦ ?_⟩
  refine ⟨⟨{
    set := fun k ↦ f ⁻¹' spanningSets (ν.trim (ℱ.le j)) k
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun k ↦ ?_
    spanning := by simp [← Set.preimage_iUnion] }⟩⟩
  have hset : MeasurableSet[(ℱ.comap hf.measurable) j]
      (f ⁻¹' spanningSets (ν.trim (ℱ.le j)) k) := by
    rw [Filtration.comap_apply]
    exact ⟨_, measurableSet_spanningSets _ _, rfl⟩
  rw [trim_measurableSet_eq _ hset,
    hf.measure_preimage (ℱ.le j _ (measurableSet_spanningSets _ _)).nullMeasurableSet]
  exact measure_spanningSets_trim_lt_top (ℱ.le j) ν k

end MeasureTheory.SigmaFiniteFiltration
