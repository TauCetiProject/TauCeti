/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.Stationary

/-!
# One-dimensional marginals and transformations of strictly stationary fields

Let `Z` be a strictly stationary real field on an additive commutative group, with almost
everywhere measurable coordinates. Then its coordinates are identically distributed, and a
measurable function applied to every coordinate gives a strictly stationary field.

## Main results

* `TauCeti.IsStrictlyStationary.identDistrib`: almost everywhere measurable coordinates of a
  strictly stationary field are identically distributed.
* `TauCeti.IsStrictlyStationary.comp`: `φ (Z t)` is strictly stationary for a measurable `φ`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] {Z : G → Ω → ℝ} {P : Measure Ω}

/-- Two almost everywhere measurable coordinates of a strictly stationary field are identically
distributed. -/
theorem IsStrictlyStationary.identDistrib (hZ : IsStrictlyStationary Z P) {s t : G}
    (hs : AEMeasurable (Z s) P) (ht : AEMeasurable (Z t) P) : IdentDistrib (Z s) (Z t) P P := by
  let i : ({s} : Finset G) := ⟨s, Finset.mem_singleton_self s⟩
  -- The marginals on `{s}` and on its translate `{t}`.
  have hlaw : IdentDistrib (fun ω (u : ({s} : Finset G)) ↦ Z (u : G) ω)
      (fun ω (u : ({s} : Finset G)) ↦ Z ((u : G) + (t - s)) ω) P P :=
    ⟨AEMeasurable.of_eval fun u ↦ by rwa [Finset.mem_singleton.1 u.property],
      AEMeasurable.of_eval fun u ↦ by rwa [Finset.mem_singleton.1 u.property, add_sub_cancel],
      (isStrictlyStationary_iff.1 hZ {s} (t - s)).symm⟩
  simpa [i, Function.comp_def] using hlaw.comp (measurable_pi_apply i)

/-- A measurable function `φ` applied to each coordinate of a strictly stationary field with
almost everywhere measurable coordinates gives a strictly stationary field. -/
theorem IsStrictlyStationary.comp (hZ : IsStrictlyStationary Z P)
    (hm : ∀ t, AEMeasurable (Z t) P) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsStrictlyStationary (fun t ω ↦ φ (Z t ω)) P := by
  refine isStrictlyStationary_iff.2 fun I h ↦ ?_
  have hlaw : IdentDistrib (fun ω (t : I) ↦ Z ((t : G) + h) ω) (fun ω (t : I) ↦ Z (t : G) ω) P P :=
    ⟨AEMeasurable.of_eval fun _ ↦ hm _, AEMeasurable.of_eval fun _ ↦ hm _,
      isStrictlyStationary_iff.1 hZ I h⟩
  exact (hlaw.comp (u := fun (f : I → ℝ) t ↦ φ (f t))
    (Measurable.of_eval fun t ↦ hφ.comp (measurable_pi_apply t))).map_eq

end TauCeti
