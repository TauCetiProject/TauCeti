/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages

/-!
# Bounds on quotient integrals from translate averages

Let `Λ` be a discrete subgroup of a unimodular group `H` with a closed embedding `i` into `G`.
To bound a nonnegative integral over `i(Λ) \ G`, one can average over right translates on each
fibre `Λ \ H` before integrating transverse to `H`. A weight constant along the `H`-orbits needs
no bound on the translate averages where the weight vanishes.

The weighted estimate follows the integration-in-stages argument of
`New.Filling.lintegral_boxCutoff_le_of_average` in `New/Spanning/RemainingTerms/SchurTest.lean`
of lsernau/grh-lean at `72fead1`. It uses
`Subgroup.lintegral_cutoffMeasure_eq_lintegral_cosetMeasure` for integration in stages and
`Subgroup.lintegral_cutoffMeasure_le_of_mul_right_average` for the fibre estimate.
-/

public section

open MeasureTheory Measure Topology
open scoped ENNReal

namespace Subgroup

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

/-- Let `i : H → G` be a closed embedding, `Λ` a discrete subgroup of `H`, and `μ` and `ν` left
Haar measures on `G` and `H`, with `ν` also right invariant. Let `F` be measurable and left
`i(Λ)`-invariant, and let `w` be a measurable `H`-invariant weight. Suppose a single constant
bounds the right-translate averages of `F` (with respect to a finite nonzero measure `κ`) for
almost every starting point on almost every fibre with nonzero weight. Then the weighted integral
over `i(Λ) \ G` is at most that constant times the covolume of `Λ` in `H` times the integral of
`w` over `i(H) \ G`. -/
theorem lintegral_cutoffMeasure_mul_le_of_translate_average
    (Λ : Subgroup H) [DiscreteTopology Λ] (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {X : Type*} [MeasurableSpace X]
    {κ : Measure X} [IsFiniteMeasure κ] (hκ : κ ≠ 0) {t : X → H} (ht : Measurable t)
    {w F : G → ℝ≥0∞} (hw : Measurable w) (hF : Measurable F)
    (hw_inv : ∀ h g, w (i h * g) = w g) (hF_inv : ∀ (l : Λ) g, F (i l * g) = F g)
    {C : ℝ≥0∞}
    (hmean : ∀ᵐ g ∂μ.cosetMeasure ν i, w g ≠ 0 →
      ∀ᵐ h ∂Λ.cutoffMeasure ν, (∫⁻ x, F (i (h * t x) * g) ∂κ) ≤ C * κ Set.univ) :
    (∫⁻ g, w g * F g ∂(Λ.map i).cutoffMeasure μ) ≤
      (C * Λ.cutoffMeasure ν Set.univ) * ∫⁻ g, w g ∂μ.cosetMeasure ν i := by
  have hiMeas : Measurable i := hi.continuous.measurable
  have : LocallyCompactSpace H := hi.locallyCompactSpace
  have : SecondCountableTopology H := hi.isEmbedding.secondCountableTopology
  have : T2Space H := hi.isEmbedding.t2Space
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hwF : Measurable (fun g ↦ w g * F g) := hw.mul hF
  rw [Λ.lintegral_cutoffMeasure_eq_lintegral_cosetMeasure μ ν hi hwF
    (fun l g ↦ by rw [hw_inv, hF_inv]), ← lintegral_const_mul _ hw]
  refine lintegral_mono_ae ?_
  filter_upwards [hmean] with g hgmean
  simp only [hw_inv]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm _ (w g)]
  obtain hg | hg := eq_or_ne (w g) 0
  · simp [hg]
  · have h := Λ.lintegral_cutoffMeasure_le_of_mul_right_average (ν := ν) hκ ht
      (.of_forall fun x ↦ measurePreserving_mul_right ν (t x))
      (F := fun h ↦ F (i h * g)) (by fun_prop) (by
        intro l h
        simp only [Subgroup.smul_def, smul_eq_mul, map_mul, mul_assoc, hF_inv]) (hgmean hg)
    gcongr

end Subgroup
