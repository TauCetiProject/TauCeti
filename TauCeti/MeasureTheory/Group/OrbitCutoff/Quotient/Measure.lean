/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

/-!
# Orbit cutoffs and quotient measures

Let a countable group `H` act on a measure space `(X, μ)`, with `μ` invariant, and let
`π : X → H \ X` be the quotient map onto the orbit space `MulAction.orbitRel.Quotient H X`. An
integral over `H \ X` can be taken on `X` against `β μ` for an orbit cutoff `β`
(`MeasureTheory.IsOrbitCutoff`, counting measure on `H`), or on `H \ X` against Mathlib's quotient
measure: a measure `ν` with `ν U = μ (π ⁻¹' U ∩ s)` for every measurable `U` and every fundamental
domain `s` (`MeasureTheory.QuotientMeasureEqMeasurePreimage μ ν`). This file shows that the two
agree when `H` has a fundamental domain `s` for `μ`: then `π` carries `β μ` to `ν`. Hence, for
`F` on `H \ X`, the function `F ∘ π` has, for the cutoff measure, the same lower integral as `F`
for `ν` when `F` is a.e.-measurable for `ν`, and the same integrability and Bochner integral when
`F` is a.e.-strongly measurable for `ν`; and `H \ X` has the same volume for both measures. That
every measurable invariant function on `X` is of the form `F ∘ π` for a measurable `F` is
`MeasureTheory.exists_measurable_quotient_mk_eq`.

For a discrete subgroup `Γ` of a second countable locally compact Hausdorff group `G` with its
Borel σ-algebra, acting by left multiplication, and a left invariant measure `μ` on `G`, `π`
carries `Γ.cutoffMeasure μ` to the quotient measure on `Γ \ G`; the other statements apply to `Γ`
through `Subgroup.hasFundamentalDomain_mul_left`. This is the orbit space of the left action,
`MulAction.orbitRel.Quotient Γ G`, not Mathlib's coset space `G ⧸ Γ`, which is the orbit space of
the right action of `Γ.op`.

## Main results

* `MeasureTheory.IsOrbitCutoff.measurePreserving_quotient_mk`: for an orbit cutoff `β` and a
  fundamental domain, `π` carries `β μ` to the quotient measure.
* `MeasureTheory.measurePreserving_quotient_mk_cutoffMeasure`: the same for the measure
  `(count : Measure H).cutoffMeasure μ` weighted by the chosen cutoff.
* `MeasureTheory.lintegral_cutoffMeasure_quotient_mk`,
  `MeasureTheory.integrable_cutoffMeasure_quotient_mk_iff`,
  `MeasureTheory.integral_cutoffMeasure_quotient_mk`: integrals of `F ∘ π` over `H \ X` are
  integrals of `F` against the quotient measure.
* `MeasureTheory.cutoffMeasure_preimage_quotient_mk`, `MeasureTheory.cutoffMeasure_univ_eq`: the
  volumes agree.
* `Subgroup.measurePreserving_quotient_mk_cutoffMeasure`: for a discrete subgroup acting by left
  multiplication, `π` carries `Γ.cutoffMeasure μ` to the quotient measure.

Each result has an additive version.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H] [MeasurableSpace X]
  [Countable H] [MeasurableSingletonClass H] [MeasurableConstSMul H X] {μ : Measure X}
  [SMulInvariantMeasure H X μ] (ν : Measure (orbitRel.Quotient H X))
  [QuotientMeasureEqMeasurePreimage μ ν]

/-- **Cutoffs compute the quotient measure.** For an orbit cutoff `β` of a countable group `H`
with counting measure, an `H`-invariant measure `μ` and a fundamental domain `s` of `H` for `μ`,
the quotient map `π : X → H \ X` carries `β μ` to the quotient measure `ν`. -/
@[to_additive IsAddOrbitCutoff.measurePreserving_quotient_mk /-- **Cutoffs compute the quotient
measure.** For an additive orbit cutoff `β` of a countable additive group `H` with counting measure,
an `H`-invariant measure `μ` and a fundamental domain `s` of `H` for `μ`, the quotient map
`π : X → H \ X` carries `β μ` to the quotient measure `ν`. -/]
theorem IsOrbitCutoff.measurePreserving_quotient_mk {β : X → ℝ≥0∞}
    (hβ : IsOrbitCutoff (count : Measure H) β) {s : Set X} (hs : IsFundamentalDomain H s μ) :
    MeasurePreserving (Quotient.mk (orbitRel H X)) (μ.withDensity β) ν := by
  -- Test against `f ≥ 0`: `f ∘ π` is invariant, so its integral against `β μ` is that over `s`.
  have hπ : Measurable (Quotient.mk (orbitRel H X)) := measurable_quotient_mk''
  refine ⟨hπ, ?_⟩
  rw [hs.projection_respects_measure ν]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_inv (h : H) (x : X) : f (Quotient.mk _ (h • x)) = f (Quotient.mk _ x) :=
    congrArg f (Quotient.sound (mem_orbit x h))
  rw [lintegral_map hf hπ, lintegral_map hf hπ]
  exact hβ.lintegral_withDensity_eq_setLIntegral hs (hf.comp hπ) h_inv

variable [HasOrbitCutoff (count : Measure H) X] [HasFundamentalDomain H X μ]

/-- **The cutoff measure computes the quotient measure.** For a countable group `H` whose action
has an orbit cutoff for counting measure and a fundamental domain for an `H`-invariant measure `μ`,
the quotient map `π : X → H \ X` carries `(count : Measure H).cutoffMeasure μ` to the quotient
measure `ν`. -/
@[to_additive measurePreserving_quotient_mk_addCutoffMeasure /-- **The cutoff measure computes the
quotient measure.** For a countable additive group `H` whose additive action has an additive orbit
cutoff for counting measure and a fundamental domain for an `H`-invariant measure `μ`, the quotient
map `π : X → H \ X` carries `(count : Measure H).addCutoffMeasure μ` to the quotient measure `ν`.
-/]
theorem measurePreserving_quotient_mk_cutoffMeasure :
    MeasurePreserving (Quotient.mk (orbitRel H X)) ((count : Measure H).cutoffMeasure μ) ν := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := H) (α := X) (ν := μ)
  rw [cutoffMeasure_def]
  exact (isOrbitCutoff_orbitCutoff _).measurePreserving_quotient_mk ν hs

/-- The lower integral over `H \ X` by cutoffs of `F ∘ π` is the integral of `F` against the
quotient measure, for every a.e.-measurable `F : H \ X → [0, ∞]`. -/
@[to_additive lintegral_addCutoffMeasure_quotient_mk /-- The lower integral over `H \ X` by cutoffs
of `F ∘ π` is the integral of `F` against the quotient measure, for every a.e.-measurable
`F : H \ X → [0, ∞]`. -/]
theorem lintegral_cutoffMeasure_quotient_mk {F : orbitRel.Quotient H X → ℝ≥0∞}
    (hF : AEMeasurable F ν) :
    ∫⁻ x, F (Quotient.mk _ x) ∂(count : Measure H).cutoffMeasure μ = ∫⁻ y, F y ∂ν := by
  have hπ := measurePreserving_quotient_mk_cutoffMeasure (μ := μ) ν
  rw [← hπ.map_eq] at hF ⊢
  exact (lintegral_map' hF hπ.measurable.aemeasurable).symm

/-- `F ∘ π` is integrable over `H \ X` by cutoffs exactly when `F` is integrable for the quotient
measure, for every a.e.-strongly measurable `F`. -/
@[to_additive integrable_addCutoffMeasure_quotient_mk_iff /-- `F ∘ π` is integrable over `H \ X` by
cutoffs exactly when `F` is integrable for the quotient measure, for every a.e.-strongly measurable
`F`. -/]
theorem integrable_cutoffMeasure_quotient_mk_iff {E : Type*} [NormedAddCommGroup E]
    {F : orbitRel.Quotient H X → E} (hF : AEStronglyMeasurable F ν) :
    Integrable (fun x ↦ F (Quotient.mk _ x)) ((count : Measure H).cutoffMeasure μ) ↔
      Integrable F ν :=
  (measurePreserving_quotient_mk_cutoffMeasure ν).integrable_comp hF

/-- The integral over `H \ X` by cutoffs of `F ∘ π` is the integral of `F` against the quotient
measure, for every a.e.-strongly measurable `F`. -/
@[to_additive integral_addCutoffMeasure_quotient_mk /-- The integral over `H \ X` by cutoffs of
`F ∘ π` is the integral of `F` against the quotient measure, for every a.e.-strongly measurable `F`.
-/]
theorem integral_cutoffMeasure_quotient_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : orbitRel.Quotient H X → E} (hF : AEStronglyMeasurable F ν) :
    ∫ x, F (Quotient.mk _ x) ∂(count : Measure H).cutoffMeasure μ = ∫ y, F y ∂ν := by
  have hπ := measurePreserving_quotient_mk_cutoffMeasure (μ := μ) ν
  rw [← hπ.map_eq] at hF ⊢
  exact (integral_map hπ.measurable.aemeasurable hF).symm

/-- The preimage in `X` of a measurable set `U ⊆ H \ X` has the same measure for the cutoff measure
as `U` for the quotient measure. -/
@[to_additive addCutoffMeasure_preimage_quotient_mk /-- The preimage in `X` of a measurable set
`U ⊆ H \ X` has the same measure for the cutoff measure as `U` for the quotient measure. -/]
theorem cutoffMeasure_preimage_quotient_mk {U : Set (orbitRel.Quotient H X)}
    (hU : MeasurableSet U) :
    (count : Measure H).cutoffMeasure μ (Quotient.mk _ ⁻¹' U) = ν U :=
  (measurePreserving_quotient_mk_cutoffMeasure ν).measure_preimage hU.nullMeasurableSet

/-- The volume of `H \ X` computed by cutoffs is the total mass of the quotient measure. -/
@[to_additive addCutoffMeasure_univ_eq /-- The volume of `H \ X` computed by cutoffs is the total
mass of the quotient measure. -/]
theorem cutoffMeasure_univ_eq : (count : Measure H).cutoffMeasure μ univ = ν univ :=
  cutoffMeasure_preimage_quotient_mk ν MeasurableSet.univ

end MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] {μ : Measure G} [μ.IsMulLeftInvariant]

/-- **The cutoff measure of a discrete subgroup computes the quotient measure.** For a discrete
subgroup `Γ` of a second countable locally compact Hausdorff group `G` with its Borel σ-algebra
(`BorelSpace G`), acting by left multiplication, and a left invariant measure `μ`, the quotient
map `π : G → Γ \ G` carries `Γ.cutoffMeasure μ` to the quotient measure `ν`. -/
@[to_additive /-- **The cutoff measure of a discrete additive subgroup computes the quotient
measure.** For a discrete additive subgroup `Γ` of a second countable locally compact Hausdorff
additive group `G` with its Borel σ-algebra (`BorelSpace G`), acting by left addition, and a left
invariant measure `μ`, the quotient map `π : G → Γ \ G` carries `Γ.addCutoffMeasure μ` to the
quotient measure `ν`. -/]
theorem measurePreserving_quotient_mk_cutoffMeasure (ν : Measure (orbitRel.Quotient Γ G))
    [QuotientMeasureEqMeasurePreimage μ ν] :
    MeasurePreserving (Quotient.mk (orbitRel Γ G)) (Γ.cutoffMeasure μ) ν := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have := Γ.hasFundamentalDomain_mul_left μ
  exact MeasureTheory.measurePreserving_quotient_mk_cutoffMeasure ν

end Subgroup
