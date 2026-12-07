/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Capped
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart

/-!
# The capped and pair-of-pants structures in the charts of a manifold

Let `σ` be a two-form on a manifold `M` compatible with a smooth almost complex structure `J₀`,
and let `J q t` be period-one `σ`-tame end structures which are `C^n` on `ℝ × M`. This file reads
the capped structures `TauCeti.SmoothTwoForm.Compatible.cappedAlmostComplex h₀ J hJ` and the
pair-of-pants structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ` in the
charts of `M`, as families over the plane chart `ℝ × ℝ`, and shows that they are `C^n` there, which
is the regularity the Floer compactness and asymptotic arguments ask of their structures.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `Compatible.contDiffOn_almostComplexInChartAt_cappedAlmostComplex`: the capped structures of a
  fixed neck length are `C^n` in the charts of `M`.
* `Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex`: so is the pair-of-pants
  structure, on the pair of pants.
* `Compatible.exists_eq_pairOfPantsAlmostComplex`: the pair-of-pants structure extended to the
  plane chart, `C²` and tamed on the pair of pants.
-/

public section

open Bundle Complex Function Set
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The capped structures are `C^n` in the charts of `M`.** The capped structures with cutoff
parameter `1` and a fixed neck length `L`, read in the chart at every point of `M`, are `C^n` on the
whole plane chart `ℝ × ℝ`, for period-one end structures which are `C^n` on `ℝ × M`. -/
theorem Compatible.contDiffOn_almostComplexInChartAt_cappedAlmostComplex {ω : SmoothTwoForm I M}
    {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1) {n : ℕ∞}
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (L : ℝ) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z ↦
        (h₀.cappedAlmostComplex J hJ 1 L (equivRealProdCLM.symm z)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
  contDiffOn_almostComplexInChartAt_almostComplexStructureAt
    (J := fun z ↦ h₀.cappedAlmostComplex J hJ 1 L (equivRealProdCLM.symm z))
    (fun z _ x ↦ (h₀.contMDiff_cappedAlmostComplex J hJ hJp hJs contMDiff_const contMDiff_const
      ((equivRealProdCLM.symm.contDiff.contMDiff).comp contMDiff_fst) contMDiff_snd) (z, x)) α

/-- **The pair-of-pants structure is `C^n` in the charts of `M`.** A family of structures on the
plane chart which agrees on the pair of pants `S` with the pair-of-pants structure
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`, read in the chart at every
point of `M`, is `C^n` on `S` times the chart target, for period-one end structures which are
`C^n` on `ℝ × M`. Near each point of `S` it is a capped structure of a fixed neck length
(`TauCeti.SmoothTwoForm.Compatible.cappedAlmostComplex_eq_pairOfPantsAlmostComplex`). -/
theorem Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex
    {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1) {n : ℕ∞}
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ z (hz : z ∈ thricePuncturedSphereReal), J' z =
      (h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt)
    (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) := by
  refine contDiffOn_of_locally_contDiffOn fun p hp ↦ ?_
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation (C := {equivRealProdCLM.symm p.1})
    isCompact_singleton (singleton_subset_iff.2 hp.1)
  refine ⟨(equivRealProdCLM.symm ⁻¹' interior (truncation T)) ×ˢ univ,
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).prod isOpen_univ,
    ⟨hT rfl, mem_univ _⟩, ?_⟩
  refine ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs T α).mono
    fun q (hq : q ∈ (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) ∩
      (equivRealProdCLM.symm ⁻¹' interior (truncation T)) ×ˢ univ) ↦
        ⟨mem_univ _, hq.1.2⟩).congr fun q hq ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [almostComplexInChartAt_apply, almostComplexInChartAt_apply, hJ' q.1 hq.1.1,
    h₀.pairOfPantsAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation J hJ
      (w := ⟨equivRealProdCLM.symm q.1, hq.1.1⟩) (interior_subset hq.2.1)]

/-- **The pair-of-pants structure, extended to the plane chart.** Extending the pair-of-pants
structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ` off the pair of pants
`S` by `J₀` gives a family of structures on the plane chart which agrees on `S` with the
pair-of-pants structure, is `C²` on `S` in the charts of `M`
(`TauCeti.SmoothTwoForm.Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex`), and
is tamed by `ω` on `S`. -/
theorem Compatible.exists_eq_pairOfPantsAlmostComplex {ω : SmoothTwoForm I M}
    {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2))) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J hJ
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) ∧
      ∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (h₀.isNondegenerate.symplecticFormAt x).Tames (J' z x) := by
  classical
  set J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) := fun z ↦
    if hz : z ∈ thricePuncturedSphereReal then
      (h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt
    else J₀.almostComplexStructureAt
  have hJ' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : J' z =
      (h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt :=
    by simp only [J', hz, ↓reduceDIte]
  refine ⟨J', hJ', h₀.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex hJ hJp hJs hJ',
    fun z hz x ↦ ?_⟩
  rw [hJ' z hz]
  exact h₀.isNondegenerate.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J hJ _) x

end TauCeti.SmoothTwoForm
