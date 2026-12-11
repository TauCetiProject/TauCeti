/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence
public import TauCeti.Probability.Gibbs.Specification

/-!
# Local limits of resampled measures are Gibbs

Let `γ` be a uniformly quasilocal specification on the full shift of configurations `I → E`,
over an arbitrary measurable spin space `E`: every cylinder probability `ω ↦ γ_Λ(C | ω)` is a
quasilocal function of the boundary condition (`TauCeti.Specification.IsUniformlyQuasilocal`).
Probability measures on the configurations carry the topology of local convergence
(`TauCeti.localConvergence`), convergence of the mass of every cylinder event. This file shows
that local limits of measures resampled in growing volumes are Gibbs.

The analytic input is that integration against a bounded measurable quasilocal function is
continuous for local convergence (`TauCeti.IsQuasilocalFun.continuous_integral_localConvergence`).
Applied to the cylinder probabilities of `γ`, it makes each DLR equation
`∫ γ_Λ(C | ω) dμ(ω) = μ(C)` a closed condition on `μ`.

## Main statements

* `TauCeti.Specification.IsUniformlyQuasilocal.isClosed_setOf_isGibbs`: the Gibbs probability
  measures of a uniformly quasilocal specification are closed for local convergence.
* `TauCeti.Specification.IsUniformlyQuasilocal.isGibbs_of_mapClusterPt_bind`: if `ν_i` are
  probability measures and the finite volumes `Λ_i` tend to `I`, every cluster point of the
  resampled measures `ν_i γ_{Λ_i}` for local convergence is Gibbs (Georgii, Theorem (4.17)).
* `TauCeti.Specification.IsUniformlyQuasilocal.isGibbs_of_tendsto_bind`: in particular, if the
  masses `ν_i γ_{Λ_i}(C)` of the cylinder events converge to `μ(C)`, then `μ` is Gibbs.

The cluster-point theorem is the case of local convergence of
`TauCeti.Specification.isGibbs_of_mapClusterPt_bind_of_isClosed`. Its weak-topology counterpart
`TauCeti.Specification.isGibbs_of_mapClusterPt` holds on any subshift over a countable discrete
spin space, under the weaker hypothesis that `γ` is quasilocal, but only for boundary conditions
`ω`; here the spin space is arbitrary, the measures `ν_i` are arbitrary, and `γ` lives on the
full shift and is uniformly quasilocal.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Remark (4.3)(2), pp. 59–60, and Theorem (4.17), p. 67.

## Related work

M. Cipollina's GibbsMeasure (`github.com/or4nge19/GibbsMeasure`) proves Georgii's
Theorem (4.17) for its quasilocal specifications on `S → E` (`limitGibbs_subset_GP`, in
`GibbsMeasure/Specification/LocalLimits.lean`). Here the specification lives on the full shift
and its quasilocality is read on cylinder events. No code from that project is used.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

variable {I E : Type*} [MeasurableSpace E]

namespace Specification

variable {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E]
  {γ : Specification (⊤ : Subshift Γ I E)}

/-- For a uniformly quasilocal specification, the integral `μ ↦ ∫ γ_Λ(C | ω) dμ(ω)` of a
cylinder probability is continuous for local convergence. -/
theorem IsUniformlyQuasilocal.continuous_integral_kernel (hγ : γ.IsUniformlyQuasilocal)
    (Λ : Finset I) {A : Set (I → E)} (hA : A ∈ measurableCylinders fun _ : I ↦ E) :
    Continuous[localConvergence ((⊤ : Subshift Γ I E) : Set (I → E)), _]
      fun μ : ProbabilityMeasure (⊤ : Subshift Γ I E) ↦
        ∫ ω, (γ.kernel Λ ω).real ((↑) ⁻¹' A) ∂(μ : Measure (⊤ : Subshift Γ I E)) := by
  obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  have hC : MeasurableSet
      ((↑) ⁻¹' cylinder (α := fun _ : I ↦ E) s t : Set (⊤ : Subshift Γ I E)) :=
    measurable_subtypeVal (MeasurableSet.cylinder s ht)
  have hq := isUniformlyQuasilocal_iff.1 hγ Λ s t ht
  simp only [← measureReal_def] at hq
  have hm : Measurable fun ω : I → E ↦
      (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩).real
        ((↑) ⁻¹' cylinder (α := fun _ : I ↦ E) s t : Set (⊤ : Subshift Γ I E)) := by
    simp only [measureReal_def]
    exact ((γ.measurable_kernel_apply Λ hC).comp (measurable_id.subtype_mk)).ennreal_toReal
  -- the integrand is `ω ↦ γ_Λ(C | ⟨ω.val, _⟩)`, and `⟨ω.val, _⟩` is `ω` by structure eta
  exact hq.continuous_integral_localConvergence hm fun ω ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

/-- For a uniformly quasilocal specification, the probability measures satisfying the DLR
equation `∫ γ_Λ(C | ω) dμ(ω) = μ(C)` of one finite set `Λ` and one measurable cylinder `C` form
a closed set for local convergence. -/
theorem IsUniformlyQuasilocal.isClosed_setOf_lintegral_kernel_eq (hγ : γ.IsUniformlyQuasilocal)
    (Λ : Finset I) {A : Set (I → E)} (hA : A ∈ measurableCylinders fun _ : I ↦ E) :
    IsClosed[localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))]
      {μ : ProbabilityMeasure (⊤ : Subshift Γ I E) |
        ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂(μ : Measure (⊤ : Subshift Γ I E)) =
          (μ : Measure (⊤ : Subshift Γ I E)) ((↑) ⁻¹' A)} := by
  let _ := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  have hmeas : MeasurableSet ((↑) ⁻¹' A : Set (⊤ : Subshift Γ I E)) :=
    measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA)
  -- Both sides are at most `1`, so the equation may be read in `ℝ`.
  have key (μ : ProbabilityMeasure (⊤ : Subshift Γ I E)) :
      ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂(μ : Measure (⊤ : Subshift Γ I E)) =
          (μ : Measure (⊤ : Subshift Γ I E)) ((↑) ⁻¹' A) ↔
        ∫ ω, (γ.kernel Λ ω).real ((↑) ⁻¹' A) ∂(μ : Measure (⊤ : Subshift Γ I E)) =
          (μ ((↑) ⁻¹' A) : ℝ) := by
    have hle : ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂(μ : Measure (⊤ : Subshift Γ I E)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((lintegral_mono fun _ ↦ prob_le_one).trans_eq (by simp))
    simp_rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, measureReal_def,
      integral_toReal ((γ.measurable_kernel_apply Λ hmeas).aemeasurable)
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    exact (ENNReal.toReal_eq_toReal_iff' hle (measure_ne_top _ _)).symm
  simp_rw [key]
  exact isClosed_eq (hγ.continuous_integral_kernel Λ hA)
    (NNReal.continuous_coe.comp (continuous_localConvergence_apply hA))

/-- **Gibbs measures are closed for local convergence.** The Gibbs probability measures of a
uniformly quasilocal specification on the full shift form a closed set for local
convergence. -/
theorem IsUniformlyQuasilocal.isClosed_setOf_isGibbs (hγ : γ.IsUniformlyQuasilocal) :
    IsClosed[localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))]
      {μ : ProbabilityMeasure (⊤ : Subshift Γ I E) |
        γ.IsGibbs (μ : Measure (⊤ : Subshift Γ I E))} := by
  let _ := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  rw [setOf_isGibbs_eq_iInter]
  exact isClosed_iInter fun Λ ↦ isClosed_biInter fun A hA ↦
    hγ.isClosed_setOf_lintegral_kernel_eq Λ hA

/-- **Local limits are Gibbs** (Georgii, Theorem (4.17)). Let `γ` be a uniformly quasilocal
specification on the full shift, `ν_i` probability measures and `Λ_i` finite volumes tending to
`I` along a filter. Every cluster point, for local convergence, of the resampled measures
`ν_i γ_{Λ_i}` is a Gibbs measure. -/
theorem IsUniformlyQuasilocal.isGibbs_of_mapClusterPt_bind (hγ : γ.IsUniformlyQuasilocal)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop)
    (ν : ι → Measure (⊤ : Subshift Γ I E)) [∀ i, IsProbabilityMeasure (ν i)]
    {μ : ProbabilityMeasure (⊤ : Subshift Γ I E)}
    (hμ : @MapClusterPt _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))) _ μ l
      fun i ↦ ((ν i).bind (γ.kernel (Λ i))).toProbabilityMeasure) :
    γ.IsGibbs (μ : Measure (⊤ : Subshift Γ I E)) :=
  letI : TopologicalSpace (ProbabilityMeasure (⊤ : Subshift Γ I E)) :=
    localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  isGibbs_of_mapClusterPt_bind_of_isClosed hγ.isClosed_setOf_lintegral_kernel_eq hΛ ν hμ

/-- **Local limits are Gibbs**, for convergent sequences of cylinder masses. Let `γ` be a
uniformly quasilocal specification on the full shift, `ν_i` probability measures and `Λ_i`
finite volumes tending to `I` along a nontrivial filter. If the masses `ν_i γ_{Λ_i}(C)` of the
measurable cylinder events converge to `μ(C)`, then `μ` is a Gibbs measure. -/
theorem IsUniformlyQuasilocal.isGibbs_of_tendsto_bind (hγ : γ.IsUniformlyQuasilocal)
    {ι : Type*} {l : Filter ι} [l.NeBot] {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop)
    (ν : ι → Measure (⊤ : Subshift Γ I E)) [∀ i, IsProbabilityMeasure (ν i)]
    (μ : ProbabilityMeasure (⊤ : Subshift Γ I E))
    (h : ∀ C ∈ measurableCylinders fun _ : I ↦ E,
      Tendsto (fun i ↦ (ν i).bind (γ.kernel (Λ i)) ((↑) ⁻¹' C)) l
        (𝓝 ((μ : Measure (⊤ : Subshift Γ I E)) ((↑) ⁻¹' C)))) :
    γ.IsGibbs (μ : Measure (⊤ : Subshift Γ I E)) := by
  let _ := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  refine hγ.isGibbs_of_mapClusterPt_bind hΛ ν (Tendsto.mapClusterPt ?_)
  refine tendsto_localConvergence_iff.2 fun C hC ↦ ENNReal.tendsto_coe.1 ?_
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    Measure.coe_toProbabilityMeasure]
  -- `tendsto_localConvergence_iff` restricts `C` along `Subtype.val` on `↥(↑⊤ : Set (I → E))`,
  -- whose predicate `· ∈ ↑⊤` unfolds to the subshift's `· ∈ ⊤` (as in `SetLike.coe_sort_coe`).
  -- The measures' types depend on that predicate, so no rewrite reaches it.
  exact h C hC

end Specification

end TauCeti
