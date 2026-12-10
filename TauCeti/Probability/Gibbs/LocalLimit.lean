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
continuous for local convergence (`TauCeti.IsQuasilocalFun.continuous_integral_localConvergence`):
such a function is a uniform limit of bounded measurable local functions, whose integrals are
continuous by the definition of local convergence. Applied to the cylinder probabilities of `γ`,
it makes each DLR equation `∫ γ_Λ(C | ω) dμ(ω) = μ(C)` a closed condition on `μ`.

## Main statements

* `TauCeti.Specification.IsUniformlyQuasilocal.isClosed_setOf_isGibbs`: the Gibbs probability
  measures of a uniformly quasilocal specification are closed for local convergence.
* `TauCeti.Specification.IsUniformlyQuasilocal.isGibbs_of_mapClusterPt_bind`: if `ν_i` are
  probability measures and the finite volumes `Λ_i` tend to `I`, every cluster point of the
  resampled measures `ν_i γ_{Λ_i}` for local convergence is Gibbs (Georgii, Theorem (4.17)).
* `TauCeti.Specification.IsUniformlyQuasilocal.isGibbs_of_tendsto_bind`: in particular, if the
  masses `ν_i γ_{Λ_i}(C)` of the cylinder events converge to `μ(C)`, then `μ` is Gibbs.

For a countable discrete spin space, local convergence is the weak topology
(`TauCeti.localConvergence_eq_of_countable`), and the cluster-point theorem extends
`TauCeti.Specification.isGibbs_of_mapClusterPt` from boundary conditions `ω` to arbitrary
measures `ν_i`.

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

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace TauCeti

variable {I E : Type*} [MeasurableSpace E]

/-- **Integrals of quasilocal functions are continuous.** For a bounded measurable quasilocal
function `f` of the configurations, the integral `μ ↦ ∫ f dμ` is continuous for local
convergence on the probability measures on any set `X` of configurations. -/
theorem IsQuasilocalFun.continuous_integral_localConvergence {X : Set (I → E)}
    {f : (I → E) → ℝ} (hf : IsQuasilocalFun f) (hfm : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) :
    Continuous[localConvergence X, _] fun μ : ProbabilityMeasure X ↦
      ∫ ω, f ω.val ∂(μ : Measure X) := by
  classical
  refine @continuous_iff_continuousAt _ _ (localConvergence X) _ _ |>.2 fun μ ↦ ?_
  obtain ⟨ξ⟩ := nonempty_of_isProbabilityMeasure (μ : Measure X)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨Δ, hΔ⟩ := isQuasilocalFun_iff.1 hf (ε / 3) (by positivity)
  -- `g` freezes the spins outside `Δ` at `ξ`: a bounded measurable local function, which is
  -- within `ε / 3` of `f`
  let g : (Δ → E) → ℝ := fun x ↦ f (updateFinset ξ.val Δ x)
  have hint (ν : ProbabilityMeasure X) {h : (I → E) → ℝ} (hhm : Measurable h)
      (hh : ∀ ω, |h ω| ≤ C) : Integrable (fun ω : X ↦ h ω.val) (ν : Measure X) :=
    .of_bound (hhm.comp measurable_subtypeVal).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hh _))
  have hclose (ν : ProbabilityMeasure X) :
      dist (∫ ω, g (Δ.restrict ω.val) ∂(ν : Measure X)) (∫ ω, f ω.val ∂(ν : Measure X)) ≤
        ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hint ν (h := fun x ↦ g (Δ.restrict x))
      ((hfm.comp measurable_updateFinset).comp (Finset.measurable_restrict Δ)) fun _ ↦ hC _)
      (hint ν hfm hC)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 3) (ae_of_all _ fun ω ↦ ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact hΔ _ _ fun i hi ↦ by simp [updateFinset, hi]
  have hg := Metric.tendsto_nhds.1 (@Continuous.tendsto _ _ (localConvergence X) _ _
    (_root_.TauCeti.continuous_integral_localConvergence (X := X) (g := g)
      (hfm.comp measurable_updateFinset) fun _ ↦ hC _) μ) (ε / 3) (by positivity)
  filter_upwards [hg] with ν hν
  have h₁ := hclose ν
  have h₂ := hclose μ
  rw [dist_comm] at h₁
  linarith [dist_triangle4 (∫ ω, f ω.val ∂(ν : Measure X))
    (∫ ω, g (Δ.restrict ω.val) ∂(ν : Measure X)) (∫ ω, g (Δ.restrict ω.val) ∂(μ : Measure X))
    (∫ ω, f ω.val ∂(μ : Measure X))]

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
  have hm : Measurable fun ω : I → E ↦
      (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩
        ((↑) ⁻¹' cylinder (α := fun _ : I ↦ E) s t : Set (⊤ : Subshift Γ I E))).toReal :=
    ((γ.measurable_kernel_apply Λ hC).comp (measurable_id.subtype_mk)).ennreal_toReal
  -- `⟨ω.val, _⟩` is `ω`, and `κ.real C` is `(κ C).toReal`, both by definition
  exact (isUniformlyQuasilocal_iff.1 hγ Λ s t ht).continuous_integral_localConvergence hm
    fun ω ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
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
  have key : {μ : ProbabilityMeasure (⊤ : Subshift Γ I E) |
      γ.IsGibbs (μ : Measure (⊤ : Subshift Γ I E))} =
      ⋂ (Λ : Finset I) (A ∈ measurableCylinders fun _ : I ↦ E),
        {μ : ProbabilityMeasure (⊤ : Subshift Γ I E) |
          ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂(μ : Measure (⊤ : Subshift Γ I E)) =
            (μ : Measure (⊤ : Subshift Γ I E)) ((↑) ⁻¹' A)} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter]
    exact isGibbs_iff_forall_lintegral_eq
  rw [key]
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
    γ.IsGibbs (μ : Measure (⊤ : Subshift Γ I E)) := by
  let _ := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  refine isGibbs_iff_forall_lintegral_eq.2 fun Δ A hA ↦
    (hγ.isClosed_setOf_lintegral_kernel_eq Δ hA).mem_of_mapClusterPt hμ ?_
  -- Once `Δ ⊆ Λ_i`, consistency gives `(ν_i γ_{Λ_i}) γ_Δ = ν_i γ_{Λ_i}`.
  filter_upwards [hΛ.eventually (eventually_ge_atTop Δ)] with i hi
  have hmeas : MeasurableSet ((↑) ⁻¹' A : Set (⊤ : Subshift Γ I E)) :=
    measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA)
  have hc := congrArg (· ((↑) ⁻¹' A)) (γ.bind_bind_kernel_of_subset hi (ν i))
  rw [Measure.bind_apply hmeas (γ.measurable_kernel Δ).aemeasurable] at hc
  -- The closed set lives on `ProbabilityMeasure ↥(⊤ : Set _)`, the same subtype as
  -- `ProbabilityMeasure ↥⊤` up to unfolding the membership of the subshift, so `exact` is used.
  exact hc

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
  -- as above, the two forms of the subtype of the full shift agree only up to unfolding
  exact h C hC

end Specification

end TauCeti
