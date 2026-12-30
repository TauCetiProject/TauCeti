/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin.GeneralSpin
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.StandardBorel
import TauCeti.MeasureTheory.Measure.SetwiseLimit
import TauCeti.Probability.Gibbs.LocalLimit

/-!
# Existence of the Gibbs measure under Dobrushin's condition

Let `γ` be a uniformly quasilocal specification on the full shift of configurations `I → S` whose
interdependence coefficients satisfy `sup_i ∑_j c_{ij} < 1`. By Dobrushin's uniqueness theorem
(`TauCeti.Specification.gibbsSet_subsingleton_of_dobrushin`) it has at most one Gibbs probability
measure. This file proves that on a nonempty standard Borel spin space it has exactly one. The spin
space need not be compact, so this is not a compactness argument.

The kernel `γ_Λ(· | ω)` is invariant under the single-site kernels at the sites of `Λ`, by
consistency. The sweeping argument for the uniqueness theorem therefore applies to two such
kernels: for a finite set `Δ` of sites and `ε > 0` there is a finite set `F` of sites with
`|γ_Λ(A | ω) - γ_Λ'(A | ω')| ≤ ε` for all finite `Λ, Λ' ⊇ F`, all boundary conditions `ω, ω'` and
all events `A` of the spins in `Δ`
(`TauCeti.Specification.IsUniformlyQuasilocal.exists_finset_abs_measureReal_kernel_sub_le`).
Hence the laws of the spins in `Δ` converge uniformly on events, their limits are probability
measures, and these are consistent. Kolmogorov's extension theorem on standard Borel spaces gives a
probability measure with these marginals, which is Gibbs as a local limit of the kernels.

## Main results

* `TauCeti.Specification.IsUniformlyQuasilocal.exists_finset_abs_measureReal_kernel_sub_le`: under
  Dobrushin's condition the finite-volume kernels are Cauchy on the events of a finite set of
  sites, uniformly in the event and in the boundary conditions.
* `TauCeti.Specification.existsUnique_isGibbs_of_dobrushin_of_standardBorel`: existence and
  uniqueness of the Gibbs probability measure on a nonempty standard Borel spin space.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Theorem (8.7), p. 142, and Theorem (8.23), pp. 154–155.

## Related work

B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>),
`MSSS/Lattice/Gibbs/Dobrushin.lean`, proves the theorem for countably many sites
(`existsUnique_gibbs_of_dobrushin`), also with repeated single-site integration and Kolmogorov's
extension theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]
  {γ : Specification (⊤ : Subshift Γ I S)}

/-- **Finite-volume kernels under Dobrushin's condition.** Let `γ` be a uniformly quasilocal
specification on the full shift with `sup_i ∑_j c_{ij} < 1`. For a finite set `Δ` of sites and
`ε > 0` there is a finite set `F` of sites such that, for all finite `Λ, Λ' ⊇ F` and all boundary
conditions `ω, ω'`, the probabilities `γ_Λ(A | ω)` and `γ_Λ'(A | ω')` of every event `A` of the
spins in `Δ` differ by at most `ε`. -/
theorem IsUniformlyQuasilocal.exists_finset_abs_measureReal_kernel_sub_le
    (hγ : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1) (Δ : Finset I) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F : Finset I, ∀ Λ Λ' : Finset I, F ⊆ Λ → F ⊆ Λ' → ∀ ω ω' : (⊤ : Subshift Γ I S),
      ∀ t : Set (Δ → S), MeasurableSet t →
        |(γ.kernel Λ ω).real ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ t) -
          (γ.kernel Λ' ω').real ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ t)| ≤ ε := by
  classical
  have hv : ∑' j, (Δ : Set I).indicator (1 : I → ENNReal) j ≠ ⊤ := by
    rw [tsum_eq_sum (s := Δ) fun j hj ↦ indicator_of_notMem (by simpa using hj) _]
    exact ENNReal.sum_ne_top.2 fun j _ ↦ by by_cases hj : j ∈ Δ <;> simp [hj]
  obtain ⟨F, hF⟩ := hγ.exists_finset_abs_integral_sub_integral_le hc hv
    (ENNReal.ofReal_pos.2 hε).ne'
  -- By consistency, `γ_Λ(· | ω)` is invariant under the single-site kernels in `Λ`.
  have hinv {Λ : Finset I} (hΛ : F ⊆ Λ) (ω : (⊤ : Subshift Γ I S)) (i : I) (hi : i ∈ F) :
      (γ.kernel Λ ω).bind (γ.kernel {i}) = γ.kernel Λ ω := by
    simpa only [Measure.dirac_bind (γ.measurable_kernel Λ)] using
      γ.bind_bind_kernel_of_subset (Finset.singleton_subset_iff.2 (hΛ hi)) (Measure.dirac ω)
  refine ⟨F, fun Λ Λ' hΛ hΛ' ω ω' t ht ↦ ?_⟩
  set E : Set (⊤ : Subshift Γ I S) := (↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ t
  have hE : MeasurableSet E := measurable_subtypeVal (MeasurableSet.cylinder Δ ht)
  have h := hF 1 (E.indicator 1) (measurable_const.indicator hE)
    (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])
    (DependsOn.isQuasilocalFun Δ.finite_toSet fun ω η hωη ↦ by
      have : Δ.restrict ω = Δ.restrict η := funext fun k ↦ hωη k k.property
      simp only [E, indicator, mem_preimage, mem_cylinder, this, Pi.one_apply])
    (siteOscillation_indicator_preimage_cylinder_le Δ t) (γ.kernel Λ ω) (γ.kernel Λ' ω')
    inferInstance inferInstance (hinv hΛ ω) (hinv hΛ' ω')
  rwa [integral_indicator_one hE, integral_indicator_one hE,
    ENNReal.ofReal_le_ofReal_iff hε.le] at h

/-- Under Dobrushin's condition there are probability measures on the finite products of the spin
space to which the laws of the spins under `γ_Λ(· | ω)` converge on every event. -/
private theorem IsUniformlyQuasilocal.exists_tendsto_measureReal_kernel
    (hγ : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1)
    (ω : (⊤ : Subshift Γ I S)) (Δ : Finset I) :
    ∃ P : Measure (Δ → S), IsProbabilityMeasure P ∧ ∀ t : Set (Δ → S), MeasurableSet t →
      Tendsto (fun Λ ↦ (γ.kernel Λ ω).real ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ t)) atTop
        (𝓝 (P.real t)) := by
  classical
  have hr : Measurable fun η : (⊤ : Subshift Γ I S) ↦ Δ.restrict η.val :=
    (Finset.measurable_restrict Δ).comp measurable_subtypeVal
  have hreal (Λ : Finset I) {t : Set (Δ → S)} (ht : MeasurableSet t) :
      ((γ.kernel Λ ω).map fun η ↦ Δ.restrict η.val).real t =
        (γ.kernel Λ ω).real ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ t) :=
    map_measureReal_apply hr ht
  -- The laws of the spins in `Δ` are Cauchy, uniformly on events.
  have hcauchy : UniformCauchySeqOn
      (fun Λ (t : Set (Δ → S)) ↦ ((γ.kernel Λ ω).map fun η ↦ Δ.restrict η.val).real t) atTop
      {t | MeasurableSet t} := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨F, hF⟩ := hγ.exists_finset_abs_measureReal_kernel_sub_le hc Δ (half_pos hε)
    refine ⟨F, fun Λ hΛ Λ' hΛ' t ht ↦ ?_⟩
    rw [hreal Λ ht, hreal Λ' ht, Real.dist_eq]
    exact (hF Λ Λ' hΛ hΛ' ω ω t ht).trans_lt (half_lt_self hε)
  have (Λ : Finset I) :
      IsFiniteMeasure ((γ.kernel Λ ω).map fun η : (⊤ : Subshift Γ I S) ↦ Δ.restrict η.val) :=
    inferInstance
  have hlim (t : Set (Δ → S)) (ht : MeasurableSet t) :=
    (hcauchy.cauchySeq ht).tendsto_limUnder
  obtain ⟨P, _, hPt⟩ := exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn
    (hcauchy.tendstoUniformlyOn_of_tendsto (f := fun t ↦ limUnder atTop
      fun Λ ↦ ((γ.kernel Λ ω).map fun η : (⊤ : Subshift Γ I S) ↦ Δ.restrict η.val).real t) hlim)
  have htends (t : Set (Δ → S)) (ht : MeasurableSet t) : Tendsto
      (fun Λ ↦ (γ.kernel Λ ω).real ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ t)) atTop
        (𝓝 (P.real t)) := by
    rw [hPt t ht]
    exact (hlim t ht).congr fun Λ ↦ hreal Λ ht
  refine ⟨P, isProbabilityMeasure_iff_real.2 (tendsto_nhds_unique (htends univ .univ) ?_), htends⟩
  simp

/-- **Existence under Dobrushin's condition.** A uniformly quasilocal specification on the full
shift over a nonempty standard Borel spin space with `sup_i ∑_j c_{ij} < 1` has a Gibbs probability
measure. -/
private theorem IsUniformlyQuasilocal.exists_isGibbs_of_dobrushin [StandardBorelSpace S]
    [Nonempty S] (hγ : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1) :
    ∃ μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ ∧ γ.IsGibbs μ := by
  let ω₀ : (⊤ : Subshift Γ I S) := ⟨fun _ ↦ Classical.arbitrary S, Subshift.mem_top _⟩
  choose P hP hlim using hγ.exists_tendsto_measureReal_kernel hc ω₀
  -- The limits are consistent, since the laws of the spins under the kernels are.
  have hproj : IsProjectiveMeasureFamily (α := fun _ : I ↦ S) P := fun Δ Δ' hΔ ↦ by
    have hr : Measurable (Finset.restrict₂ (π := fun _ : I ↦ S) hΔ) :=
      Finset.measurable_restrict₂ hΔ
    ext t ht
    refine Eq.trans ?_ (Measure.map_apply hr ht).symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique (hlim Δ' t ht) (hlim Δ _ (hr ht)))
  obtain ⟨ν, hν, hνP⟩ := Measure.exists_isProjectiveLimit (X := fun _ : I ↦ S) P hproj
  have hmk : Measurable fun η : I → S ↦ (⟨η, Subshift.mem_top η⟩ : (⊤ : Subshift Γ I S)) :=
    measurable_id.subtype_mk
  refine ⟨ν.map fun η ↦ ⟨η, Subshift.mem_top η⟩, inferInstance,
    γ.isGibbs_of_tendsto_bind hγ tendsto_id (fun _ ↦ Measure.dirac ω₀) _ fun A hA ↦ ?_⟩
  obtain ⟨Δ, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  simp only [id_eq, Measure.dirac_bind (γ.measurable_kernel _)]
  rw [Measure.map_apply hmk (measurable_subtypeVal (MeasurableSet.cylinder Δ ht))]
  refine (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  have h := hlim Δ t ht
  rw [← hνP Δ, map_measureReal_apply (Finset.measurable_restrict Δ) ht] at h
  exact h

/-- **Dobrushin's theorem on a standard Borel spin space.** A uniformly quasilocal specification on
the full shift over a nonempty standard Borel spin space whose interdependence coefficients satisfy
`sup_i ∑_j c_{ij} < 1` has exactly one Gibbs probability measure. The set of sites may be
uncountable, and the topology of the spin space plays no role. -/
theorem existsUnique_isGibbs_of_dobrushin_of_standardBorel [StandardBorelSpace S] [Nonempty S]
    (γ : Specification (⊤ : Subshift Γ I S)) (hγ : γ.IsUniformlyQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ ∧ γ.IsGibbs μ := by
  obtain ⟨μ, hμ, hμG⟩ := hγ.exists_isGibbs_of_dobrushin hc
  refine ⟨μ, ⟨hμ, hμG⟩, fun ν ⟨hν, hνG⟩ ↦ ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (γ.gibbsSet_subsingleton_of_dobrushin hγ hc
    (x := ⟨ν, hν⟩) (y := ⟨μ, hμ⟩) (mem_gibbsSet_iff.2 hνG) (mem_gibbsSet_iff.2 hμG))

end TauCeti.Specification
