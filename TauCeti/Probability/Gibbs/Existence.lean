/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Closed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Existence and uniqueness of Gibbs measures by compactness

Let `γ` be a quasilocal specification on a subshift `X` of configurations `I → S`, over a
countable index set and a countable discrete alphabet. For a boundary condition `ω` and finite
volumes `Λ` growing to all of `I`, the finite-volume Gibbs measures `γ_Λ (· | ω)` have Gibbs
weak limit points: if `μ` is a weak cluster point, then `μ γ_Δ = μ` for every finite `Δ`,
because `γ_Λ γ_Δ = γ_Λ` once `Δ ⊆ Λ` and each DLR equation on a cylinder event is a weakly
closed condition (`TauCeti.Specification.isGibbs_of_mapClusterPt`).

For a finite alphabet the probability measures on `X` form a compact space, so a nonempty
subshift carries a Gibbs probability measure
(`TauCeti.Specification.exists_isGibbs_of_isQuasilocal`). Uniqueness is then insensitivity to
the boundary condition: there is at most one Gibbs probability measure `μ` exactly when, for
every boundary condition `ω` and every sequence of finite volumes `Λ_n` tending to `I`,
`γ_{Λ_n} (C | ω) → μ(C)` for every cylinder event `C`
(`TauCeti.Specification.isGibbs_unique_iff_tendsto`). One direction is the compactness argument;
for the other, any Gibbs `ν` satisfies `ν(C) = ∫ γ_{Λ_n} (C | ω) dν(ω)`, which tends to `μ(C)`
by dominated convergence (`TauCeti.Specification.IsGibbs.eq_of_ae_tendsto`).

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 6.26, p. 284, and Lemma 6.30, p. 287.
* D. Ruelle, *Thermodynamic Formalism*, 2nd ed., Cambridge University Press, 2004,
  Theorem 1.9, p. 18.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]
  {X : Subshift Γ I S} {γ : Specification X}

/-- **Uniqueness from convergence of the finite-volume kernels.** If, along a sequence of finite
volumes `Λ_n`, the masses `γ_{Λ_n} (C | ω)` of every cylinder event `C` converge to `μ(C)` for
`ν`-almost every `ω`, then a Gibbs probability measure `ν` is `μ`. -/
theorem IsGibbs.eq_of_ae_tendsto {μ ν : Measure X} [IsProbabilityMeasure ν]
    (hν : γ.IsGibbs ν) (Λ : ℕ → Finset I)
    (h : ∀ (s : Finset I) (t : Set (s → S)), MeasurableSet t → ∀ᵐ ω ∂ν,
      Tendsto (fun n => γ.kernel (Λ n) ω ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t)) atTop
        (𝓝 (μ ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t)))) :
    ν = μ := by
  -- By dominated convergence, `ν(C) = ∫ γ_{Λ_n} (C | ω) dν(ω) → μ(C)`.
  have hcyl : ∀ A ∈ measurableCylinders fun _ : I => S,
      ν ((↑) ⁻¹' A : Set X) = μ ((↑) ⁻¹' A) := by
    intro A hA
    obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
    have hC : MeasurableSet ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t : Set X) :=
      measurable_subtypeVal (MeasurableSet.cylinder s ht)
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := ν) 1
      (fun n => γ.measurable_kernel_apply (Λ n) hC) (fun n => ae_of_all _ fun _ => prob_le_one)
      (by simp) (h s t ht)
    simp_rw [hν.lintegral_kernel _ hC, lintegral_const, measure_univ, mul_one] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have huniv := hcyl univ (univ_mem_measurableCylinders _)
  rw [preimage_univ, measure_univ] at huniv
  have : IsFiniteMeasure μ := ⟨by rw [← huniv]; exact ENNReal.one_lt_top⟩
  refine ext_of_generate_finite _ Subshift.measurableSpace_eq_generateFrom_measurableCylinders
    ((isPiSystem_measurableCylinders).comap _) (fun B hB => ?_) (by rw [← huniv, measure_univ])
  obtain ⟨A, hA, rfl⟩ := hB
  exact hcyl A hA

variable [Countable I] [DiscreteTopology S] [DiscreteMeasurableSpace S]

/-- **Weak limit points of finite-volume Gibbs measures are Gibbs.** For a quasilocal
specification on a subshift over a countable discrete alphabet, a boundary condition `ω` and
finite volumes `Λ i` tending to `I` along a filter `l`, every weak cluster point of the
finite-volume Gibbs measures `γ_{Λ i} (· | ω)` is a Gibbs measure. -/
theorem isGibbs_of_mapClusterPt [Countable S] (hγ : γ.IsQuasilocal) {ι : Type*}
    {l : Filter ι} {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop) (ω : X)
    {μ : ProbabilityMeasure X}
    (hμ : MapClusterPt μ l fun i => (γ.kernel (Λ i) ω).toProbabilityMeasure) :
    γ.IsGibbs (μ : Measure X) := by
  refine isGibbs_iff_forall_lintegral_eq.2 fun Δ A hA =>
    (isClosed_setOf_lintegral_kernel_eq hγ Δ hA).mem_of_mapClusterPt hμ ?_
  -- Once `Δ ⊆ Λ i`, consistency gives `γ_{Λ i} γ_Δ = γ_{Λ i}` at `ω`.
  filter_upwards [hΛ.eventually (eventually_ge_atTop Δ)] with i hi
  have hmeas : MeasurableSet ((↑) ⁻¹' A : Set X) :=
    measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA)
  have hc := congrArg (· ((↑) ⁻¹' A)) (γ.bind_bind_kernel_of_subset hi (Measure.dirac ω))
  simp only [Measure.dirac_bind (γ.measurable_kernel _)] at hc
  rwa [Measure.bind_apply hmeas (γ.measurable_kernel Δ).aemeasurable] at hc

variable [Finite S]

/-- **Existence of Gibbs measures.** A quasilocal specification on a nonempty subshift over a
countable index set and a finite alphabet has a Gibbs probability measure. -/
theorem exists_isGibbs_of_isQuasilocal [Nonempty X] (hγ : γ.IsQuasilocal) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ γ.IsGibbs μ := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace
    (map (fun Λ : Finset I => (γ.kernel Λ (Classical.arbitrary X)).toProbabilityMeasure) atTop)
  exact ⟨μ, inferInstance, isGibbs_of_mapClusterPt hγ tendsto_id _ hμ⟩

/-- If a quasilocal specification on a subshift over a finite alphabet has at most the Gibbs
probability measure `μ`, then for every boundary condition `ω` and finite volumes `Λ i` tending
to `I` along a filter, the finite-volume Gibbs measures `γ_{Λ i} (· | ω)` converge weakly
to `μ`. -/
theorem tendsto_toProbabilityMeasure_kernel_of_forall_eq (hγ : γ.IsQuasilocal)
    {μ : ProbabilityMeasure X}
    (huniq : ∀ ν : ProbabilityMeasure X, γ.IsGibbs (ν : Measure X) → ν = μ) {ι : Type*}
    {l : Filter ι} {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop) (ω : X) :
    Tendsto (fun i => (γ.kernel (Λ i) ω).toProbabilityMeasure) l (𝓝 μ) :=
  tendsto_nhds_of_unique_mapClusterPt fun _ hν => huniq _ (isGibbs_of_mapClusterPt hγ hΛ ω hν)

/-- **Uniqueness of the Gibbs measure as boundary insensitivity.** For a quasilocal specification
on a subshift over a countable index set and a finite alphabet, `μ` is the only Gibbs
probability measure if and only if, for every boundary condition `ω` and every sequence of finite
volumes `Λ_n` tending to `I`, `γ_{Λ_n} (C | ω) → μ(C)` for every cylinder event `C`. -/
theorem isGibbs_unique_iff_tendsto (hγ : γ.IsQuasilocal) (μ : Measure X) :
    (∀ ν : Measure X, IsProbabilityMeasure ν → γ.IsGibbs ν → ν = μ) ↔
      ∀ (ω : X) (Λ : ℕ → Finset I), Tendsto Λ atTop atTop →
        ∀ (s : Finset I) (t : Set (s → S)), MeasurableSet t →
          Tendsto (fun n => γ.kernel (Λ n) ω ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t))
            atTop (𝓝 (μ ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t))) := by
  refine ⟨fun huniq ω Λ hΛ s t _ => ?_, fun h ν _ hν => ?_⟩
  · -- A weak cluster point `μ₀` of `γ_{Λ_n} (· | ω)` exists and is Gibbs, so it is `μ`.
    obtain ⟨μ₀, hμ₀⟩ := exists_clusterPt_of_compactSpace
      (map (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop)
    have hμ₀μ : (μ₀ : Measure X) = μ :=
      huniq _ inferInstance (isGibbs_of_mapClusterPt hγ hΛ ω hμ₀)
    have hlim := tendsto_toProbabilityMeasure_kernel_of_forall_eq hγ
      (fun ν hν => Subtype.ext ((huniq _ inferInstance hν).trans hμ₀μ.symm)) hΛ ω
    have hC := (ENNReal.continuous_coe.tendsto _).comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim
        (isClopen_preimage_cylinder (X := (X : Set (I → S))) s t))
    simp only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      Measure.coe_toProbabilityMeasure, hμ₀μ] at hC
    exact hC
  · obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset I))
    exact hν.eq_of_ae_tendsto Λ fun s t ht => ae_of_all _ fun ω => h ω Λ hΛ s t ht

end TauCeti.Specification
