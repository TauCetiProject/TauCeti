/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Convergence
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cylinder
import TauCeti.Probability.Gibbs.Tail
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# The extremal decomposition of Gibbs measures

Let `γ` be a specification on a subshift `X` of configurations `I → S`, over a countable index set
and a finite alphabet, and let `𝓣 = ⨅_Λ 𝓕_{Λᶜ}` be the tail σ-algebra. This file shows that every
Gibbs probability measure is a mixture of extreme ones, with one mixing kernel for all of them.

* `TauCeti.Specification.IsGibbs.ae_isGibbs_condExpKernel`: for a finite Gibbs measure `μ`, the
  regular conditional law `μ(· | 𝓣)(ω)` is Gibbs for `μ`-almost every `ω`.
* `TauCeti.Specification.exists_extremalDecomposition`: there is a kernel `Q`, measurable for the
  tail σ-algebra, such that for every Gibbs probability measure `μ`, the measure `Q ω` is an extreme
  point of the Gibbs probability measures `𝒢(γ)` for `μ`-almost every `ω`, and
  `μ(B) = ∫ Q ω (B) dμ(ω)` for every measurable `B`.
* `TauCeti.Specification.IsGibbs.ae_mem_extremePoints_condExpKernel`: in particular, the
  conditional law of a Gibbs probability measure given the tail is almost surely extreme.

## Implementation notes

Fix an increasing sequence of finite volumes `Λ_n` tending to `I`. The kernel `Q ω` is the weak
limit of the finite-volume Gibbs measures `γ_{Λ_n}(· | ω)` where that limit exists, and `0`
elsewhere. On a cylinder event `C` its value is `limsup_n γ_{Λ_n}(C | ω)` on the set where the
limit exists. That set is the set where the masses of the countably many cylinder events converge:
the space of probability measures on `X` is compact, and a cluster point of the sequence has the
limiting masses on cylinder events. Both are measurable for every `𝓕_{Λ_kᶜ}`, since dropping the
first `k` volumes changes neither, so `Q` is tail-measurable.

For a Gibbs probability measure `μ`, the kernels converge to `μ(· | 𝓣)(ω)` for `μ`-almost every
`ω` (`TauCeti.Specification.IsGibbs.ae_tendsto_kernel_condExpKernel`), so `Q` is a version of the
conditional law given the tail, simultaneously for all Gibbs measures. This makes `Q ω`
tail-trivial: for almost every `ω`, the measure `Q ω` is Gibbs, and `Q η = Q ω` for
`Q ω`-almost every `η` because `Q` is tail-measurable. Applying the conditional-law property to the
Gibbs measure `Q ω` itself, every tail event `T` has `Q η (T) = 1_T(η)` for `Q ω`-almost every
`η`, so `Q ω (T) = 1_T(η)` is `0` or `1`.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Propositions 6.69 and 6.70 and Theorem 6.72, pp. 315–318.
* H.-O. Georgii, *Gibbs measures and phase transitions*, 2nd ed., de Gruyter (2011), Theorem 7.26.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]
  {X : Subshift Γ I S} {γ : Specification X} {μ : Measure X}

/-- Along an increasing sequence of volumes, the `limsup` of the masses `γ_{Λ n} (A | ω)` is
measurable for the intersection of the exterior σ-algebras: dropping the first `k` volumes does not
change it, and `γ_{Λ (n + k)} (A | ·)` is measurable for `𝓕_{Λ_kᶜ}`. -/
private theorem measurable_limsup_kernel_apply {Λ : ℕ → Finset I} (hmono : Monotone Λ)
    {A : Set X} (hA : MeasurableSet A) :
    Measurable[⨅ n, X.exterior (Λ n : Set I)]
      fun ω => limsup (fun n => γ.kernel (Λ n) ω A) atTop := fun T hT =>
  MeasurableSpace.measurableSet_iInf.2 fun k => by
    have h : (fun ω => limsup (fun n => γ.kernel (Λ n) ω A) atTop) =
        fun ω => limsup (fun n => γ.kernel (Λ (n + k)) ω A) atTop :=
      funext fun ω => (limsup_nat_add (fun n => γ.kernel (Λ n) ω A) k).symm
    rw [h]
    exact Measurable.limsup (mδ := X.exterior (Λ k : Set I)) (fun n =>
      ((γ.kernel (Λ (n + k))).measurable_coe hA).mono
        (X.exterior_anti (Finset.coe_subset.2 (hmono (Nat.le_add_left k n)))) le_rfl) hT

/-- Along an increasing sequence of volumes, the set where the masses `γ_{Λ n} (A | ω)` converge
is measurable for the intersection of the exterior σ-algebras. -/
private theorem measurableSet_exists_tendsto_kernel_apply {Λ : ℕ → Finset I}
    (hmono : Monotone Λ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet[⨅ n, X.exterior (Λ n : Set I)]
      {ω | ∃ c, Tendsto (fun n => γ.kernel (Λ n) ω A) atTop (𝓝 c)} :=
  MeasurableSpace.measurableSet_iInf.2 fun k => by
    simp_rw [← tendsto_add_atTop_iff_nat (f := fun n => γ.kernel (Λ n) _ A) k]
    exact @StronglyMeasurable.measurableSet_exists_tendsto _ _ _ (X.exterior (Λ k : Set I))
      _ _ _ _ _ _ fun n => (((γ.kernel (Λ (n + k))).measurable_coe hA).mono
        (X.exterior_anti (Finset.coe_subset.2 (hmono (Nat.le_add_left k n)))) le_rfl
        ).stronglyMeasurable

variable [Countable I] [Finite S] [DiscreteTopology S] [DiscreteMeasurableSpace S]

/-- **The conditional laws given the tail are Gibbs.** For a finite Gibbs measure `μ` on a subshift
over a countable index set and a finite alphabet, the regular conditional law of `μ` given the tail
σ-algebra is a Gibbs measure at `μ`-almost every configuration. -/
theorem IsGibbs.ae_isGibbs_condExpKernel [IsFiniteMeasure μ] (hμ : γ.IsGibbs μ) :
    ∀ᵐ ω ∂μ, γ.IsGibbs (condExpKernel μ (⨅ D : Finset I, X.exterior D) ω) := by
  have hle := X.iInf_exterior_le
  -- The conditional law satisfies each of the countably many DLR equations on cylinder events.
  have key (Λ s : Finset I) (t : Set (s → S)) : ∀ᵐ ω ∂μ,
      ∫⁻ η, γ.kernel Λ η ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t)
          ∂condExpKernel μ (⨅ D : Finset I, X.exterior D) ω =
        condExpKernel μ (⨅ D : Finset I, X.exterior D) ω
          ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t) := by
    set C : Set X := (↑) ⁻¹' cylinder (α := fun _ : I => S) s t
    have hC : MeasurableSet C := measurableSet_preimage_cylinder s t
    have hg : Measurable fun η => γ.kernel Λ η C := γ.measurable_kernel_apply Λ hC
    have hgi : Integrable (fun η => (γ.kernel Λ η).real C) μ :=
      (integrable_const (1 : ℝ)).mono' hg.ennreal_toReal.aestronglyMeasurable
        (ae_of_all _ fun η => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
    -- By the tower property, `μ[γ_Λ(C | ·) | 𝓣] = μ[μ[1_C | 𝓕_{Λᶜ}] | 𝓣] = μ[1_C | 𝓣]`.
    have htower : μ[fun η => (γ.kernel Λ η).real C | ⨅ D : Finset I, X.exterior D] =ᵐ[μ]
        μ[C.indicator 1 | ⨅ D : Finset I, X.exterior D] :=
      (condExp_congr_ae ((isGibbs_iff_ae_eq_condExp.1 hμ) Λ C hC)).trans
        (condExp_condExp_of_le (iInf_le _ Λ) (X.exterior_le Λ))
    filter_upwards [condExp_ae_eq_integral_condExpKernel hle hgi, htower,
      condExpKernel_ae_eq_condExp hle hC] with ω h₁ h₂ h₃
    have h : ∫ η, (γ.kernel Λ η).real C ∂condExpKernel μ (⨅ D : Finset I, X.exterior D) ω =
        (condExpKernel μ (⨅ D : Finset I, X.exterior D) ω).real C := by
      rw [← h₁, h₂, h₃]
      rfl
    simp only [measureReal_def] at h
    rw [integral_toReal hg.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)] at h
    refine (ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top _ _)).1 h
    exact ((lintegral_mono fun _ => prob_le_one).trans_lt (by simp)).ne
  filter_upwards [ae_all_iff.2 fun Λ => ae_all_iff.2 fun s => ae_all_iff.2 (key Λ s)] with ω hω
  refine isGibbs_iff_forall_lintegral_eq.2 fun Λ A hA => ?_
  obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
  exact hω Λ s t

open Classical in
/-- The weak limit of the finite-volume Gibbs measures `γ_{Λ n} (· | ω)` where it exists, and `0`
elsewhere. -/
private noncomputable def limitMeasure (γ : Specification X) (Λ : ℕ → Finset I) (ω : X) :
    Measure X :=
  if h : ∃ ν : ProbabilityMeasure X,
      Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν) then
    h.choose
  else 0

private theorem limitMeasure_eq {Λ : ℕ → Finset I} {ω : X} {ν : ProbabilityMeasure X}
    (h : Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν)) :
    limitMeasure γ Λ ω = ν := by
  have hex : ∃ ν : ProbabilityMeasure X,
      Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν) := ⟨ν, h⟩
  unfold limitMeasure
  split_ifs with h'
  · rw [tendsto_nhds_unique h'.choose_spec h]
  · exact absurd hex h'

private theorem isFiniteMeasure_limitMeasure (Λ : ℕ → Finset I) (ω : X) :
    IsFiniteMeasure (limitMeasure γ Λ ω) := by
  unfold limitMeasure
  split <;> infer_instance

/-- The finite-volume Gibbs measures converge weakly exactly when the masses of the cylinder events
prescribing a single pattern converge. -/
private theorem exists_tendsto_iff {Λ : ℕ → Finset I} {ω : X} :
    (∃ ν : ProbabilityMeasure X,
        Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν)) ↔
      ∀ (s : Finset I) (η : s → S), ∃ c, Tendsto
        (fun n => γ.kernel (Λ n) ω ((↑) ⁻¹' cylinder (α := fun _ : I => S) s {η})) atTop (𝓝 c) := by
  refine ⟨fun ⟨ν, hν⟩ s η => ⟨(ν : Measure X) ((↑) ⁻¹' cylinder (α := fun _ : I => S) s {η}), ?_⟩,
    fun h => ?_⟩
  · have hlim := ((continuous_measure_preimage_cylinder s {η}).tendsto ν).comp hν
    simp only [Function.comp_def, Measure.coe_toProbabilityMeasure] at hlim
    exact hlim
  -- A weak cluster point has the limiting masses on cylinder events, so it is the weak limit.
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace
    (map (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop)
  refine ⟨ν, tendsto_of_forall_tendsto_fullShift_cylinder fun s η => ?_⟩
  obtain ⟨c, hc⟩ := h s (s.restrict η)
  have hcl := MapClusterPt.tendsto_comp
    ((continuous_measure_preimage_cylinder s {s.restrict η}).tendsto ν) hν
  simp only [Function.comp_def, Measure.coe_toProbabilityMeasure] at hcl
  have hνc := eq_of_nhds_neBot (ClusterPt.mono hcl hc)
  simp only [SymbolicDynamics.FullShift.cylinder_eq_cylinder_singleton,
    ProbabilityMeasure.coeFn_def, Measure.coe_toProbabilityMeasure]
  rw [hνc]
  exact (ENNReal.tendsto_toNNReal_iff (hνc ▸ measure_ne_top _ _)
    (fun _ => measure_ne_top _ _)).2 hc

/-- On a cylinder event, the weak limit of the finite-volume Gibbs measures is the `limsup` of
their masses where the limit exists, and `0` elsewhere. -/
private theorem limitMeasure_apply_cylinder (Λ : ℕ → Finset I) {A : Set (I → S)}
    (hA : A ∈ measurableCylinders fun _ : I => S) :
    (fun ω => limitMeasure γ Λ ω ((↑) ⁻¹' A)) =
      {ω | ∃ ν : ProbabilityMeasure X,
          Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν)}.indicator
        fun ω => limsup (fun n => γ.kernel (Λ n) ω ((↑) ⁻¹' A)) atTop := by
  funext ω
  by_cases hω : ∃ ν : ProbabilityMeasure X,
      Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν)
  · obtain ⟨ν, hν⟩ := id hω
    obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
    rw [indicator_of_mem hω, limitMeasure_eq hν]
    have hlim := ((continuous_measure_preimage_cylinder s t).tendsto ν).comp hν
    simp only [Function.comp_def, Measure.coe_toProbabilityMeasure] at hlim
    exact hlim.limsup_eq.symm
  · rw [indicator_of_notMem hω]
    unfold limitMeasure
    split_ifs with h'
    · exact absurd h' hω
    · rfl

/-- Along an increasing sequence of volumes tending to `I`, the weak limit of the finite-volume
Gibbs measures, where it exists, is a measurable function of the boundary condition for the tail
σ-algebra. -/
private theorem measurable_limitMeasure {Λ : ℕ → Finset I} (hmono : Monotone Λ)
    (hΛ : Tendsto Λ atTop atTop) :
    Measurable[⨅ D : Finset I, X.exterior D] (limitMeasure γ Λ) := by
  have htail : (⨅ n, X.exterior (Λ n : Set I)) = ⨅ D : Finset I, X.exterior D :=
    (show Antitone fun D : Finset I => X.exterior D from
      fun _ _ h => X.exterior_anti (Finset.coe_subset.2 h)).iInf_comp_tendsto_atTop hΛ
  rw [← htail]
  -- The set where the weak limit exists is the set where the masses of the countably many
  -- cylinder events prescribing a single pattern converge.
  have hE : MeasurableSet[⨅ n, X.exterior (Λ n : Set I)] {ω | ∃ ν : ProbabilityMeasure X,
      Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν)} := by
    simp only [exists_tendsto_iff, ofPred_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun η =>
      measurableSet_exists_tendsto_kernel_apply hmono (measurableSet_preimage_cylinder s {η})
  have := isFiniteMeasure_limitMeasure (γ := γ) Λ
  refine Measurable.measure_of_isPiSystem (mα := ⨅ n, X.exterior (Λ n : Set I))
    Subshift.measurableSpace_eq_generateFrom_measurableCylinders
    (isPiSystem_measurableCylinders.comap _) ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩
    rw [limitMeasure_apply_cylinder Λ hA]
    exact (measurable_limsup_kernel_apply hmono
      (measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA))).indicator hE
  · have h := limitMeasure_apply_cylinder (γ := γ) Λ (univ_mem_measurableCylinders _)
    rw [preimage_univ] at h
    rw [h]
    exact (measurable_limsup_kernel_apply hmono MeasurableSet.univ).indicator hE

/-- For a finite Gibbs measure `μ`, the weak limit of the finite-volume Gibbs measures is, at
`μ`-almost every boundary condition, the conditional law of `μ` given the tail. -/
private theorem IsGibbs.ae_limitMeasure_eq [IsFiniteMeasure μ] (hμ : γ.IsGibbs μ)
    {Λ : ℕ → Finset I} (hmono : Monotone Λ) (hΛ : Tendsto Λ atTop atTop) :
    ∀ᵐ ω ∂μ, limitMeasure γ Λ ω = condExpKernel μ (⨅ D : Finset I, X.exterior D) ω := by
  filter_upwards [hμ.ae_tendsto_kernel_condExpKernel hmono hΛ] with ω hω
  rw [limitMeasure_eq hω, Measure.coe_toProbabilityMeasure]

/-- For a finite Gibbs measure `μ` and a tail event `T`, the weak limit of the finite-volume Gibbs
measures gives `T` mass `1_T(ω)` at `μ`-almost every `ω`. -/
private theorem IsGibbs.ae_limitMeasure_apply_eq_indicator [IsFiniteMeasure μ] (hμ : γ.IsGibbs μ)
    {Λ : ℕ → Finset I} (hmono : Monotone Λ) (hΛ : Tendsto Λ atTop atTop) {T : Set X}
    (hT : MeasurableSet[⨅ D : Finset I, X.exterior D] T) :
    ∀ᵐ ω ∂μ, limitMeasure γ Λ ω T = T.indicator 1 ω := by
  have hle := X.iInf_exterior_le
  have hf : Measurable[⨅ D : Finset I, X.exterior D] (T.indicator (1 : X → ℝ≥0∞)) :=
    Measurable.indicator (m := ⨅ D : Finset I, X.exterior D) measurable_const hT
  filter_upwards [hμ.ae_limitMeasure_eq hmono hΛ,
    Probability.ae_ae_eq_condExpKernel_of_measurable (m := ⨅ D : Finset I, X.exterior D)
      (μ := μ) hle hf] with ω h₁ h₂
  rw [h₁, ← lintegral_indicator_one (hle T hT), lintegral_congr_ae h₂, lintegral_const,
    measure_univ, mul_one]

/-- For a finite Gibbs measure `μ`, the weak limit of the finite-volume Gibbs measures is an
extreme Gibbs probability measure at `μ`-almost every boundary condition. -/
private theorem IsGibbs.ae_limitMeasure_mem_extremePoints [IsFiniteMeasure μ]
    (hμ : γ.IsGibbs μ) {Λ : ℕ → Finset I} (hmono : Monotone Λ) (hΛ : Tendsto Λ atTop atTop) :
    ∀ᵐ ω ∂μ, limitMeasure γ Λ ω ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures := by
  have hle := X.iInf_exterior_le
  have hmeas := measurable_limitMeasure (γ := γ) hmono hΛ
  have heq := hμ.ae_limitMeasure_eq hmono hΛ
  -- `Q η = Q ω` for `μ(· | 𝓣)(ω)`-almost every `η`, because `Q` is tail-measurable.
  have hconst : ∀ᵐ ω ∂μ, ∀ᵐ η ∂condExpKernel μ (⨅ D : Finset I, X.exterior D) ω,
      limitMeasure γ Λ η = limitMeasure γ Λ ω := by
    have hcyl (s : Finset I) (t : Set (s → S)) := Probability.ae_ae_eq_condExpKernel_of_measurable
      hle (μ := μ) (Measure.measurable_coe (measurableSet_preimage_cylinder s t) |>.comp hmeas)
    filter_upwards [heq, Probability.ae_ae_condExpKernel hle heq,
      ae_all_iff.2 fun s => ae_all_iff.2 (hcyl s)] with ω hω₁ hω₂ hω₃
    filter_upwards [hω₂, ae_all_iff.2 fun s => ae_all_iff.2 (hω₃ s)] with η hη₂ hη₃
    have : IsProbabilityMeasure (limitMeasure γ Λ η) := hη₂ ▸ inferInstance
    have : IsProbabilityMeasure (limitMeasure γ Λ ω) := hω₁ ▸ inferInstance
    refine ext_of_generate_finite _ Subshift.measurableSpace_eq_generateFrom_measurableCylinders
      (isPiSystem_measurableCylinders.comap _) (fun B hB => ?_) (by simp)
    obtain ⟨A, hA, rfl⟩ := hB
    obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
    exact hη₃ s t
  filter_upwards [heq, hμ.ae_isGibbs_condExpKernel, hconst] with ω hω₁ hω₂ hω₃
  rw [← hω₁] at hω₂ hω₃
  have : IsProbabilityMeasure (limitMeasure γ Λ ω) := hω₁ ▸ inferInstance
  have hmem : limitMeasure γ Λ ω ∈ γ.gibbsMeasures := mem_gibbsMeasures_iff.2 ⟨this, hω₂⟩
  refine (mem_extremePoints_gibbsMeasures_iff_measure_eq_zero_or_one hmem).2 fun T hT => ?_
  -- Apply the conditional-law property to the Gibbs measure `Q ω` itself.
  have hT' : MeasurableSet[⨅ D : Finset I, X.exterior D] T :=
    MeasurableSpace.measurableSet_iInf.2 hT
  obtain ⟨η, hη₁, hη₂⟩ := (hω₃.and (hω₂.ae_limitMeasure_apply_eq_indicator hmono hΛ hT')).exists
  rw [hη₁] at hη₂
  by_cases hηT : η ∈ T <;> simp [hη₂, hηT]

/-- **The extremal decomposition.** On a subshift over a countable index set and a finite alphabet,
there is one kernel `Q`, measurable for the tail σ-algebra, that decomposes every finite Gibbs
measure `μ`, in particular every Gibbs probability measure, into extreme ones: `Q ω` is an extreme
point of the Gibbs probability measures for `μ`-almost every `ω`, and `μ(B) = ∫ Q ω (B) dμ(ω)` for
every measurable `B`. -/
theorem exists_extremalDecomposition (γ : Specification X) :
    ∃ Q : Kernel[⨅ D : Finset I, X.exterior D] X X,
      ∀ μ : Measure X, IsFiniteMeasure μ → γ.IsGibbs μ →
        (∀ᵐ ω ∂μ, Q ω ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures) ∧
          ∀ B, MeasurableSet B → μ B = ∫⁻ ω, Q ω B ∂μ := by
  obtain ⟨Λ, hmono, hΛ⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset I)
  refine ⟨@Kernel.mk X X (⨅ D : Finset I, X.exterior D) _ (limitMeasure γ Λ)
    (measurable_limitMeasure hmono hΛ), fun μ _ hγμ => ?_⟩
  refine ⟨hγμ.ae_limitMeasure_mem_extremePoints hmono hΛ, fun B hB => ?_⟩
  have hle := X.iInf_exterior_le
  have h := congrArg (fun ν : Measure X => ν B) (condExpKernel_comp_trim (μ := μ) hle)
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_trim hle (Kernel.measurable_coe _ hB)] at h
  rw [← h]
  exact lintegral_congr_ae ((hγμ.ae_limitMeasure_eq hmono hΛ).mono fun ω hω => by
    simp only [Kernel.coe_mk, hω])

/-- **Almost every conditional law given the tail is extreme.** For a finite Gibbs measure `μ` on
a subshift over a countable index set and a finite alphabet, the regular conditional law of
`μ` given the tail σ-algebra is an extreme point of the Gibbs probability measures at `μ`-almost
every configuration. -/
theorem IsGibbs.ae_mem_extremePoints_condExpKernel [IsFiniteMeasure μ] (hμ : γ.IsGibbs μ) :
    ∀ᵐ ω ∂μ, condExpKernel μ (⨅ D : Finset I, X.exterior D) ω ∈
      extremePoints ℝ≥0∞ γ.gibbsMeasures := by
  obtain ⟨Λ, hmono, hΛ⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset I)
  filter_upwards [hμ.ae_limitMeasure_eq hmono hΛ,
    hμ.ae_limitMeasure_mem_extremePoints hmono hΛ] with ω h₁ h₂
  rwa [← h₁]

end TauCeti.Specification
