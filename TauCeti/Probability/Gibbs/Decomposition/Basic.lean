/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Convergence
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
  regular conditional law `μ(· | 𝓣)(ω)` is Gibbs for `μ`-almost every `ω`. This holds more
  generally for a countable discrete alphabet.
* `TauCeti.Specification.exists_extremalDecomposition`: there is a kernel `Q`, measurable for the
  tail σ-algebra, such that for every Gibbs probability measure `μ`, the measure `Q ω` is an extreme
  point of the Gibbs probability measures `𝒢(γ)` for `μ`-almost every `ω`, and
  `μ(B) = ∫ Q ω (B) dμ(ω)` for every measurable `B`. Under an extreme Gibbs measure `ν`,
  the kernel equals `ν` almost surely; thus it can recover the mixing law from a mixture.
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

/-- Along an increasing sequence of volumes, `γ_{Λ (n + k)} (A | ·)` is measurable for
`𝓕_{Λ_kᶜ}`. -/
private theorem measurable_kernel_apply_shift {Λ : ℕ → Finset I} (hmono : Monotone Λ)
    {A : Set X} (hA : MeasurableSet A) (n k : ℕ) :
    Measurable[X.exterior (Λ k : Set I)] fun ω => γ.kernel (Λ (n + k)) ω A :=
  ((γ.kernel (Λ (n + k))).measurable_coe hA).mono
    (X.exterior_anti (Finset.coe_subset.2 (hmono (Nat.le_add_left k n)))) le_rfl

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
    exact Measurable.limsup (mδ := X.exterior (Λ k : Set I))
      (fun n => measurable_kernel_apply_shift hmono hA n k) hT

/-- Along an increasing sequence of volumes, the set where the masses `γ_{Λ n} (A | ω)` converge
is measurable for the intersection of the exterior σ-algebras. -/
private theorem measurableSet_exists_tendsto_kernel_apply {Λ : ℕ → Finset I}
    (hmono : Monotone Λ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet[⨅ n, X.exterior (Λ n : Set I)]
      {ω | ∃ c, Tendsto (fun n => γ.kernel (Λ n) ω A) atTop (𝓝 c)} :=
  MeasurableSpace.measurableSet_iInf.2 fun k => by
    simp_rw [← tendsto_add_atTop_iff_nat (f := fun n => γ.kernel (Λ n) _ A) k]
    -- Equip `X` with the σ-algebra `𝓕_{Λ_kᶜ}`, for which the shifted masses are measurable.
    let := X.exterior (Λ k : Set I)
    exact measurableSet_exists_tendsto fun n => measurable_kernel_apply_shift hmono hA n k

/-- **The conditional laws given the tail are Gibbs.** For a finite Gibbs measure `μ` on a subshift
over a countable index set and a countable discrete alphabet, the regular conditional law of `μ`
given the tail σ-algebra is a Gibbs measure at `μ`-almost every configuration. -/
theorem IsGibbs.ae_isGibbs_condExpKernel [IsFiniteMeasure μ]
    [Countable I] [Countable S] [DiscreteTopology S] [DiscreteMeasurableSpace S]
    (hμ : γ.IsGibbs μ) :
    ∀ᵐ ω ∂μ, γ.IsGibbs (condExpKernel μ (⨅ D : Finset I, X.exterior D) ω) := by
  have hle := X.iInf_exterior_le
  -- The conditional law satisfies each of the countably many DLR equations on the cylinder events
  -- prescribing a single pattern.
  have key (Λ s : Finset I) (η : s → S) : ∀ᵐ ω ∂μ,
      ∫⁻ ζ, γ.kernel Λ ζ ((↑) ⁻¹' cylinder (α := fun _ : I => S) s {η})
          ∂condExpKernel μ (⨅ D : Finset I, X.exterior D) ω =
        condExpKernel μ (⨅ D : Finset I, X.exterior D) ω
          ((↑) ⁻¹' cylinder (α := fun _ : I => S) s {η}) := by
    set C : Set X := (↑) ⁻¹' cylinder (α := fun _ : I => S) s {η}
    have hC : MeasurableSet C := measurableSet_preimage_cylinder s {η}
    have hg : Measurable fun ζ => γ.kernel Λ ζ C := γ.measurable_kernel_apply Λ hC
    have hgi : Integrable (fun ζ => (γ.kernel Λ ζ).real C) μ :=
      (integrable_const (1 : ℝ)).mono' hg.ennreal_toReal.aestronglyMeasurable
        (ae_of_all _ fun ζ => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
    -- By the tower property, `μ[γ_Λ(C | ·) | 𝓣] = μ[μ[1_C | 𝓕_{Λᶜ}] | 𝓣] = μ[1_C | 𝓣]`.
    have htower : μ[fun ζ => (γ.kernel Λ ζ).real C | ⨅ D : Finset I, X.exterior D] =ᵐ[μ]
        μ⟦C | ⨅ D : Finset I, X.exterior D⟧ :=
      (condExp_congr_ae ((isGibbs_iff_ae_eq_condExp.1 hμ) Λ C hC)).trans
        (condExp_condExp_of_le (iInf_le _ Λ) (X.exterior_le Λ))
    filter_upwards [condExp_ae_eq_integral_condExpKernel hle hgi, htower,
      condExpKernel_ae_eq_condExp hle hC] with ω h₁ h₂ h₃
    have h : ∫ ζ, (γ.kernel Λ ζ).real C ∂condExpKernel μ (⨅ D : Finset I, X.exterior D) ω =
        (condExpKernel μ (⨅ D : Finset I, X.exterior D) ω).real C := by
      rw [← h₁, h₂, h₃]
    simp only [measureReal_def] at h
    rw [integral_toReal hg.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)] at h
    refine (ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top _ _)).1 h
    exact ((lintegral_mono fun _ => prob_le_one).trans_lt (by simp)).ne
  filter_upwards [ae_all_iff.2 fun Λ => ae_all_iff.2 fun s => ae_all_iff.2 (key Λ s)] with ω hω
  set ν := condExpKernel μ (⨅ D : Finset I, X.exterior D) ω
  refine isGibbs_iff_forall_lintegral_eq.2 fun Λ A hA => ?_
  obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
  -- A cylinder event is the countable disjoint union of its single-pattern cylinder events.
  have hU : ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t : Set X) =
      ⋃ η ∈ t, (↑) ⁻¹' cylinder (α := fun _ : I => S) s {η} := by
    ext
    simp
  have hd : t.PairwiseDisjoint fun η => ((↑) ⁻¹' cylinder (α := fun _ : I => S) s {η} : Set X) :=
    fun η₁ _ η₂ _ hne => disjoint_left.2 fun ζ h₁ h₂ => hne (by simp_all)
  have hm (η : s → S) (_ : η ∈ t) :
      MeasurableSet ((↑) ⁻¹' cylinder (α := fun _ : I => S) s {η} : Set X) :=
    measurableSet_preimage_cylinder s {η}
  have hbind {B : Set X} (hB : MeasurableSet B) : ∫⁻ ζ, γ.kernel Λ ζ B ∂ν = ν.bind (γ.kernel Λ) B :=
    (Measure.bind_apply hB (γ.measurable_kernel Λ).aemeasurable).symm
  have hcyl : ν.bind (γ.kernel Λ) ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t) =
      ν ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t) := by
    rw [hU, measure_biUnion t.to_countable hd hm, measure_biUnion t.to_countable hd hm]
    exact tsum_congr fun η => (hbind (hm η η.property)).symm.trans (hω Λ s η)
  exact (hbind (measurableSet_preimage_cylinder s t)).trans hcyl

variable [Countable I] [Finite S] [DiscreteTopology S] [DiscreteMeasurableSpace S]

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
    have : CompactSpace (ProbabilityMeasure (X : Set (I → S))) :=
      inferInstanceAs (CompactSpace (ProbabilityMeasure X))
    have h : {ω | ∃ ν : ProbabilityMeasure X,
        Tendsto (fun n => (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop (𝓝 ν)} =
        ⋂ (s : Finset I) (η : s → S), {ω | ∃ c, Tendsto
          (fun n => γ.kernel (Λ n) ω ((↑) ⁻¹' cylinder (α := fun _ : I => S) s {η})) atTop
            (𝓝 c)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      exact exists_tendsto_iff_forall_exists_tendsto_cylinder (X := (X : Set (I → S)))
    rw [h]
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
  filter_upwards [hμ.ae_limitMeasure_eq hmono hΛ,
    Probability.ae_condExpKernel_apply_eq_indicator (μ := μ) X.iInf_exterior_le hT] with ω h₁ h₂
  rw [h₁, h₂]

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
every measurable `B`. Under each extreme Gibbs measure `ν`, the kernel equals `ν` almost
surely. -/
theorem exists_extremalDecomposition (γ : Specification X) :
    ∃ Q : Kernel[⨅ D : Finset I, X.exterior D] X X,
      (∀ μ : Measure X, IsFiniteMeasure μ → γ.IsGibbs μ →
        (∀ᵐ ω ∂μ, Q ω ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures) ∧
          ∀ B, MeasurableSet B → μ B = ∫⁻ ω, Q ω B ∂μ) ∧
      ∀ ν ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures, ∀ᵐ ω ∂ν, Q ω = ν := by
  obtain ⟨Λ, hmono, hΛ⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset I)
  refine ⟨@Kernel.mk X X (⨅ D : Finset I, X.exterior D) _ (limitMeasure γ Λ)
    (measurable_limitMeasure hmono hΛ), ?_, ?_⟩
  · intro μ _ hγμ
    refine ⟨by simpa only [Kernel.coe_mk] using hγμ.ae_limitMeasure_mem_extremePoints hmono hΛ,
      fun B hB => ?_⟩
    rw [Probability.measure_eq_lintegral_condExpKernel X.iInf_exterior_le hB]
    exact lintegral_congr_ae ((hγμ.ae_limitMeasure_eq hmono hΛ).mono fun ω hω => by
      simp only [Kernel.coe_mk, hω])
  · intro ν hν
    obtain ⟨_, hγν⟩ := mem_gibbsMeasures_iff.1 hν.1
    have htriv := (mem_extremePoints_gibbsMeasures_iff_measure_eq_zero_or_one hν.1).1 hν
    filter_upwards [hγν.ae_limitMeasure_eq hmono hΛ,
      Probability.ae_condExpKernel_eq_of_forall_zero_or_one X.iInf_exterior_le
        (fun B hB => htriv B (MeasurableSpace.measurableSet_iInf.1 hB))] with ω h₁ h₂
    simpa only [Kernel.coe_mk] using h₁.trans h₂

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
