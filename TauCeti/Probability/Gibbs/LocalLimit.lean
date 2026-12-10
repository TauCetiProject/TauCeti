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

Let `γ` be a specification on the full shift of configurations `I → S`, over an arbitrary
measurable spin space `S`. The *Gibbs set* `γ.gibbsSet` is the set of Gibbs probability measures
of `γ`, a set of `MeasureTheory.ProbabilityMeasure`s, on which the topology of local convergence
`TauCeti.localConvergence` lives.

The main result is Georgii's Theorem (4.17): for a uniformly quasilocal specification, a local
limit of measures resampled in growing finite volumes is Gibbs. If finite measures `ν i` are
resampled by the kernels `γ_{Λ i}` of finite volumes `Λ i` tending to `I` along a nontrivial
filter, and the masses of all cylinder events under `ν i γ_{Λ i}` converge to those under a
finite measure `μ`, then `μ` is Gibbs. The proof passes to the limit in the consistency equation
`ν_i γ_{Λ_i} γ_Λ (C) = ν_i γ_{Λ_i} (C)` for `Λ ⊆ Λ_i` and a cylinder event `C`: the integrand
`γ_Λ (C | ·)` is uniformly approximated by functions of finitely many spins, whose integrals
converge.

## Main statements

* `TauCeti.IsQuasilocalFun.exists_measurable_abs_sub_le`: a quasilocal function is uniformly
  approximated by its composition with a measurable extension of finitely many spins.
* `TauCeti.IsQuasilocalFun.tendsto_integral`: integrals of a bounded measurable quasilocal
  function converge along measures whose masses of cylinder events converge to those of a finite
  measure.
* `TauCeti.Specification.isGibbs_of_tendsto`: for a uniformly quasilocal specification, a local
  limit of measures each of which is eventually invariant under every kernel `γ_Λ` is Gibbs.
* `TauCeti.Specification.isGibbs_of_tendsto_bind`: a local limit of measures `ν i γ_{Λ i}`,
  with `Λ i` tending to `I`, is Gibbs (Georgii, Theorem (4.17)).
* `TauCeti.Specification.gibbsSet`, with `TauCeti.Specification.mem_gibbsSet_iff` and
  `TauCeti.Specification.preimage_gibbsMeasures`: the Gibbs probability measures.
* `TauCeti.Specification.isClosed_gibbsSet`: for a uniformly quasilocal specification the Gibbs
  set is closed for local convergence.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter Studies in
  Mathematics 9, de Gruyter (2011), Theorem (4.17), p. 67.

The approximation of a quasilocal function by local ones and the passage to the limit in the
integrals are adapted from B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>),
`MSSS/Lattice/Gibbs/Existence.lean` (`TendstoLocally.tendsto_integral_of_oscillation`), rewritten
for the specifications and the cylinder events of Tau Ceti.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti

variable {I S : Type*} [MeasurableSpace S]

/-- **Local approximation of a quasilocal function.** A quasilocal function `f` is uniformly
within `δ > 0` of `f ∘ e ∘ restrict_Δ` for a finite set `Δ` and a measurable extension
`e` of configurations on `Δ`: freeze the spins off `Δ` to a fixed configuration `ζ`. -/
theorem IsQuasilocalFun.exists_measurable_abs_sub_le {f : (I → S) → ℝ} (hf : IsQuasilocalFun f)
    (ζ : I → S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Δ : Finset I) (e : (Δ → S) → I → S), Measurable e ∧
      ∀ ω : I → S, |f ω - f (e (Δ.restrict ω))| ≤ δ := by
  classical
  obtain ⟨Δ, hΔ⟩ := isQuasilocalFun_iff.1 hf δ hδ
  refine ⟨Δ, fun x i ↦ if hi : i ∈ Δ then x ⟨i, hi⟩ else ζ i, measurable_pi_iff.2 fun i ↦ ?_,
    fun ω ↦ hΔ _ _ fun i hi ↦ by simp only [Finset.restrict, hi, dite_true]⟩
  by_cases hi : i ∈ Δ
  · simp only [hi, dite_true]
    exact measurable_pi_apply _
  · simp only [hi, dite_false]
    exact measurable_const

/-- **Integrals of quasilocal functions converge along local limits.** Let `f` be a bounded
measurable quasilocal function of the configurations `I → S`. If the masses of all measurable
cylinder events under measures `μs i` on a set `X` of configurations converge to those under a
finite measure `μ` along a filter, then `∫ f dμs i` converges to `∫ f dμ`. -/
theorem IsQuasilocalFun.tendsto_integral {f : (I → S) → ℝ} (hf : IsQuasilocalFun f)
    (hfm : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) {X : Set (I → S)} {ι : Type*}
    {l : Filter ι} {μs : ι → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ μs i ((↑) ⁻¹' A)) l (𝓝 (μ ((↑) ⁻¹' A)))) :
    Tendsto (fun i ↦ ∫ ω, f ω.val ∂μs i) l (𝓝 (∫ ω, f ω.val ∂μ)) := by
  rcases isEmpty_or_nonempty (I → S) with hI | ⟨⟨ζ⟩⟩
  · simp only [integral_of_isEmpty, tendsto_const_nhds]
  have huniv := h univ (univ_mem_measurableCylinders _)
  simp only [preimage_univ] at huniv
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set M := μ.real univ + 1
  have hM : 0 < M := by positivity
  -- `f` is within `δ` of the function `g` of the spins in `Δ`, frozen to `ζ` off `Δ`.
  set δ := ε / (3 * M)
  obtain ⟨Δ, e, he, hfg⟩ := hf.exists_measurable_abs_sub_le ζ (by positivity : 0 < δ)
  set g : (Δ → S) → ℝ := f ∘ e
  have hg : Measurable g := hfm.comp he
  have hmeas : Measurable fun ω : X ↦ f ω.val := hfm.comp measurable_subtypeVal
  have hmeas' : Measurable fun ω : X ↦ g (Δ.restrict ω.val) :=
    hg.comp ((Finset.measurable_restrict Δ).comp measurable_subtypeVal)
  -- Against a finite measure `ν`, the two integrals differ by at most `δ ν(X)`.
  have hclose (ν : Measure X) [IsFiniteMeasure ν] :
      dist (∫ ω, f ω.val ∂ν) (∫ ω, g (Δ.restrict ω.val) ∂ν) ≤ δ * ν.real univ := by
    rw [dist_eq_norm, ← integral_sub (.of_bound hmeas.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hC _)) (.of_bound hmeas'.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hC _))]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ hfg ω.val)
  have hlim := tendsto_integral_of_forall_tendsto_cylinder h hg fun x ↦ hC _
  have hmass : ∀ᶠ i in l, μs i univ < ENNReal.ofReal M :=
    huniv.eventually (gt_mem_nhds (by
      rw [← ofReal_measureReal (measure_ne_top μ univ)]
      exact ENNReal.ofReal_lt_ofReal_iff hM |>.2 (lt_add_one _)))
  filter_upwards [hmass, Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity)] with i hi hig
  have : IsFiniteMeasure (μs i) := ⟨hi.trans ENNReal.ofReal_lt_top⟩
  have hiM : (μs i).real univ ≤ M := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hM.le hi.le
  have h1 := hclose (μs i)
  have h2 := hclose μ
  have hδ : δ * M = ε / 3 := by
    simp only [δ]
    field_simp
  calc dist (∫ ω, f ω.val ∂μs i) (∫ ω, f ω.val ∂μ)
      ≤ dist (∫ ω, f ω.val ∂μs i) (∫ ω, g (Δ.restrict ω.val) ∂μs i) +
        dist (∫ ω, g (Δ.restrict ω.val) ∂μs i) (∫ ω, g (Δ.restrict ω.val) ∂μ) +
        dist (∫ ω, g (Δ.restrict ω.val) ∂μ) (∫ ω, f ω.val ∂μ) := dist_triangle4 _ _ _ _
    _ < δ * M + ε / 3 + δ * M := by
      rw [dist_comm (∫ ω, g (Δ.restrict ω.val) ∂μ)]
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt
        (h1.trans (mul_le_mul_of_nonneg_left hiM (by positivity))) hig)
        (h2.trans (mul_le_mul_of_nonneg_left (by simp [M]) (by positivity)))
    _ = ε := by rw [hδ]; ring

namespace Specification

variable {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-! ### The Gibbs set -/

section GibbsSet

variable {X : Subshift Γ I S} (γ : Specification X)

/-- The *Gibbs set* of a specification `γ`: the probability measures that are Gibbs for `γ`. -/
def gibbsSet : Set (ProbabilityMeasure X) :=
  {μ | γ.IsGibbs (μ : Measure X)}

variable {γ}

@[simp]
theorem mem_gibbsSet_iff {μ : ProbabilityMeasure X} :
    μ ∈ γ.gibbsSet ↔ γ.IsGibbs (μ : Measure X) :=
  Iff.rfl

variable (γ) in
/-- The Gibbs set consists of the probability measures whose underlying measures are the Gibbs
probability measures `γ.gibbsMeasures`. -/
theorem preimage_gibbsMeasures :
    ((↑) : ProbabilityMeasure X → Measure X) ⁻¹' γ.gibbsMeasures = γ.gibbsSet := by
  ext μ
  simp only [mem_preimage, mem_gibbsMeasures_iff, mem_gibbsSet_iff, and_iff_right_iff_imp]
  exact fun _ ↦ inferInstance

end GibbsSet

/-! ### Local limits on the full shift -/

variable {γ : Specification (⊤ : Subshift Γ I S)}

/-- **Local limits of eventually invariant measures are Gibbs.** Let `γ` be a uniformly
quasilocal specification on the full shift, and let measures `μs i` be such that, for every
finite `Λ`, eventually along a nontrivial filter `μs i γ_Λ = μs i`. If the masses of all
measurable cylinder events under `μs i` converge to those under a finite measure `μ`, then `μ` is
Gibbs. -/
theorem isGibbs_of_tendsto (hγ : γ.IsUniformlyQuasilocal) {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure (⊤ : Subshift Γ I S)} {μ : Measure (⊤ : Subshift Γ I S)}
    [IsFiniteMeasure μ] (hμs : ∀ Λ : Finset I, ∀ᶠ i in l, (μs i).bind (γ.kernel Λ) = μs i)
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ μs i ((↑) ⁻¹' A)) l (𝓝 (μ ((↑) ⁻¹' A)))) :
    γ.IsGibbs μ := by
  refine isGibbs_iff_forall_lintegral_eq.2 fun Λ A hA ↦ ?_
  obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  have hC : MeasurableSet ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t : Set (⊤ : Subshift Γ I S)) :=
    measurable_subtypeVal (MeasurableSet.cylinder s ht)
  -- The real mass `f ω = γ_Λ (C | ω)` is a bounded measurable quasilocal function.
  set f : (I → S) → ℝ := fun ω ↦
    (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t)).toReal
  have hfm : Measurable f :=
    ((γ.measurable_kernel_apply Λ hC).comp (measurable_id.subtype_mk)).ennreal_toReal
  have hfC (ω : I → S) : |f ω| ≤ 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  -- For a finite measure `ν`, the integral of `f` is the real part of `∫⁻ γ_Λ (C | ·) dν`.
  have hreal (ν : Measure (⊤ : Subshift Γ I S)) :
      ∫ ω, f ω.val ∂ν =
        (∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t) ∂ν).toReal :=
    integral_toReal (γ.measurable_kernel_apply Λ hC).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)
  have hlim := (isUniformlyQuasilocal_iff.1 hγ Λ s t ht).tendsto_integral hfm hfC h
  have hlim' : Tendsto (fun i ↦ ∫ ω, f ω.val ∂μs i) l
      (𝓝 (μ ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t)).toReal) := by
    refine ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (h _ (cylinder_mem_measurableCylinders s t ht))).congr' ?_
    filter_upwards [hμs Λ] with i hi
    rw [Function.comp_apply, hreal, ← Measure.bind_apply hC
      (γ.measurable_kernel Λ).aemeasurable, hi]
  rw [← ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top μ _), ← hreal]
  · exact tendsto_nhds_unique hlim hlim'
  · exact ne_top_of_le_ne_top (measure_ne_top μ univ)
      ((lintegral_mono fun _ ↦ prob_le_one).trans_eq lintegral_one)

/-- **Local limits are Gibbs** (Georgii, Theorem (4.17)). Let `γ` be a uniformly quasilocal
specification on the full shift, let finite volumes `Λ i` tend to `I` along a nontrivial filter,
and let `ν i` be measures. If the masses of all measurable cylinder events under the resampled
measures `ν i γ_{Λ i}` converge to those under a finite measure `μ`, then `μ` is Gibbs. -/
theorem isGibbs_of_tendsto_bind (γ : Specification (⊤ : Subshift Γ I S))
    (hq : γ.IsUniformlyQuasilocal) {ι : Type*} {l : Filter ι}
    [l.NeBot] {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop)
    (ν : ι → Measure (⊤ : Subshift Γ I S)) (μ : Measure (⊤ : Subshift Γ I S))
    [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ (ν i).bind (γ.kernel (Λ i)) ((↑) ⁻¹' A)) l (𝓝 (μ ((↑) ⁻¹' A)))) :
    γ.IsGibbs μ :=
  -- Once `Δ ⊆ Λ i`, consistency gives `ν_i γ_{Λ_i} γ_Δ = ν_i γ_{Λ_i}`.
  isGibbs_of_tendsto hq (fun Δ ↦ (hΛ.eventually (eventually_ge_atTop Δ)).mono fun _ hi ↦
    γ.bind_bind_kernel_of_subset hi _) h

/-- For a uniformly quasilocal specification on the full shift, the Gibbs set is closed for the
topology of local convergence. -/
theorem isClosed_gibbsSet (hγ : γ.IsUniformlyQuasilocal) :
    IsClosed[localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))] γ.gibbsSet := by
  refine @isClosed_iff_clusterPt _ (localConvergence _) _ |>.2 fun μ hμ ↦ ?_
  -- Along the trace on the Gibbs set of the local neighbourhoods of `μ`, every measure is Gibbs.
  let L := @nhds _ (localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))) μ
  have : (L ⊓ 𝓟 γ.gibbsSet).NeBot := hμ
  refine isGibbs_of_tendsto hγ (μs := ((↑) : ProbabilityMeasure _ → Measure _))
    (l := L ⊓ 𝓟 γ.gibbsSet)
    (fun Λ ↦ Filter.mem_of_superset (Filter.mem_inf_of_right (mem_principal_self _))
      fun ν hν ↦ (mem_gibbsSet_iff.1 hν).bind_kernel Λ) fun A hA ↦ ?_
  have := (tendsto_localConvergence_iff.1 (@tendsto_id _ L) A hA).mono_left
    (inf_le_left (b := 𝓟 γ.gibbsSet))
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.tendsto_coe.2 this

end Specification

end TauCeti
