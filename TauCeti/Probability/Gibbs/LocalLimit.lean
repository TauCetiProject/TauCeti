/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
public import TauCeti.Probability.Gibbs.Closed
import TauCeti.MeasureTheory.Integral.Bochner.SetwiseConvergence

/-!
# Local limits of resampled measures are Gibbs

Let `γ` be a specification on the full shift of configurations `I → S`, over an arbitrary
measurable spin space `S`. The Gibbs set `γ.gibbsSet` is a subset of the probability measures,
which carry the topology of local convergence `TauCeti.localConvergence`.

The main result is Georgii's Theorem (4.17): for a uniformly quasilocal specification, a local
limit of measures resampled in growing finite volumes is Gibbs. If measures `ν i`, not
necessarily finite, are resampled by the kernels `γ_{Λ i}` of finite volumes `Λ i` tending to `I`
along a nontrivial filter, and the masses of all cylinder events under `ν i γ_{Λ i}` converge to
those under a finite measure `μ`, then `μ` is Gibbs. The proof passes to the limit in the
consistency equation `ν_i γ_{Λ_i} γ_Λ (C) = ν_i γ_{Λ_i} (C)` for `Λ ⊆ Λ_i` and a cylinder event
`C`: the integrand `γ_Λ (C | ·)` is uniformly approximated by functions of finitely many spins,
whose integrals converge.

## Main statements

* `TauCeti.IsQuasilocalFun.tendsto_integral`: integrals of a bounded measurable quasilocal
  function converge along measures whose masses of cylinder events converge to those of a finite
  measure.
* `TauCeti.Specification.isGibbs_of_tendsto_toReal_bind_sub`: for a uniformly quasilocal
  specification, a local limit of measures that are asymptotically invariant under every kernel
  `γ_Λ` on cylinder events is Gibbs; `TauCeti.Specification.isGibbs_of_tendsto` is the case of
  measures each of which is eventually invariant.
* `TauCeti.Specification.isGibbs_of_tendsto_bind`: a local limit of measures `ν i γ_{Λ i}`,
  with `Λ i` tending to `I`, is Gibbs (Georgii, Theorem (4.17)).
* `TauCeti.Specification.isGibbs_of_mapClusterPt_bind`: for probability measures `ν i`, every
  cluster point of the resampled measures `ν i γ_{Λ i}` for local convergence is Gibbs. Its
  weak-topology counterpart `TauCeti.Specification.isGibbs_of_mapClusterPt` holds on any subshift
  with countable `I` over a countable discrete spin space, under the weaker hypothesis that `γ` is
  quasilocal, but only for the finite-volume Gibbs measures `γ_{Λ i}(· | ω)` with one fixed
  boundary condition `ω`.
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
  classical
  have huniv := h univ (univ_mem_measurableCylinders _)
  simp only [preimage_univ] at huniv
  refine tendsto_integral_of_forall_exists_dist_le huniv fun δ hδ ↦ ?_
  -- `f` is within `δ` of the function of the spins in `Δ` that freezes the others to `ζ`.
  obtain ⟨Δ, hfg⟩ := hf.exists_abs_sub_updateFinset_le ζ hδ
  have hg : Measurable (f ∘ Function.updateFinset ζ Δ) := hfm.comp measurable_updateFinset
  exact ⟨fun ω ↦ (f ∘ Function.updateFinset ζ Δ) (Δ.restrict ω.val),
    hg.comp ((Finset.measurable_restrict Δ).comp measurable_subtypeVal), fun ω ↦ hfg ω.val,
    tendsto_integral_of_forall_tendsto_cylinder h hg fun _ ↦ hC _⟩

namespace Specification

variable {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-! ### Local limits on the full shift -/

variable {γ : Specification (⊤ : Subshift Γ I S)}

/-- **Local limits of asymptotically invariant measures are Gibbs.** Let `γ` be a uniformly
quasilocal specification on the full shift, and let measures `μs i` be such that, for every
finite `Λ` and every measurable cylinder event `C`, the real masses `(μs i γ_Λ)(C)` and
`(μs i)(C)` (in `ENNReal.toReal`, so `0` where infinite) differ by a quantity tending to `0` along
a nontrivial filter. If the masses of all measurable cylinder events under `μs i` converge to
those under a finite measure `μ`, then `μ` is Gibbs. -/
theorem isGibbs_of_tendsto_toReal_bind_sub (hγ : γ.IsUniformlyQuasilocal) {ι : Type*}
    {l : Filter ι} [l.NeBot] {μs : ι → Measure (⊤ : Subshift Γ I S)}
    {μ : Measure (⊤ : Subshift Γ I S)} [IsFiniteMeasure μ]
    (hμs : ∀ (Λ : Finset I), ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ ((μs i).bind (γ.kernel Λ) ((↑) ⁻¹' A)).toReal -
        (μs i ((↑) ⁻¹' A)).toReal) l (𝓝 0))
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
  -- the integral of `f` is the real part of `∫⁻ γ_Λ (C | ·)`
  have hreal (ν : Measure (⊤ : Subshift Γ I S)) :
      ∫ ω, f ω.val ∂ν =
        (∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t) ∂ν).toReal :=
    γ.integral_kernel_real Λ hC ν
  have hlim := (isUniformlyQuasilocal_iff.1 hγ Λ s t ht).tendsto_integral hfm hfC h
  have hlim' : Tendsto (fun i ↦ ∫ ω, f ω.val ∂μs i) l
      (𝓝 (μ ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t)).toReal) := by
    have hsum := ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (h _ (cylinder_mem_measurableCylinders s t ht))).add
        (hμs Λ _ (cylinder_mem_measurableCylinders s t ht))
    rw [add_zero] at hsum
    refine hsum.congr fun i ↦ ?_
    rw [Function.comp_apply, hreal, ← Measure.bind_apply hC (γ.measurable_kernel Λ).aemeasurable,
      add_sub_cancel]
  rw [← ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top μ _), ← hreal]
  · exact tendsto_nhds_unique hlim hlim'
  · exact ne_top_of_le_ne_top (measure_ne_top μ univ)
      ((lintegral_mono fun _ ↦ prob_le_one).trans_eq lintegral_one)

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
    γ.IsGibbs μ :=
  isGibbs_of_tendsto_toReal_bind_sub hγ (fun Λ _ _ ↦ tendsto_const_nhds.congr' <|
    (hμs Λ).mono fun i hi ↦ by simp only [hi, sub_self]) h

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

/-- **Cluster points of resampled measures are Gibbs** (Georgii, Theorem (4.17)). Let `γ` be a
uniformly quasilocal specification on the full shift, `ν i` probability measures and `Λ i` finite
volumes tending to `I` along a filter. Every cluster point, for local convergence, of the
resampled measures `ν_i γ_{Λ_i}` is Gibbs. -/
theorem isGibbs_of_mapClusterPt_bind (hγ : γ.IsUniformlyQuasilocal) {ι : Type*} {l : Filter ι}
    {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop) (ν : ι → Measure (⊤ : Subshift Γ I S))
    [∀ i, IsProbabilityMeasure (ν i)] {μ : ProbabilityMeasure (⊤ : Subshift Γ I S)}
    (hμ : @MapClusterPt _ (localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))) _ μ l
      fun i ↦ ((ν i).bind (γ.kernel (Λ i))).toProbabilityMeasure) :
    γ.IsGibbs (μ : Measure (⊤ : Subshift Γ I S)) := by
  let _ := localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))
  -- Along an ultrafilter finer than `l`, the resampled measures converge locally to `μ`.
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hμ
  refine isGibbs_of_tendsto_bind γ hγ (hΛ.mono_left hUl) ν μ fun A hA ↦ ?_
  have := ENNReal.tendsto_coe.2 (tendsto_localConvergence_iff.1 hU A hA)
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    Measure.coe_toProbabilityMeasure] at this
  -- `tendsto_localConvergence_iff` restricts `A` along `Subtype.val` on `↥(↑⊤ : Set (I → S))`,
  -- whose predicate unfolds to the subshift's `· ∈ ⊤`; the two sides agree up to defeq.
  exact this

/-- For a uniformly quasilocal specification on the full shift, the Gibbs set is closed for the
topology of local convergence. -/
theorem isClosed_gibbsSet (hγ : γ.IsUniformlyQuasilocal) :
    IsClosed[localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))] γ.gibbsSet := by
  refine @isClosed_iff_clusterPt _ (localConvergence _) _ |>.2 fun μ hμ ↦ ?_
  -- Along the trace on the Gibbs set of the local neighbourhoods of `μ`, every measure is Gibbs.
  let L := @nhds _ (localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))) μ
  have : (L ⊓ 𝓟 γ.gibbsSet).NeBot := @ClusterPt.neBot _ (localConvergence _) _ _ hμ
  refine mem_gibbsSet_iff.2 <| isGibbs_of_tendsto hγ
    (μs := ((↑) : ProbabilityMeasure _ → Measure _)) (l := L ⊓ 𝓟 γ.gibbsSet)
    (fun Λ ↦ Filter.mem_of_superset (Filter.mem_inf_of_right (mem_principal_self _))
      fun ν hν ↦ (mem_gibbsSet_iff.1 hν).bind_kernel Λ) fun A hA ↦ ?_
  have := (tendsto_localConvergence_iff.1 (@tendsto_id _ L) A hA).mono_left
    (inf_le_left (b := 𝓟 γ.gibbsSet))
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.tendsto_coe.2 this

end Specification

end TauCeti
