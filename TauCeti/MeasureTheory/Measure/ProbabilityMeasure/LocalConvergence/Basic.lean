/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Data.Finset.Pi
import TauCeti.MeasureTheory.Integral.Bochner.SetwiseConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cylinder

/-!
# The topology of local convergence

Let `X` be a set of configurations `I → E`, where the spin space `E` is an arbitrary measurable
space, and give `X` the trace of the product σ-algebra. The *topology of local convergence* on the
probability measures on `X` (`TauCeti.localConvergence X`) is the coarsest topology for which the
mass `μ (X ∩ C)` of every measurable cylinder event `C` is a continuous function of `μ`. So a
family of probability measures converges locally exactly when the masses of all cylinder events
converge (`TauCeti.tendsto_localConvergence_iff`). It is the topology in which infinite-volume
Gibbs measures are obtained as limits of finite-volume ones. It is not an instance: when `E` is
topological, `ProbabilityMeasure X` already carries the weak topology, from which local
convergence differs in general (`TauCeti.localConvergence_real_ne`). So statements use it through
`Continuous[_, _]`, `@nhds` or `@IsCompact`.

* The topology of local convergence is Hausdorff (`TauCeti.t2Space_localConvergence`), because a
  probability measure on `X` is determined by its masses of cylinder events.
* The integral `μ ↦ ∫ f dμ` of a bounded measurable function `f` of finitely many spins is
  continuous for local convergence (`TauCeti.continuous_integral_localConvergence`); more
  generally, such integrals converge along every family of measures, finite or not, whose masses
  of cylinder events converge to those of a finite measure
  (`TauCeti.tendsto_integral_of_forall_tendsto_cylinder`).
* For a finite spin space with measurable singletons, every function of finitely many spins is
  integrable against every finite measure (`TauCeti.integrable_of_forall_eq`), and its integrals
  converge along the same families of measures (`TauCeti.tendsto_integral_of_forall_eq`).
* For countably many sites and a countable spin space with the discrete topology and σ-algebra,
  local convergence is the weak topology of `MeasureTheory.ProbabilityMeasure`
  (`TauCeti.localConvergence_eq_of_countable`). Here the countably many cylinder sets
  prescribing a single pattern already control the weak topology
  (`TauCeti.tendsto_of_forall_tendsto_fullShift_cylinder`).
* For real spins the two topologies differ (`TauCeti.localConvergence_real_ne`): point masses at
  constant configurations `1 / (n + 1)` converge weakly to the point mass at `0`, but not on the
  cylinder event `{ω | ω i = 0}`.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (4.2) and Remark (4.3), pp. 59–60.
-/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace TauCeti

variable {I E : Type*} [MeasurableSpace E]

/-- The *topology of local convergence* on the probability measures on a set `X` of
configurations: the coarsest topology for which the mass `μ (X ∩ C)` of every measurable cylinder
event `C` is a continuous function of `μ` (Georgii, Definition (4.2)). -/
@[instance_reducible]
def localConvergence (X : Set (I → E)) : TopologicalSpace (ProbabilityMeasure X) :=
  ⨅ C ∈ measurableCylinders (fun _ : I ↦ E),
    TopologicalSpace.induced (fun μ : ProbabilityMeasure X ↦ μ ((↑) ⁻¹' C)) inferInstance

variable {X : Set (I → E)}

/-- A map into the probability measures on `X` is continuous for local convergence iff the mass
it assigns to each measurable cylinder event is continuous. -/
theorem continuous_localConvergence_iff {Y : Type*} {tY : TopologicalSpace Y}
    {f : Y → ProbabilityMeasure X} :
    Continuous[tY, localConvergence X] f ↔
      ∀ C ∈ measurableCylinders (fun _ : I ↦ E), Continuous[tY, _] fun y ↦ f y ((↑) ⁻¹' C) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- The mass of a measurable cylinder event is continuous for local convergence. -/
theorem continuous_localConvergence_apply {C : Set (I → E)}
    (hC : C ∈ measurableCylinders (fun _ : I ↦ E)) :
    Continuous[localConvergence X, _] fun μ : ProbabilityMeasure X ↦ μ ((↑) ⁻¹' C) :=
  continuous_localConvergence_iff.1 (@continuous_id _ (localConvergence X)) C hC

/-- **Local convergence is convergence on cylinder events.** A family of probability measures on
`X` converges locally iff the masses of all measurable cylinder events converge. -/
theorem tendsto_localConvergence_iff {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} :
    Tendsto μs l (@nhds _ (localConvergence X) μ) ↔
      ∀ C ∈ measurableCylinders (fun _ : I ↦ E),
        Tendsto (fun i ↦ μs i ((↑) ⁻¹' C)) l (𝓝 (μ ((↑) ⁻¹' C))) := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- **Local convergence is Hausdorff**, because a probability measure on `X` is determined by its
masses of cylinder events (Georgii, Remark (4.3)(1)). -/
theorem t2Space_localConvergence : @T2Space (ProbabilityMeasure X) (localConvergence X) := by
  let F : ProbabilityMeasure X → measurableCylinders (fun _ : I ↦ E) → ℝ≥0 :=
    fun μ C ↦ μ ((↑) ⁻¹' C.val)
  refine @T2Space.of_injective_continuous _ _ (localConvergence X) _ _ F (fun μ ν hμν ↦ ?_)
    (@continuous_pi _ _ _ (localConvergence X) _ _ fun C ↦
      continuous_localConvergence_apply C.property)
  -- The traces of measurable cylinder events form a π-system generating the σ-algebra of `X`.
  refine ProbabilityMeasure.toMeasure_injective (ext_of_generate_finite _ ?_
    (isPiSystem_measurableCylinders.comap ((↑) : X → I → E)) ?_ (by simp))
  · calc (Subtype.instMeasurableSpace : MeasurableSpace X)
        = (MeasurableSpace.generateFrom (measurableCylinders fun _ : I ↦ E)).comap (↑) := by
          rw [generateFrom_measurableCylinders]
          -- `Subtype.instMeasurableSpace` is defined as `MeasurableSpace.comap Subtype.val`.
          rfl
      _ = _ := MeasurableSpace.comap_generateFrom
  · rintro _ ⟨C, hC, rfl⟩
    simpa only [F, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      congr_arg ((↑) : ℝ≥0 → ℝ≥0∞) (congr_fun hμν ⟨C, hC⟩)

/-- **Integrals of local functions converge along local limits.** If the masses of all
measurable cylinder events under the measures `μs i` converge to those under a finite measure `μ`
along a filter, then for a bounded measurable function `g` of the spins in a finite set `Δ`,
the integrals `∫ g (ω|_Δ) dμs i` converge to `∫ g (ω|_Δ) dμ`. The measures `μs i` need not be
finite: their total masses converge to that of `μ`, so they are eventually finite. -/
theorem tendsto_integral_of_forall_tendsto_cylinder {ι : Type*} {l : Filter ι}
    {μs : ι → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ C ∈ measurableCylinders (fun _ : I ↦ E),
      Tendsto (fun i ↦ μs i ((↑) ⁻¹' C)) l (𝓝 (μ ((↑) ⁻¹' C))))
    {Δ : Finset I} {g : (Δ → E) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun i ↦ ∫ ω, g (Δ.restrict ω.val) ∂μs i) l
      (𝓝 (∫ ω, g (Δ.restrict ω.val) ∂μ)) := by
  -- The total masses converge to the finite mass of `μ`, so the `μs i` are eventually finite,
  -- and it suffices to prove the convergence along the indices of finite measures.
  have huniv := h univ (univ_mem_measurableCylinders _)
  simp only [preimage_univ] at huniv
  have hfin : {i | IsFiniteMeasure (μs i)} ∈ l :=
    (huniv.eventually (gt_mem_nhds (measure_lt_top μ univ))).mono fun i hi ↦ ⟨hi⟩
  rw [← map_comap_of_mem (f := l) (m := ((↑) : {i // IsFiniteMeasure (μs i)} → ι))
    (by rwa [Subtype.range_coe_subtype]), tendsto_map'_iff]
  have (i : {i // IsFiniteMeasure (μs i)}) : IsFiniteMeasure (μs i) := i.property
  have hπ : Measurable fun ω : X ↦ Δ.restrict ω.val :=
    (Finset.measurable_restrict Δ).comp measurable_subtypeVal
  simp_rw [Function.comp_def, ← integral_map hπ.aemeasurable hg.aestronglyMeasurable]
  refine tendsto_integral_of_forall_tendsto_measureReal (fun B hB ↦ ?_) hg hC
  -- The mass of `B` under the law of the spins in `Δ` is the mass of a cylinder event.
  simp_rw [map_measureReal_apply hπ hB, measureReal_def]
  exact ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (h _ (cylinder_mem_measurableCylinders _ _ hB))).comp tendsto_comap

/-- **Integrals of local functions are continuous.** For a bounded measurable function `g` of
the spins in a finite set `Δ`, the integral `μ ↦ ∫ g (ω|_Δ) dμ(ω)` is continuous for local
convergence (Georgii, Remark (4.3)(2)). -/
theorem continuous_integral_localConvergence {Δ : Finset I} {g : (Δ → E) → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Continuous[localConvergence X, _] fun μ : ProbabilityMeasure X ↦
      ∫ ω, g (Δ.restrict ω.val) ∂(μ : Measure X) := by
  refine @continuous_iff_continuousAt _ _ (localConvergence X) _ _ |>.2 fun μ ↦
    tendsto_integral_of_forall_tendsto_cylinder (fun B hB ↦ ?_) hg hC
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.tendsto_coe.2 (@Continuous.tendsto _ _ (localConvergence X) _ _
    (continuous_localConvergence_apply hB) μ)

section Finite

variable {Λ : Finset I} [Finite E] [MeasurableSingletonClass E]

/-- A function of finitely many spins from a finite spin space is integrable against every
finite measure. -/
theorem integrable_of_forall_eq {F : Type*} [NormedAddCommGroup F] {f : X → F}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') (ρ : Measure X)
    [IsFiniteMeasure ρ] : Integrable f ρ := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  exact Integrable.of_finite.comp_measurable
    ((Finset.measurable_restrict Λ).comp measurable_subtypeVal)

/-- Integrals of a function of finitely many spins from a finite spin space converge along
measures whose masses of cylinder events converge to those of a finite measure. -/
theorem tendsto_integral_of_forall_eq {f : X → ℝ}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ C ∈ measurableCylinders (fun _ : I ↦ E),
      Tendsto (fun i ↦ ρ i ((↑) ⁻¹' C)) l (𝓝 (μ ((↑) ⁻¹' C)))) :
    Tendsto (fun i ↦ ∫ ω, f ω ∂ρ i) l (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  obtain ⟨C, hC⟩ := (finite_range fun η ↦ |g η|).bddAbove
  exact tendsto_integral_of_forall_tendsto_cylinder h (Measurable.of_discrete (f := g))
    fun η ↦ hC (mem_range_self η)

end Finite

section Countable

variable [TopologicalSpace E] [DiscreteTopology E] [DiscreteMeasurableSpace E] [Countable I]
  [Countable E]

/-- **Countable spins.** For countably many sites and a countable spin space with the discrete
topology and σ-algebra, local convergence is the weak topology of probability measures
(Georgii, Remark (4.3)(3)). -/
theorem localConvergence_eq_of_countable :
    localConvergence X = (inferInstance : TopologicalSpace (ProbabilityMeasure X)) := by
  refine le_antisymm (le_of_nhds_le_nhds fun μ ↦ ?_) ?_
  · -- Local neighbourhoods control the countably many masses of single-pattern cylinder sets,
    -- and these masses determine weak convergence.
    let F : ProbabilityMeasure X → ((s : Finset I) × (s → E)) → ℝ≥0 :=
      fun ν p ↦ ν ((↑) ⁻¹' cylinder (α := fun _ : I ↦ E) p.fst {p.snd})
    have hF : Tendsto F (@nhds _ (localConvergence X) μ) (𝓝 (F μ)) :=
      tendsto_pi_nhds.2 fun p ↦ @Continuous.tendsto _ _ (localConvergence X) _ _
        (continuous_localConvergence_apply
          (cylinder_mem_measurableCylinders _ _ (measurableSet_singleton _))) μ
    refine (tendsto_iff_comap.1 hF).trans (tendsto_id'.1 ?_)
    refine tendsto_of_forall_tendsto_fullShift_cylinder fun s η ↦ ?_
    simp only [SymbolicDynamics.FullShift.cylinder_eq_cylinder_singleton]
    exact ((continuous_apply (⟨s, s.restrict η⟩ : (s : Finset I) × (s → E))).tendsto
      (F μ)).comp tendsto_comap
  · -- Cylinder events are clopen, so their masses are weakly continuous.
    refine continuous_id_iff_le.1 (continuous_localConvergence_iff.2 fun C hC ↦ ?_)
    obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders C).1 hC
    exact continuous_iff_continuousAt.2 fun _ ↦
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
        (isClopen_preimage_cylinder s t)

end Countable

/-- **Real spins.** On the configurations `I → ℝ` over countably many sites, local convergence is
not the weak topology: the point masses at the constant configurations `1 / (n + 1)` converge
weakly to the point mass at `0`, but they give the cylinder event `{ω | ω i = 0}` mass `0`, while
the limit gives it mass `1`. -/
theorem localConvergence_real_ne [Countable I] [Nonempty I] :
    localConvergence (univ : Set (I → ℝ)) ≠
      (inferInstance : TopologicalSpace (ProbabilityMeasure (univ : Set (I → ℝ)))) := by
  intro h
  obtain ⟨i⟩ : Nonempty I := inferInstance
  let x : ℕ → (univ : Set (I → ℝ)) := fun n ↦ ⟨fun _ ↦ 1 / ((n : ℝ) + 1), trivial⟩
  have hx : Tendsto x atTop (𝓝 ⟨0, trivial⟩) :=
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat)
  have hw : Tendsto (fun n ↦ diracProba (x n)) atTop
      (@nhds _ (localConvergence univ) (diracProba ⟨0, trivial⟩)) := by
    rw [h]
    exact (continuous_diracProba.tendsto _).comp hx
  -- The cylinder event `{ω | ω i = 0}`.
  let t : Set (({i} : Finset I) → ℝ) := {f | f ⟨i, Finset.mem_singleton_self i⟩ = 0}
  have ht : MeasurableSet t := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hC := cylinder_mem_measurableCylinders (α := fun _ : I ↦ ℝ) _ _ ht
  have hmeas : MeasurableSet
      (Subtype.val ⁻¹' cylinder (α := fun _ : I ↦ ℝ) {i} t : Set (univ : Set (I → ℝ))) :=
    measurable_subtypeVal (MeasurableSet.cylinder _ ht)
  have hlim := tendsto_localConvergence_iff.1 hw _ hC
  simp only [diracProba_apply' _ hmeas] at hlim
  have hxn (n : ℕ) : x n ∉ (↑) ⁻¹' cylinder (α := fun _ : I ↦ ℝ) {i} t := by
    simp [x, t, Nat.cast_add_one_ne_zero]
  have h0 : (⟨0, trivial⟩ : (univ : Set (I → ℝ))) ∈
      (↑) ⁻¹' cylinder (α := fun _ : I ↦ ℝ) {i} t := by
    simp [t]
  simp only [indicator_of_notMem (hxn _), indicator_of_mem h0] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end TauCeti
