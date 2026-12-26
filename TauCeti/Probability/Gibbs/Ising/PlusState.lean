/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Local
public import TauCeti.Probability.Gibbs.Tail
public import TauCeti.Probability.Process.Tail.Subshift
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Data.ENNReal.Weights

/-!
# The plus and minus states of the Ising model

For `β ≥ 0` the finite-volume Ising kernels with the plus boundary condition (all spins `+1`,
the least configuration `TauCeti.plusConfig`) give decreasing expectations to the functions that
are nondecreasing in the spins as the volume grows (`TauCeti.isingKernel_plus_antitone`). In
particular the masses of the events `{σ_i = +1 for i ∈ A}` (`TauCeti.plusOn A`) converge along
the finite volumes. These masses are the correlation functions of the spin-flipped kernels, which
determine weak convergence, so the plus kernels converge weakly to a probability measure, the
*plus state* (`TauCeti.exists_tendsto_isingKernel_plusConfig`). For every `β`, a plus state is a
Gibbs measure, as a limit of the kernels of a quasilocal specification, and invariant under the
translations, because the Ising specification is translation equivariant. The global spin flip
(`TauCeti.spinFlip`) maps the kernels at field `h` with boundary condition `ω` to the kernels at
field `-h` with the flipped boundary condition, hence the plus state at `h` to the minus state at
`-h`.

For `β ≥ 0`, every Ising Gibbs measure `ν` lies between the minus and plus states on local
functions nondecreasing in the spins. By the DLR equations, `ν(f)` is an average of the kernel
expectations, which lie between those with the minus and plus boundary conditions by the
monotonicity in the boundary condition (`TauCeti.isingKernel_mono_boundary`). This bracketing
makes the plus state extremal among the Gibbs measures: if it is a proper convex combination of
two Gibbs measures, both give each event `plusOn A` at most, hence exactly, its mass.
For `d ≥ 1`, a measurable translation-invariant event agrees almost surely with a tail event, since
the translations move every finite set of sites off every finite set, and an extremal Gibbs measure
is trivial on the tail events, so for `β ≥ 0` the plus state is ergodic.

Here a measure is the plus state when the kernels with the plus boundary condition converge to
it on every cylinder event along every sequence of finite volumes tending to the whole lattice.
The physical spin order reverses the order on `Bool`, with `false` the spin `+1`, so functions
nondecreasing in the spins are the antitone functions of the configuration.

## Main definitions

* `TauCeti.IsPlusState`, `TauCeti.IsMinusState`: the plus and minus states.

## Main results

* `TauCeti.exists_isPlusState`: for `β ≥ 0` the plus state exists, is an Ising Gibbs measure and
  is invariant under every translation.
* `TauCeti.IsPlusState.tendsto`, `TauCeti.IsMinusState.tendsto`: the kernels with the plus and
  minus boundary conditions converge weakly to the plus and minus states.
* `TauCeti.IsPlusState.isIsingGibbs`, `TauCeti.IsPlusState.map_translate` and their analogues for
  `TauCeti.IsMinusState`: the plus and minus states are translation-invariant Ising Gibbs measures.
* `TauCeti.IsPlusState.isMinusState_map_spinFlip`: the spin flip maps the plus state at field `h`
  to the minus state at field `-h`; `TauCeti.IsMinusState.isPlusState_map_spinFlip` is the
  same statement for the minus state.
* `TauCeti.IsIsingGibbs.integral_le_integral_isingKernel_plusConfig`: for `β ≥ 0`, every Gibbs
  measure gives an integrable function nondecreasing in the spins at most its expectation in a
  finite volume with the plus boundary condition, and
  `TauCeti.IsIsingGibbs.integral_isingKernel_minusConfig_le_integral`: at least that with the minus
  boundary condition.
* `TauCeti.IsIsingGibbs.integral_between`: for `β ≥ 0`, every Ising Gibbs measure lies between the
  minus and plus states on nondecreasing local functions.
* `TauCeti.IsPlusState.mem_extremePoints_gibbsMeasures`: for `β ≥ 0`, the plus state is extremal
  among the Ising Gibbs measures.
* `TauCeti.IsPlusState.measure_eq_zero_or_one_of_ae_eq`: for `β ≥ 0` and `d ≥ 1`, every
  null-measurable event invariant under translations up to null sets has measure `0` or `1` in the
  plus state; `TauCeti.IsPlusState.measure_eq_zero_or_one` is the case of a translation-invariant
  measurable event.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 3.17, p. 100, Lemma 3.23, p. 106, the proof of
  Theorem 6.26, p. 284, (6.70) and Lemma 6.65, p. 308, and Lemma 6.66, p. 310.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Pointwise NNReal ENNReal

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-! ### The plus and minus states -/

/-- The kernels with the boundary condition `ω` converge to `μ` on the cylinder events along every
sequence of finite volumes tending to `ℤ^d`. -/
private def IsingKernelLimit (β h : ℝ) (ω : IsingConfig d) (μ : Measure (IsingConfig d)) : Prop :=
  ∀ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop →
    ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun n ↦ isingKernel d β h (Λ n) ω (Subtype.val ⁻¹' A)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' A)))

variable (d β h) in
/-- `μ` is the plus state: a probability measure that is the limit, on the cylinder events, of
the Ising kernels with the plus boundary condition along every sequence of finite volumes tending
to `ℤ^d`. -/
def IsPlusState (μ : Measure (IsingConfig d)) : Prop :=
  IsProbabilityMeasure μ ∧ IsingKernelLimit β h (plusConfig d) μ

theorem isPlusState_def {μ : Measure (IsingConfig d)} :
    IsPlusState d β h μ ↔
      IsProbabilityMeasure μ ∧ ∀ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop →
        ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
          Tendsto (fun n ↦ isingKernel d β h (Λ n) (plusConfig d) (Subtype.val ⁻¹' A)) atTop
            (𝓝 (μ (Subtype.val ⁻¹' A))) :=
  Iff.rfl

theorem IsPlusState.isProbabilityMeasure {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) : IsProbabilityMeasure μ :=
  hμ.1

variable (d β h) in
/-- `μ` is the minus state: the limit of the kernels with the minus boundary condition. -/
def IsMinusState (μ : Measure (IsingConfig d)) : Prop :=
  IsProbabilityMeasure μ ∧ IsingKernelLimit β h (minusConfig d) μ

theorem isMinusState_def {μ : Measure (IsingConfig d)} :
    IsMinusState d β h μ ↔
      IsProbabilityMeasure μ ∧ ∀ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop →
        ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
          Tendsto (fun n ↦ isingKernel d β h (Λ n) (minusConfig d) (Subtype.val ⁻¹' A)) atTop
            (𝓝 (μ (Subtype.val ⁻¹' A))) :=
  Iff.rfl

theorem IsMinusState.isProbabilityMeasure {μ : Measure (IsingConfig d)}
    (hμ : IsMinusState d β h μ) : IsProbabilityMeasure μ :=
  hμ.1

-- A limit of the kernels has total mass `1`, the limit of the masses of the whole space.
private theorem IsingKernelLimit.isProbabilityMeasure {ω : IsingConfig d}
    {μ : Measure (IsingConfig d)} (hμ : IsingKernelLimit β h ω μ) : IsProbabilityMeasure μ := by
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  have hlim := hμ Λ hΛ univ (univ_mem_measurableCylinders _)
  simp only [preimage_univ, measure_univ] at hlim
  exact ⟨(tendsto_nhds_unique tendsto_const_nhds hlim).symm⟩

private theorem isingKernel_limit_unique (ω : IsingConfig d)
    {μ ν : Measure (IsingConfig d)}
    (hμ : IsingKernelLimit β h ω μ) (hν : IsingKernelLimit β h ω ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine measure_ext_of_plusOn fun A ↦ ?_
  rw [plusOn_eq_preimage_cylinder]
  exact tendsto_nhds_unique
    (hμ Λ hΛ _ (cylinder_mem_measurableCylinders _ _ (measurableSet_singleton _)))
    (hν Λ hΛ _ (cylinder_mem_measurableCylinders _ _ (measurableSet_singleton _)))

/-- A plus state is unique. -/
theorem IsPlusState.unique {μ ν : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ)
    (hν : IsPlusState d β h ν) : μ = ν :=
  isingKernel_limit_unique (β := β) (h := h) (plusConfig d) hμ.2 hν.2

/-- **The plus kernels converge.** For `β ≥ 0` the Ising kernels with the plus boundary
condition converge weakly, along the finite volumes, to a probability measure. -/
theorem exists_tendsto_isingKernel_plusConfig (hβ : 0 ≤ β) (h : ℝ) :
    ∃ μ : ProbabilityMeasure (IsingConfig d), Tendsto
      (fun Λ : Finset (Site d) ↦ (isingKernel d β h Λ (plusConfig d)).toProbabilityMeasure)
      atTop (𝓝 μ) := by
  let F (Λ : Finset (Site d)) := (isingKernel d β h Λ (plusConfig d)).toProbabilityMeasure
  -- The correlation functions of the flipped kernels `G Λ` are the masses of the events `plusOn A`.
  let G (Λ : Finset (Site d)) := (F Λ).map (spinFlip (d := d))
  have hG (Λ A : Finset (Site d)) : (G Λ).correlationFunction A = F Λ (plusOn A) := by
    rw [ProbabilityMeasure.correlationFunction_def, ProbabilityMeasure.map_apply _
      measurable_spinFlip.aemeasurable (measurableSet_preimage_fullShift_cylinder A _)]
    exact congrArg (F Λ) (preimage_spinFlip_fullShift_cylinder_true A)
  -- They decrease in `Λ`, so they converge.
  have hlim (A : Finset (Site d)) : Tendsto (fun Λ ↦ (G Λ).correlationFunction A) atTop
      (𝓝 (⨅ Λ, (G Λ).correlationFunction A)) := by
    refine tendsto_atTop_ciInf (fun Λ₁ Λ₂ hΛ ↦ ?_) (OrderBot.bddBelow _)
    have := isingKernel_plus_antitone hβ h hΛ (antitone_indicator_plusOn A)
    rw [integral_indicator_one (measurableSet_plusOn A),
      integral_indicator_one (measurableSet_plusOn A)] at this
    rw [hG, hG, ← NNReal.coe_le_coe, ← ProbabilityMeasure.measureReal_eq_coe_coeFn,
      ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    simpa only [F, Measure.coe_toProbabilityMeasure] using this
  -- A cluster point of `G` has the limits as its correlation functions, so `G` converges to it.
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (map G atTop)
  have hGν : Tendsto G atTop (𝓝 ν) := by
    refine tendsto_iff_forall_tendsto_correlationFunction.2 fun A ↦ ?_
    have hcont : Tendsto (fun ρ : ProbabilityMeasure (IsingConfig d) ↦ ρ.correlationFunction A)
        (𝓝 ν) (𝓝 (ν.correlationFunction A)) :=
      tendsto_iff_forall_tendsto_correlationFunction.1 tendsto_id A
    rw [eq_of_nhds_neBot (ClusterPt.mono (MapClusterPt.tendsto_comp hcont hν) (hlim A))]
    exact hlim A
  -- The spin flip is a continuous involution.
  refine ⟨ν.map spinFlip,
    (((ProbabilityMeasure.continuous_map continuous_spinFlip).tendsto ν).comp hGν).congr fun Λ ↦
      ProbabilityMeasure.toMeasure_injective ?_⟩
  simp only [Function.comp_apply, G, ProbabilityMeasure.toMeasure_map,
    Measure.map_spinFlip_map_spinFlip, F]

-- Convergence on the cylinder events is weak convergence.
private theorem IsingKernelLimit.tendsto {ω : IsingConfig d}
    {μ : ProbabilityMeasure (IsingConfig d)}
    (hμ : IsingKernelLimit β h ω μ) {ι : Type*} {l : Filter ι} {Λ : ι → Finset (Site d)}
    (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun n ↦ (isingKernel d β h (Λ n) ω).toProbabilityMeasure) l (𝓝 μ) := by
  refine Tendsto.comp (g := fun Δ ↦ (isingKernel d β h Δ ω).toProbabilityMeasure) ?_ hΛ
  refine tendsto_of_seq_tendsto fun Δ hΔ ↦ ?_
  refine tendsto_iff_forall_tendsto_cylinder.2 fun s t ↦ ?_
  have hst := hμ Δ hΔ _ (cylinder_mem_measurableCylinders (α := fun _ : Site d ↦ Bool) s t
    (Set.to_countable t).measurableSet)
  simp only [Function.comp_apply, ProbabilityMeasure.coeFn_def, Measure.coe_toProbabilityMeasure]
  exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hst

-- A limit of the kernels is a Gibbs measure, because the specification is quasilocal.
private theorem IsingKernelLimit.isIsingGibbs {ω : IsingConfig d} {μ : Measure (IsingConfig d)}
    (hμ : IsingKernelLimit β h ω μ) : IsIsingGibbs d β h μ := by
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  have hlim := IsingKernelLimit.tendsto (μ := ⟨μ, hprob⟩) hμ hΛ
  simp only [isingKernel_eq_gibbsSpecification_kernel] at hlim
  exact isIsingGibbs_def.2 ⟨hprob, Specification.isGibbs_of_mapClusterPt
    (Potential.isQuasilocal_gibbsSpecification _ _) hΛ _ hlim.mapClusterPt⟩

-- For an invariant boundary condition, the translates of the kernels are the kernels in the
-- translated volumes, which have the same limit.
private theorem IsingKernelLimit.map_translate {ω : IsingConfig d} {μ : Measure (IsingConfig d)}
    (hμ : IsingKernelLimit β h ω μ) (hω : ∀ g : Multiplicative (Site d), g • ω = ω)
    (a : Site d) : μ.map (translate a) = μ := by
  have hprob := hμ.isProbabilityMeasure
  rw [translate_eq_smul]
  set g := Multiplicative.ofAdd (-a)
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  let ρ : ProbabilityMeasure (IsingConfig d) := ⟨μ, hprob⟩
  have hmap : Tendsto (fun n ↦ (isingKernel d β h (g • Λ n) ω).toProbabilityMeasure) atTop
      (𝓝 (ρ.map (g • ·))) := by
    refine (((ProbabilityMeasure.continuous_map (continuous_const_smul g)).tendsto ρ).comp
      (IsingKernelLimit.tendsto (μ := ρ) hμ hΛ)).congr fun n ↦
        ProbabilityMeasure.toMeasure_injective ?_
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map,
      Measure.coe_toProbabilityMeasure, isingKernel_map_smul, hω]
  have ht : Tendsto (g • · : Finset (Site d) → Finset (Site d)) atTop atTop := by
    simp only [Finset.smul_finset_def]
    exact tendsto_finset_image_atTop_atTop (i := (g⁻¹ • ·)) (smul_inv_smul g)
  have heq := tendsto_nhds_unique hmap (IsingKernelLimit.tendsto (μ := ρ) hμ (ht.comp hΛ))
  exact (ProbabilityMeasure.toMeasure_map ρ).symm.trans
    (congrArg (fun ν : ProbabilityMeasure (IsingConfig d) ↦ (ν : Measure (IsingConfig d))) heq)

/-- The kernels with the plus boundary condition converge weakly to the plus state along every
net of finite volumes tending to `ℤ^d`. -/
theorem IsPlusState.tendsto {μ : ProbabilityMeasure (IsingConfig d)} (hμ : IsPlusState d β h μ)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset (Site d)} (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun n ↦ (isingKernel d β h (Λ n) (plusConfig d)).toProbabilityMeasure) l (𝓝 μ) :=
  IsingKernelLimit.tendsto hμ.2 hΛ

/-- The kernels with the minus boundary condition converge weakly to the minus state along every
net of finite volumes tending to `ℤ^d`. -/
theorem IsMinusState.tendsto {μ : ProbabilityMeasure (IsingConfig d)} (hμ : IsMinusState d β h μ)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset (Site d)} (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun n ↦ (isingKernel d β h (Λ n) (minusConfig d)).toProbabilityMeasure) l (𝓝 μ) :=
  IsingKernelLimit.tendsto hμ.2 hΛ

/-- The plus state is an Ising Gibbs measure. -/
theorem IsPlusState.isIsingGibbs {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) :
    IsIsingGibbs d β h μ :=
  hμ.2.isIsingGibbs

/-- The plus state is invariant under every translation. -/
theorem IsPlusState.map_translate {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ)
    (a : Site d) : μ.map (translate a) = μ :=
  hμ.2.map_translate smul_plusConfig a

/-- The minus state is an Ising Gibbs measure. -/
theorem IsMinusState.isIsingGibbs {μ : Measure (IsingConfig d)} (hμ : IsMinusState d β h μ) :
    IsIsingGibbs d β h μ :=
  hμ.2.isIsingGibbs

/-- The minus state is invariant under every translation. -/
theorem IsMinusState.map_translate {μ : Measure (IsingConfig d)} (hμ : IsMinusState d β h μ)
    (a : Site d) : μ.map (translate a) = μ :=
  hμ.2.map_translate smul_minusConfig a

/-- **Existence of the plus state.** For `β ≥ 0` the plus state exists; it is an Ising Gibbs
measure and invariant under every translation. -/
theorem exists_isPlusState (hβ : 0 ≤ β) (h : ℝ) :
    ∃ μ, IsPlusState d β h μ ∧ IsIsingGibbs d β h μ ∧ ∀ a : Site d, μ.map (translate a) = μ := by
  obtain ⟨μ, hμ⟩ := exists_tendsto_isingKernel_plusConfig (d := d) hβ h
  have hplus : IsPlusState d β h μ := by
    refine ⟨inferInstance, fun Λ hΛ A hA ↦ ?_⟩
    obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
    have hst := ((continuous_measure_preimage_cylinder s t).tendsto μ).comp (hμ.comp hΛ)
    simp only [Function.comp_def, Measure.coe_toProbabilityMeasure] at hst
    exact hst
  exact ⟨μ, hplus, hplus.isIsingGibbs, hplus.map_translate⟩

/-- A minus state is unique. -/
theorem IsMinusState.unique {μ ν : Measure (IsingConfig d)} (hμ : IsMinusState d β h μ)
    (hν : IsMinusState d β h ν) : μ = ν :=
  isingKernel_limit_unique (β := β) (h := h) (minusConfig d) hμ.2 hν.2

private theorem IsingKernelLimit.map_spinFlip {ω : IsingConfig d} {μ : Measure (IsingConfig d)}
    (hμ : IsingKernelLimit β h ω μ) :
    IsingKernelLimit β (-h) (spinFlip ω) (μ.map spinFlip) := by
  intro Λ hΛ A hA
  obtain ⟨B, hB, hAB⟩ := exists_preimage_spinFlip_eq hA
  have hS : MeasurableSet (Subtype.val ⁻¹' A : Set (IsingConfig d)) :=
    measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA)
  simp_rw [← isingKernel_map_spinFlip, Measure.map_apply measurable_spinFlip hS, hAB]
  exact hμ Λ hΛ B hB

/-- **The spin flip of the plus state.** It maps the plus state at field `h` to the minus state
at field `-h`. -/
theorem IsPlusState.isMinusState_map_spinFlip {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) : IsMinusState d β (-h) (μ.map spinFlip) := by
  have := hμ.isProbabilityMeasure
  exact ⟨inferInstance, spinFlip_plusConfig (d := d) ▸ hμ.2.map_spinFlip⟩

/-- **The spin flip of the minus state.** It maps the minus state at field `h` to the plus state
at field `-h`. -/
theorem IsMinusState.isPlusState_map_spinFlip {μ : Measure (IsingConfig d)}
    (hμ : IsMinusState d β h μ) : IsPlusState d β (-h) (μ.map spinFlip) := by
  have := hμ.isProbabilityMeasure
  exact ⟨inferInstance, spinFlip_minusConfig (d := d) ▸ hμ.2.map_spinFlip⟩

/-- For `β ≥ 0` the minus state exists. -/
theorem exists_isMinusState (hβ : 0 ≤ β) (h : ℝ) : ∃ μ, IsMinusState d β h μ := by
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ (-h)
  exact ⟨_, neg_neg h ▸ hμ.isMinusState_map_spinFlip⟩

/-! ### Bracketing and extremality -/

-- If the kernel of the volume `Λ` gives `f` its largest expectation with the boundary condition
-- `ξ`, then every Gibbs measure gives it at most that, by the DLR equation.
private theorem IsIsingGibbs.integral_le_integral_isingKernel {ν : Measure (IsingConfig d)}
    (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ} (hf : Integrable f ν)
    {Λ : Finset (Site d)} {ξ : IsingConfig d}
    (hle : ∀ ω, ∫ x, f x ∂isingKernel d β h Λ ω ≤ ∫ x, f x ∂isingKernel d β h Λ ξ) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂isingKernel d β h Λ ξ := by
  obtain ⟨_, hνG⟩ := isIsingGibbs_def.1 hν
  have hint := hνG.integrable_integral_kernel Λ hf
  rw [← hνG.integral_integral_kernel Λ hf]
  rw [← isingKernel_eq_gibbsSpecification_kernel] at hint ⊢
  calc ∫ ω, ∫ x, f x ∂isingKernel d β h Λ ω ∂ν
      ≤ ∫ _, ∫ x, f x ∂isingKernel d β h Λ ξ ∂ν := integral_mono hint (integrable_const _) hle
    _ = ∫ x, f x ∂isingKernel d β h Λ ξ := by simp

/-- For `β ≥ 0`, every Ising Gibbs measure gives an integrable function nondecreasing in the spins
at most its expectation in every finite volume with the plus boundary condition. -/
theorem IsIsingGibbs.integral_le_integral_isingKernel_plusConfig (hβ : 0 ≤ β)
    {ν : Measure (IsingConfig d)} (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hint : Integrable f ν) (Λ : Finset (Site d)) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂isingKernel d β h Λ (plusConfig d) :=
  hν.integral_le_integral_isingKernel hint fun ω ↦
    isingKernel_mono_boundary hβ h Λ (plusConfig_le ω) hf

/-- For `β ≥ 0`, every Ising Gibbs measure gives an integrable function nondecreasing in the spins
at least its expectation in every finite volume with the minus boundary condition. -/
theorem IsIsingGibbs.integral_isingKernel_minusConfig_le_integral (hβ : 0 ≤ β)
    {ν : Measure (IsingConfig d)} (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hint : Integrable f ν) (Λ : Finset (Site d)) :
    ∫ x, f x ∂isingKernel d β h Λ (minusConfig d) ≤ ∫ x, f x ∂ν := by
  rw [← neg_le_neg_iff, ← integral_neg', ← integral_neg']
  refine hν.integral_le_integral_isingKernel hint.neg fun ω ↦ ?_
  rw [integral_neg', integral_neg', neg_le_neg_iff]
  exact isingKernel_mono_boundary hβ h Λ (le_minusConfig ω) hf

-- Apply this upper bound to the negated function for the lower bound.
private theorem integral_le_of_isingKernelLimit {μ ν : Measure (IsingConfig d)}
    {ξ : IsingConfig d} (hμ : IsingKernelLimit β h ξ μ)
    (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ} (hloc : IsLocal f)
    (hle : ∀ Λ ω, ∫ x, f x ∂isingKernel d β h Λ ω ≤ ∫ x, f x ∂isingKernel d β h Λ ξ) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  have := hμ.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  exact ge_of_tendsto' (hloc.tendsto_integral (hμ Λ hΛ)) fun n ↦
    hν.integral_le_integral_isingKernel (hloc.integrable ν) (hle (Λ n))

/-- For `β ≥ 0`, the plus state maximizes the expectation of each local function nondecreasing
in the spins among Ising Gibbs measures. -/
theorem IsIsingGibbs.integral_le_of_isPlusState (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ :=
  integral_le_of_isingKernelLimit (ξ := plusConfig d) hμ.2 hν hloc fun Λ ω ↦
    isingKernel_mono_boundary hβ h Λ (plusConfig_le ω) hf

/-- For `β ≥ 0`, the minus state minimizes the expectation of each local function nondecreasing
in the spins among Ising Gibbs measures. -/
theorem IsIsingGibbs.le_integral_of_isMinusState (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsMinusState d β h μ) (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  rw [← neg_le_neg_iff, ← integral_neg', ← integral_neg']
  refine integral_le_of_isingKernelLimit (ξ := minusConfig d) hμ.2 hν hloc.neg fun Λ ω ↦ ?_
  rw [integral_neg', integral_neg', neg_le_neg_iff]
  exact isingKernel_mono_boundary hβ h Λ (le_minusConfig ω) hf

/-- For `β ≥ 0`, every Ising Gibbs measure lies between the minus and plus states
on local functions nondecreasing in the spins. -/
theorem IsIsingGibbs.integral_between (hβ : 0 ≤ β) (h : ℝ)
    {μp μm ν : Measure (IsingConfig d)} (hp : IsPlusState d β h μp) (hm : IsMinusState d β h μm)
    (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ} (hf : Antitone f) (hloc : IsLocal f) :
    ∫ x, f x ∂μm ≤ ∫ x, f x ∂ν ∧ ∫ x, f x ∂ν ≤ ∫ x, f x ∂μp :=
  ⟨hν.le_integral_of_isMinusState hβ hm hf hloc, hν.integral_le_of_isPlusState hβ hp hf hloc⟩

/-- For `β ≥ 0`, the plus state maximizes the mass of `plusOn A` among Ising Gibbs measures. -/
theorem IsIsingGibbs.measure_plusOn_le (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) (hν : IsIsingGibbs d β h ν) (A : Finset (Site d)) :
    ν (plusOn A) ≤ μ (plusOn A) := by
  have := hμ.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  have := hν.integral_le_of_isPlusState hβ hμ (antitone_indicator_plusOn A)
    (isLocal_indicator_plusOn A)
  rw [integral_indicator_one (measurableSet_plusOn A),
    integral_indicator_one (measurableSet_plusOn A)] at this
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- For `β ≥ 0`, the minus state minimizes the mass of `plusOn A` among Ising Gibbs measures. -/
theorem IsIsingGibbs.le_measure_plusOn (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsMinusState d β h μ) (hν : IsIsingGibbs d β h ν) (A : Finset (Site d)) :
    μ (plusOn A) ≤ ν (plusOn A) := by
  have := hμ.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  have := hν.le_integral_of_isMinusState hβ hμ (antitone_indicator_plusOn A)
    (isLocal_indicator_plusOn A)
  rw [integral_indicator_one (measurableSet_plusOn A),
    integral_indicator_one (measurableSet_plusOn A)] at this
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- **The plus state is extremal.** For `β ≥ 0` the plus state is an extreme point of the Gibbs
probability measures of the Ising specification. -/
theorem IsPlusState.mem_extremePoints_gibbsMeasures (hβ : 0 ≤ β) (h : ℝ)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ)
    (γ : Specification (⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool))
    (hγ : ∀ Λ, ⇑(γ.kernel Λ) = isingKernel d β h Λ) :
    μ ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures := by
  obtain rfl : γ = Potential.gibbsSpecification (Multiplicative (Site d))
      (isAbsSummable_isingPotential d β h) :=
    Specification.ext fun Λ ↦
      DFunLike.coe_injective (by rw [hγ, isingKernel_eq_gibbsSpecification_kernel])
  have := hμ.isProbabilityMeasure
  refine mem_extremePoints_iff_left.2
    ⟨isIsingGibbs_iff_mem_gibbsMeasures.1 hμ.isIsingGibbs, fun ν₁ hν₁ ν₂ hν₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, -, hab, rfl⟩ := hseg
  have hν₁ := isIsingGibbs_iff_mem_gibbsMeasures.2 hν₁
  have hν₂ := isIsingGibbs_iff_mem_gibbsMeasures.2 hν₂
  have := (isIsingGibbs_def.1 hν₁).1
  have := (isIsingGibbs_def.1 hν₂).1
  -- Both measures give each event `plusOn A` at most, hence `ν₁` gives it exactly, its mass in the
  -- plus state.
  exact measure_ext_of_plusOn fun A ↦
    ENNReal.eq_of_convex_combination_eq ha hab (measure_ne_top _ _)
      (hν₁.measure_plusOn_le hβ hμ A) (hν₂.measure_plusOn_le hβ hμ A) (by simp)

/-- **Ergodicity of the plus state.** For `d ≥ 1` and `β ≥ 0`, every null-measurable
event invariant under translations up to null sets has plus-state measure `0` or `1`. -/
theorem IsPlusState.measure_eq_zero_or_one_of_ae_eq [NeZero d] (hβ : 0 ≤ β) (h : ℝ)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) {A : Set (IsingConfig d)}
    (hA : NullMeasurableSet A μ) (hinv : ∀ a : Site d, translate a ⁻¹' A =ᵐ[μ] A) :
    μ A = 0 ∨ μ A = 1 := by
  have := hμ.isProbabilityMeasure
  have hsmul (g : Multiplicative (Site d)) : (g • · : IsingConfig d → IsingConfig d) =
      translate (-Multiplicative.toAdd g) := by
    rw [translate_eq_smul, neg_neg, ofAdd_toAdd]
  have : SMulInvariantMeasure (Multiplicative (Site d)) (IsingConfig d) μ :=
    ⟨fun g s hs ↦ by
      rw [← Measure.map_apply (measurable_const_smul g) hs, hsmul, hμ.map_translate]⟩
  -- The translations move every finite set of sites off every finite set, and the plus state is
  -- an invariant extreme Gibbs measure.
  exact Specification.measure_eq_zero_or_one_of_mem_extremePoints_of_ae_invariant
    (hμ.mem_extremePoints_gibbsMeasures hβ h _ fun Λ ↦ by
      rw [isingKernel_eq_gibbsSpecification_kernel])
    (Probability.exists_forall_smul_notMem_of_proper
      (Probability.finite_setOf_exists_multiplicative_smul_mem (Λ := Site d)))
    hA fun g ↦ by rw [hsmul]; exact hinv _

/-- For `d ≥ 1` and `β ≥ 0`, every translation-invariant measurable event has plus-state
measure `0` or `1`. -/
theorem IsPlusState.measure_eq_zero_or_one [NeZero d] (hβ : 0 ≤ β) (h : ℝ)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) {A : Set (IsingConfig d)}
    (hA : MeasurableSet A) (hinv : ∀ a : Site d, translate a ⁻¹' A = A) :
    μ A = 0 ∨ μ A = 1 :=
  hμ.measure_eq_zero_or_one_of_ae_eq hβ h hA.nullMeasurableSet fun a ↦ by rw [hinv]

end TauCeti
