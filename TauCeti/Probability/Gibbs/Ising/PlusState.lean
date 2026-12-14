/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
public import TauCeti.Probability.Gibbs.Ising.Basic
public import TauCeti.Probability.Gibbs.Tail
public import TauCeti.Probability.Process.Tail.Subshift

/-!
# The plus and minus states of the Ising model

For `β ≥ 0` the finite-volume Ising kernels with the plus boundary condition (all spins `+1`,
the least configuration `TauCeti.plusConfig`) give decreasing expectations to the functions that
are nondecreasing in the spins as the volume grows (`TauCeti.isingKernel_plus_antitone`). In
particular the masses of the events `{σ_i = +1 for i ∈ A}` (`TauCeti.plusOn A`) converge along
the finite volumes. These events form a π-system generating the σ-algebra of the configurations,
so every weak cluster point of the plus kernels has the same masses on them, hence the plus
kernels converge weakly to a single probability measure, the *plus state*
(`TauCeti.exists_tendsto_isingKernel_plusConfig`). It is a Gibbs measure, as a cluster point of
the kernels of a quasilocal specification, and invariant under the translations, because the
Ising specification is translation equivariant. The global spin flip
(`TauCeti.spinFlip`) maps the kernels at field `h` with boundary condition `ω` to the kernels at
field `-h` with the flipped boundary condition, hence the plus state at `h` to the minus state at
`-h`.

Every Ising Gibbs measure `ν` lies between the minus and the plus states on local functions
nondecreasing in the spins: by the DLR equations, `ν(f)` is an average of the kernel
expectations, which lie between those with the minus and plus boundary conditions by the
monotonicity in the boundary condition (`TauCeti.isingKernel_mono_boundary`). This bracketing
makes the plus state extremal among the Gibbs measures: if it is a proper convex combination of
two Gibbs measures, both give each event `plusOn A` at most, hence exactly, its mass.
In dimension `d ≥ 1` a translation-invariant event agrees almost surely with a tail event, since
the translations move every finite set of sites off every finite set, and an extremal Gibbs measure
is trivial on the tail events, so the plus state is ergodic.

Here a measure is the plus state when the kernels with the plus boundary condition converge to
it on every cylinder event along every sequence of finite volumes tending to the whole lattice.
In `ℤ^d` the order of the spins is that of `Bool`, with `false` the spin `+1`, so functions
nondecreasing in the spins are the antitone functions of the configuration.

## Main definitions

* `TauCeti.minusConfig`, `TauCeti.spinFlip`, `TauCeti.translate`, `TauCeti.plusOn`,
  `TauCeti.IsLocal`.
* `TauCeti.IsPlusState`, `TauCeti.IsMinusState`: the plus and minus states.

## Main results

* `TauCeti.exists_isPlusState`: for `β ≥ 0` the plus state exists, is an Ising Gibbs measure and
  is invariant under every translation.
* `TauCeti.IsPlusState.isMinusState_map_spinFlip`: the spin flip maps the plus state at field `h`
  to the minus state at field `-h`.
* `TauCeti.IsIsingGibbs.integral_between`: every Ising Gibbs measure lies between the minus and
  the plus states on nondecreasing local functions.
* `TauCeti.IsPlusState.mem_extremePoints_gibbsMeasures`: the plus state is extremal among the
  Ising Gibbs measures.
* `TauCeti.IsPlusState.measure_eq_zero_or_one`: for `d ≥ 1` the plus state is ergodic: every
  translation-invariant event has measure `0` or `1`.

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

/-! ### The minus configuration, the spin flip and the events `plusOn A` -/

/-- The all-minus configuration. -/
def minusConfig (d : ℕ) : IsingConfig d := ⟨fun _ ↦ true, Subshift.mem_top _⟩

@[simp]
theorem minusConfig_apply (d : ℕ) (i : Site d) : (minusConfig d).val i = true :=
  (rfl)

/-- The all-minus configuration is the greatest configuration. -/
theorem le_minusConfig (ω : IsingConfig d) : ω ≤ minusConfig d :=
  Subtype.coe_le_coe.mp fun i ↦ by simp

/-- The global spin flip `σ ↦ -σ`. -/
def spinFlip (ω : IsingConfig d) : IsingConfig d := ⟨fun i ↦ !ω.val i, Subshift.mem_top _⟩

@[simp]
theorem spinFlip_apply (ω : IsingConfig d) (i : Site d) : (spinFlip ω).val i = !ω.val i :=
  (rfl)

@[simp]
theorem spinFlip_spinFlip (ω : IsingConfig d) : spinFlip (spinFlip ω) = ω :=
  Subtype.ext (funext fun i ↦ by simp)

private theorem measurable_pi_not {I : Type*} : Measurable fun (x : I → Bool) i ↦ !x i :=
  measurable_pi_iff.2 fun i ↦ (Measurable.of_discrete (f := not)).comp (measurable_pi_apply i)

theorem measurable_spinFlip : Measurable (spinFlip (d := d)) :=
  (measurable_pi_not.comp measurable_subtypeVal).subtype_mk

/-- The spin flip of the all-plus configuration is the all-minus configuration. -/
@[simp]
theorem spinFlip_plusConfig : spinFlip (plusConfig d) = minusConfig d :=
  Subtype.ext (funext fun i ↦ by simp)

@[simp]
theorem spinFlip_minusConfig : spinFlip (minusConfig d) = plusConfig d := by
  rw [← spinFlip_plusConfig, spinFlip_spinFlip]

/-- The event that the spins in `A` are all `+1`. -/
def plusOn (A : Finset (Site d)) : Set (IsingConfig d) := {ω | ∀ i ∈ A, ω.val i = false}

@[simp]
theorem mem_plusOn {A : Finset (Site d)} {ω : IsingConfig d} :
    ω ∈ plusOn A ↔ ∀ i ∈ A, ω.val i = false :=
  Iff.rfl

theorem plusOn_eq_biInter (A : Finset (Site d)) :
    plusOn A = ⋂ i ∈ A, (fun ω : IsingConfig d ↦ ω.val i) ⁻¹' {false} := by
  ext ω
  simp

theorem measurableSet_plusOn (A : Finset (Site d)) : MeasurableSet (plusOn A) := by
  rw [plusOn_eq_biInter]
  exact Finset.measurableSet_biInter A fun i _ ↦
    ((measurable_pi_apply i).comp measurable_subtypeVal) (measurableSet_singleton false)

theorem isClopen_plusOn (A : Finset (Site d)) : IsClopen (plusOn A) := by
  rw [plusOn_eq_biInter]
  exact isClopen_biInter_finset fun i _ ↦
    (isClopen_discrete {false}).preimage ((continuous_apply i).comp continuous_subtypeVal)

/-- The events `plusOn A` are down-sets: lowering spins keeps them `+1`. -/
theorem mem_plusOn_of_le {A : Finset (Site d)} {ω ω' : IsingConfig d} (hωω' : ω ≤ ω')
    (hω' : ω' ∈ plusOn A) : ω ∈ plusOn A := fun i hi ↦ by
  have := Subtype.coe_le_coe.2 hωω' i
  rw [hω' i hi] at this
  exact le_antisymm this (Bool.false_le _)

/-- The indicator of `plusOn A` is nondecreasing in the spins. -/
theorem antitone_indicator_plusOn (A : Finset (Site d)) :
    Antitone ((plusOn A).indicator (1 : IsingConfig d → ℝ)) := fun ω ω' hωω' ↦ by
  by_cases hω' : ω' ∈ plusOn A
  · rw [indicator_of_mem hω', indicator_of_mem (mem_plusOn_of_le hωω' hω')]
    exact le_rfl
  · rw [indicator_of_notMem hω']
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- **The events `plusOn A` determine a finite measure.** Spin flip carries them to the
all-true cylinders. -/
theorem ext_of_forall_measure_plusOn {μ ν : Measure (IsingConfig d)} [IsFiniteMeasure μ]
    (h : ∀ A, μ (plusOn A) = ν (plusOn A)) : μ = ν := by
  have heq : μ.map spinFlip = ν.map spinFlip := by
    refine measure_ext_of_preimage_cylinder_true fun A ↦ ?_
    have hm : MeasurableSet (Subtype.val ⁻¹'
        SymbolicDynamics.FullShift.cylinder A (fun _ ↦ true) : Set (IsingConfig d)) :=
      measurableSet_preimage_fullShift_cylinder A (fun _ ↦ true)
    refine (Measure.map_apply measurable_spinFlip hm).trans
      (Eq.trans ?_ (Measure.map_apply measurable_spinFlip hm).symm)
    have hflip : spinFlip ⁻¹' (Subtype.val ⁻¹'
        SymbolicDynamics.FullShift.cylinder A (fun _ ↦ true) : Set (IsingConfig d)) = plusOn A := by
      ext ω
      simp [SymbolicDynamics.FullShift.mem_cylinder]
    rw [hflip, h]
  have := congrArg (Measure.map spinFlip) heq
  have hinv : (spinFlip (d := d)) ∘ spinFlip = id := funext spinFlip_spinFlip
  simpa only [Measure.map_map measurable_spinFlip measurable_spinFlip, hinv, Measure.map_id]
    using this

/-! ### Local functions -/

/-- A function of the configuration that depends on finitely many spins. -/
def IsLocal (f : IsingConfig d → ℝ) : Prop :=
  ∃ Λ : Finset (Site d), ∀ ω ω' : IsingConfig d, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω'

theorem isLocal_def {f : IsingConfig d → ℝ} :
    IsLocal f ↔ ∃ Λ : Finset (Site d), ∀ ω ω' : IsingConfig d,
      (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω' :=
  Iff.rfl

/-- A function of the spins in `Λ` is the combination of the indicators of the cylinder events
`{σ_Λ = η}` with the values at the configurations `η` on `Λ` and `+1` elsewhere. -/
theorem IsingConfig.eq_sum_indicator_of_forall_eq {Λ : Finset (Site d)} {f : IsingConfig d → ℝ}
    (hf : ∀ ω ω' : IsingConfig d, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') :
    f = fun ω ↦ ∑ η : Λ → Bool,
      f ⟨Function.updateFinset (fun _ ↦ false) Λ η, Subshift.mem_top _⟩ *
        ((Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) Λ {η} :
          Set (IsingConfig d)).indicator 1 ω) := by
  funext ω
  rw [Finset.sum_eq_single (Λ.restrict ω.val)]
  · rw [indicator_of_mem (by simp [mem_cylinder]), Pi.one_apply, mul_one]
    exact hf _ _ fun i hi ↦ by simp [Function.updateFinset, hi]
  · intro η _ hη
    rw [indicator_of_notMem (by simpa [mem_cylinder] using Ne.symm hη), mul_zero]
  · simp

/-- The integral of a function of the spins in `Λ` against a finite measure is the sum of its
values on the configurations of `Λ` weighted by the masses of the cylinder events. -/
theorem IsingConfig.integral_eq_sum_of_forall_eq {Λ : Finset (Site d)} {f : IsingConfig d → ℝ}
    (hf : ∀ ω ω' : IsingConfig d, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω')
    (ρ : Measure (IsingConfig d)) [IsFiniteMeasure ρ] :
    ∫ ω, f ω ∂ρ = ∑ η : Λ → Bool,
      f ⟨Function.updateFinset (fun _ ↦ false) Λ η, Subshift.mem_top _⟩ *
        ρ.real (Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) Λ {η}) := by
  have heq := IsingConfig.eq_sum_indicator_of_forall_eq hf
  rw [integral_congr_ae (Eventually.of_forall (congrFun heq)),
    integral_finsetSum _ fun η _ ↦ ?_]
  · refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one]
    exact measurableSet_preimage_cylinder Λ {η}
  · exact ((integrable_const 1).indicator
      (measurableSet_preimage_cylinder Λ {η})).const_mul _

/-- A local function is integrable against every finite measure. -/
theorem IsLocal.integrable {f : IsingConfig d → ℝ} (hf : IsLocal f) (ρ : Measure (IsingConfig d))
    [IsFiniteMeasure ρ] : Integrable f ρ := by
  obtain ⟨Λ, hf⟩ := hf
  rw [IsingConfig.eq_sum_indicator_of_forall_eq hf]
  exact integrable_finsetSum _ fun η _ ↦ ((integrable_const 1).indicator
    (measurableSet_preimage_cylinder Λ {η})).const_mul _

/-- Integrals of a local function converge along measures whose masses of cylinder events
converge. -/
theorem IsLocal.tendsto_integral {f : IsingConfig d → ℝ} (hf : IsLocal f) {ι : Type*}
    {l : Filter ι} {ρ : ι → Measure (IsingConfig d)}
    {μ : Measure (IsingConfig d)} [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun i ↦ ρ i (Subtype.val ⁻¹' A)) l (𝓝 (μ (Subtype.val ⁻¹' A)))) :
    Tendsto (fun i ↦ ∫ ω, f ω ∂ρ i) l (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨Λ, hf⟩ := hf
  let g (η : Λ → Bool) := f ⟨Function.updateFinset (fun _ ↦ false) Λ η, Subshift.mem_top _⟩
  have heq : f = fun ω ↦ g (Λ.restrict ω.val) :=
    funext fun ω ↦ hf _ _ fun i hi ↦ by simp [Function.updateFinset, hi]
  obtain ⟨C, hC⟩ := (Set.finite_range fun η ↦ |g η|).bddAbove
  rw [heq]
  exact tendsto_integral_of_forall_tendsto_cylinder h (Measurable.of_discrete (f := g))
    (fun η ↦ hC (mem_range_self η))

/-- **The spin flip of the Ising kernels.** Flipping the spins maps the Ising kernel at field `h`
with boundary condition `ω` to the kernel at field `-h` with the flipped boundary condition. -/
theorem isingKernel_map_spinFlip (Λ : Finset (Site d)) (ω : IsingConfig d) :
    (isingKernel d β h Λ ω).map spinFlip = isingKernel d β (-h) Λ (spinFlip ω) := by
  -- The spin flip of the configurations `Site d → Bool`.
  let e : (Site d → Bool) ≃ (Site d → Bool) :=
    { toFun x i := !x i
      invFun x i := !x i
      left_inv x := funext fun i ↦ by simp
      right_inv x := funext fun i ↦ by simp }
  rw [isingKernel_def, isingKernel_def]
  exact Potential.map_gibbsKernel_eq _ _ e
    measurable_pi_not
    -- The spin flip acts on the underlying configurations by `e`, by definition.
    measurable_spinFlip (fun ω ↦ rfl) (fun x ↦ by simp [e]) fun x ↦ by
      simp only [Potential.hamiltonian_def]
      exact tsum_congr fun B ↦ isingPotential_neg_not B.val x

/-! ### The plus and minus states -/

variable (d β h) in
/-- `μ` is the plus state: a probability measure that is the limit, on the cylinder events, of
the Ising kernels with the plus boundary condition along every sequence of finite volumes tending
to `ℤ^d`. -/
def IsPlusState (μ : Measure (IsingConfig d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop →
    ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun n ↦ isingKernel d β h (Λ n) (plusConfig d) (Subtype.val ⁻¹' A)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' A)))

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
  IsProbabilityMeasure μ ∧ ∀ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop →
    ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun n ↦ isingKernel d β h (Λ n) (minusConfig d) (Subtype.val ⁻¹' A)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' A)))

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

private def IsingKernelLimit (β h : ℝ) (ω : IsingConfig d) (μ : Measure (IsingConfig d)) : Prop :=
  ∀ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop →
    ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun n ↦ isingKernel d β h (Λ n) ω (Subtype.val ⁻¹' A)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' A)))

private theorem isingKernel_limit_unique (ω : IsingConfig d)
    {μ ν : Measure (IsingConfig d)} [IsFiniteMeasure μ]
    (hμ : IsingKernelLimit β h ω μ) (hν : IsingKernelLimit β h ω ν) : μ = ν := by
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine ext_of_forall_measure_plusOn fun A ↦ ?_
  have hA : plusOn A = Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) A {fun _ ↦ false} := by
    ext x
    simp [mem_cylinder, funext_iff]
  rw [hA]
  exact tendsto_nhds_unique
    (hμ Λ hΛ _ (cylinder_mem_measurableCylinders _ _ (measurableSet_singleton _)))
    (hν Λ hΛ _ (cylinder_mem_measurableCylinders _ _ (measurableSet_singleton _)))

/-- A plus state is unique. -/
theorem IsPlusState.unique {μ ν : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ)
    (hν : IsPlusState d β h ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  exact isingKernel_limit_unique (β := β) (h := h) (plusConfig d) hμ.2 hν.2

/-- **The plus kernels converge.** For `β ≥ 0` the Ising kernels with the plus boundary
condition converge weakly, along the finite volumes, to a probability measure. -/
theorem exists_tendsto_isingKernel_plusConfig (hβ : 0 ≤ β) (h : ℝ) :
    ∃ μ : ProbabilityMeasure (IsingConfig d), Tendsto
      (fun Λ : Finset (Site d) ↦ (isingKernel d β h Λ (plusConfig d)).toProbabilityMeasure)
      atTop (𝓝 μ) := by
  set F := fun Λ : Finset (Site d) ↦ (isingKernel d β h Λ (plusConfig d)).toProbabilityMeasure
  -- For each `A`, the masses `F Λ (plusOn A)` decrease in `Λ`, so they converge.
  have hlim (A : Finset (Site d)) :
      Tendsto (fun Λ ↦ F Λ (plusOn A)) atTop (𝓝 (⨅ Λ, F Λ (plusOn A))) := by
    refine tendsto_atTop_ciInf (fun Λ₁ Λ₂ hΛ ↦ ?_) (OrderBot.bddBelow _)
    have := isingKernel_plus_antitone hβ h hΛ (antitone_indicator_plusOn A)
    rw [integral_indicator_one (measurableSet_plusOn A),
      integral_indicator_one (measurableSet_plusOn A)] at this
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    simpa [F, measureReal_def] using this
  -- Every cluster point gives `plusOn A` the limit mass.
  have hcl (ν : ProbabilityMeasure (IsingConfig d)) (hν : MapClusterPt ν atTop F)
      (A : Finset (Site d)) : (ν (plusOn A) : ℝ≥0∞) = ⨅ Λ, F Λ (plusOn A) := by
    have hcont := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (tendsto_id (x := 𝓝 ν)) (isClopen_plusOn A)
    exact congrArg _ (eq_of_nhds_neBot (ClusterPt.mono (hν.tendsto_comp hcont) (hlim A)))
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map F atTop)
  refine ⟨μ, tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ ?_⟩
  refine ProbabilityMeasure.toMeasure_injective (ext_of_forall_measure_plusOn fun A ↦ ?_)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hcl ν hν A, hcl μ hμ A]

/-- The translation of the configurations by `a`: `(translate a ω) i = ω (i + a)`. -/
def translate (a : Site d) (ω : IsingConfig d) : IsingConfig d :=
  ⟨fun i ↦ ω.val (i + a), Subshift.mem_top _⟩

@[simp]
theorem translate_apply (a : Site d) (ω : IsingConfig d) (i : Site d) :
    (translate a ω).val i = ω.val (i + a) :=
  (rfl)

/-- The translation by `a` is the action of `-a`. -/
theorem translate_eq_smul (a : Site d) :
    translate a = (Multiplicative.ofAdd (-a) • · : IsingConfig d → IsingConfig d) := by
  funext ω
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [translate_apply, Subshift.smul_apply, ← toAdd_vadd, vadd_eq_add, toAdd_inv, toAdd_ofAdd,
    neg_neg, add_comm]

/-- **Existence of the plus state.** For `β ≥ 0` the plus state exists; it is an Ising Gibbs
measure and invariant under every translation. -/
theorem exists_isPlusState (hβ : 0 ≤ β) (h : ℝ) :
    ∃ μ, IsPlusState d β h μ ∧ IsIsingGibbs d β h μ ∧ ∀ a : Site d, μ.map (translate a) = μ := by
  obtain ⟨μ, hμ⟩ := exists_tendsto_isingKernel_plusConfig (d := d) hβ h
  refine ⟨μ, ⟨inferInstance, fun Λ hΛ A hA ↦ ?_⟩, isIsingGibbs_def.2 ⟨inferInstance, ?_⟩,
    fun a ↦ ?_⟩
  · have hcl : IsClopen (Subtype.val ⁻¹' A : Set (IsingConfig d)) := by
      obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
      exact isClopen_preimage_cylinder s t
    have := ENNReal.tendsto_coe.2 (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (hμ.comp hΛ) hcl)
    simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using this
  · simp only [isingKernel_eq_kernel] at hμ
    exact Specification.isGibbs_of_mapClusterPt (Potential.isQuasilocal_gibbsSpecification _ _)
      tendsto_id _ hμ.mapClusterPt
  · -- The translates of the plus kernels are the plus kernels in the translated volumes.
    rw [translate_eq_smul]
    set g := Multiplicative.ofAdd (-a)
    have hmap : Tendsto (fun Λ ↦ (isingKernel d β h (g • Λ) (plusConfig d)).toProbabilityMeasure)
        atTop (𝓝 (μ.map (g • ·))) := by
      convert ((ProbabilityMeasure.continuous_map (continuous_const_smul g)).tendsto μ).comp hμ
        using 2 with Λ
      refine ProbabilityMeasure.toMeasure_injective ?_
      simp [isingKernel_map_smul]
    have ht : Tendsto (g • · : Finset (Site d) → Finset (Site d)) atTop atTop := by
      simp only [Finset.smul_finset_def]
      exact tendsto_finset_image_atTop_atTop (i := (g⁻¹ • ·)) (smul_inv_smul g)
    have := tendsto_nhds_unique hmap (hμ.comp ht)
    rw [← ProbabilityMeasure.toMeasure_map, this]

/-- A minus state is unique. -/
theorem IsMinusState.unique {μ ν : Measure (IsingConfig d)} (hμ : IsMinusState d β h μ)
    (hν : IsMinusState d β h ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  exact isingKernel_limit_unique (β := β) (h := h) (minusConfig d) hμ.2 hν.2

/-- The preimage of a cylinder event under the spin flip is a cylinder event. -/
theorem exists_preimage_spinFlip_eq {A : Set (Site d → Bool)}
    (hA : A ∈ measurableCylinders (fun _ : Site d ↦ Bool)) :
    ∃ B ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      spinFlip ⁻¹' (Subtype.val ⁻¹' A : Set (IsingConfig d)) = Subtype.val ⁻¹' B := by
  obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  refine ⟨cylinder s ((fun x i ↦ !x i) ⁻¹' t),
    cylinder_mem_measurableCylinders _ _ (measurable_pi_not ht), ?_⟩
  ext ω
  have heq : s.restrict (spinFlip ω).val = fun i ↦ !s.restrict ω.val i :=
    funext fun i ↦ spinFlip_apply ω i
  simp only [mem_preimage, mem_cylinder, heq]

/-- **The spin flip of the plus state.** It maps the plus state at field `h` to the minus state
at field `-h`. -/
theorem IsPlusState.isMinusState_map_spinFlip {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) : IsMinusState d β (-h) (μ.map spinFlip) := by
  have := hμ.isProbabilityMeasure
  refine ⟨inferInstance, fun Λ hΛ A hA ↦ ?_⟩
  obtain ⟨B, hB, hAB⟩ := exists_preimage_spinFlip_eq hA
  have hS : MeasurableSet (Subtype.val ⁻¹' A : Set (IsingConfig d)) :=
    measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA)
  simp_rw [← spinFlip_plusConfig, ← isingKernel_map_spinFlip,
    Measure.map_apply measurable_spinFlip hS, hAB]
  exact hμ.2 Λ hΛ B hB

/-- For `β ≥ 0` the minus state exists. -/
theorem exists_isMinusState (hβ : 0 ≤ β) (h : ℝ) : ∃ μ, IsMinusState d β h μ := by
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ (-h)
  exact ⟨_, neg_neg h ▸ hμ.isMinusState_map_spinFlip⟩

/-! ### Bracketing and extremality -/

/-- The kernel expectations of a local function are integrable in the boundary condition. -/
theorem IsLocal.integrable_integral_isingKernel {f : IsingConfig d → ℝ} (hf : IsLocal f)
    (Λ : Finset (Site d)) (ν : Measure (IsingConfig d)) [IsFiniteMeasure ν] :
    Integrable (fun ω ↦ ∫ x, f x ∂isingKernel d β h Λ ω) ν := by
  obtain ⟨Δ, hf⟩ := hf
  simp_rw [IsingConfig.integral_eq_sum_of_forall_eq hf]
  refine integrable_finsetSum _ fun η _ ↦ Integrable.const_mul ?_ _
  have hm := (((isingKernel d β h Λ).measurable_coe
    (measurableSet_preimage_cylinder Δ {η})).mono
    ((⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool).exterior_le _)
    le_rfl).ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

-- Apply this upper bound to the negated function for the lower bound.
private theorem integral_le_of_isingKernelLimit {μ ν : Measure (IsingConfig d)}
    [IsFiniteMeasure μ] {ξ : IsingConfig d} (hμ : IsingKernelLimit β h ξ μ)
    (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ} (hloc : IsLocal f)
    (hle : ∀ Λ ω, ∫ x, f x ∂isingKernel d β h Λ ω ≤ ∫ x, f x ∂isingKernel d β h Λ ξ) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  obtain ⟨_, hνG⟩ := isIsingGibbs_def.1 hν
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine ge_of_tendsto' (hloc.tendsto_integral (hμ Λ hΛ)) fun n ↦ ?_
  rw [← hνG.integral_integral_kernel (Λ n) (hloc.integrable ν), ← isingKernel_eq_kernel]
  calc ∫ ω, ∫ x, f x ∂isingKernel d β h (Λ n) ω ∂ν
      ≤ ∫ _, ∫ x, f x ∂isingKernel d β h (Λ n) ξ ∂ν :=
        integral_mono (hloc.integrable_integral_isingKernel _ _) (integrable_const _) (hle (Λ n))
    _ = ∫ x, f x ∂isingKernel d β h (Λ n) ξ := by simp

/-- **The plus state bounds the Gibbs measures from above.** Every Ising Gibbs measure gives a
local function nondecreasing in the spins at most its expectation in the plus state. -/
theorem IsIsingGibbs.integral_le_of_isPlusState (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  have := hμ.isProbabilityMeasure
  exact integral_le_of_isingKernelLimit (ξ := plusConfig d) hμ.2 hν hloc fun Λ ω ↦
    isingKernel_mono_boundary hβ h Λ (plusConfig_le ω) hf

/-- **The minus state bounds the Gibbs measures from below.** -/
theorem IsIsingGibbs.le_integral_of_isMinusState (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsMinusState d β h μ) (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have := hμ.isProbabilityMeasure
  have hneg : IsLocal (-f) := by
    obtain ⟨Δ, hΔ⟩ := hloc
    exact ⟨Δ, fun x y hxy ↦ congrArg Neg.neg (hΔ x y hxy)⟩
  rw [← neg_le_neg_iff, ← integral_neg', ← integral_neg']
  refine integral_le_of_isingKernelLimit (ξ := minusConfig d) hμ.2 hν hneg fun Λ ω ↦ ?_
  rw [integral_neg', integral_neg', neg_le_neg_iff]
  exact isingKernel_mono_boundary hβ h Λ (le_minusConfig ω) hf

/-- **Bracketing by the plus and minus states.** Every Ising Gibbs measure lies between the
minus and the plus states on local functions nondecreasing in the spins. -/
theorem IsIsingGibbs.integral_between (hβ : 0 ≤ β) (h : ℝ)
    {μp μm ν : Measure (IsingConfig d)} (hp : IsPlusState d β h μp) (hm : IsMinusState d β h μm)
    (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ} (hf : Antitone f) (hloc : IsLocal f) :
    ∫ x, f x ∂μm ≤ ∫ x, f x ∂ν ∧ ∫ x, f x ∂ν ≤ ∫ x, f x ∂μp :=
  ⟨hν.le_integral_of_isMinusState hβ hm hf hloc, hν.integral_le_of_isPlusState hβ hp hf hloc⟩

/-- The indicator of `plusOn A` is local. -/
theorem isLocal_indicator_plusOn (A : Finset (Site d)) :
    IsLocal ((plusOn A).indicator (1 : IsingConfig d → ℝ)) := by
  refine ⟨A, fun ω ω' hωω' ↦ ?_⟩
  have : ω ∈ plusOn A ↔ ω' ∈ plusOn A := by
    simp only [mem_plusOn]
    exact forall₂_congr fun i hi ↦ by rw [hωω' i hi]
  by_cases hω : ω ∈ plusOn A
  · rw [indicator_of_mem hω, indicator_of_mem (this.1 hω), Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem hω, indicator_of_notMem (mt this.2 hω)]

/-- Every Ising Gibbs measure gives the event `plusOn A` at most its mass in the plus state. -/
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

-- If `a x + b y = m` with `a > 0`, `a + b = 1` and `x, y ≤ m < ∞`, then `x = m`.
private theorem eq_of_convex_combination_eq {a b x y m : ℝ≥0∞} (ha : 0 < a)
    (hab : a + b = 1) (hm : m ≠ ⊤) (hx : x ≤ m)
    (hy : y ≤ m) (h : a * x + b * y = m) : x = m := by
  by_contra hne
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb' : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have hlt : a * x < a * m := by
    rw [mul_comm a x, mul_comm a m]
    exact ENNReal.mul_lt_mul_left ha.ne' ha' (lt_of_le_of_ne hx hne)
  have : a * x + b * y < a * m + b * m :=
    ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top hb' (ne_top_of_le_ne_top hm hy)) hlt
      (by gcongr)
  rw [← add_mul, hab, one_mul, h] at this
  exact lt_irrefl _ this

/-- **The plus state is extremal.** For `β ≥ 0` the plus state is an extreme point of the Gibbs
probability measures of the Ising specification. -/
theorem IsPlusState.mem_extremePoints_gibbsMeasures (hβ : 0 ≤ β) (h : ℝ)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ)
    (γ : Specification (⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool))
    (hγ : ∀ Λ, ⇑(γ.kernel Λ) = isingKernel d β h Λ) :
    μ ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures := by
  obtain rfl : γ = Potential.gibbsSpecification (Multiplicative (Site d))
      (isAbsSummable_isingPotential d β h) :=
    Specification.ext fun Λ ↦ DFunLike.coe_injective (by rw [hγ, isingKernel_eq_kernel])
  have := hμ.isProbabilityMeasure
  obtain ⟨μ', hμ', hG, -⟩ := exists_isPlusState (d := d) hβ h
  rw [hμ'.unique hμ] at hG
  refine mem_extremePoints.2 ⟨Specification.mem_gibbsMeasures_iff.2 (isIsingGibbs_def.1 hG),
    fun ν₁ hν₁ ν₂ hν₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have := (Specification.mem_gibbsMeasures_iff.1 hν₁).1
  have := (Specification.mem_gibbsMeasures_iff.1 hν₂).1
  have hν₁ := isIsingGibbs_def.2 (Specification.mem_gibbsMeasures_iff.1 hν₁)
  have hν₂ := isIsingGibbs_def.2 (Specification.mem_gibbsMeasures_iff.1 hν₂)
  -- Both measures give each event `plusOn A` at most, hence exactly, its mass in the plus state.
  have hle₁ := IsIsingGibbs.measure_plusOn_le hβ hμ hν₁
  have hle₂ := IsIsingGibbs.measure_plusOn_le hβ hμ hν₂
  have hsum (A : Finset (Site d)) :
      a * ν₁ (plusOn A) + b * ν₂ (plusOn A) = (a • ν₁ + b • ν₂) (plusOn A) := by
    simp
  refine ⟨ext_of_forall_measure_plusOn fun A ↦ ?_, ext_of_forall_measure_plusOn fun A ↦ ?_⟩
  · exact eq_of_convex_combination_eq ha hab (measure_ne_top _ _) (hle₁ A) (hle₂ A) (hsum A)
  · exact eq_of_convex_combination_eq hb ((add_comm b a).trans hab) (measure_ne_top _ _)
      (hle₂ A) (hle₁ A) ((add_comm _ _).trans (hsum A))

/-- **Ergodicity of the plus state.** For `d ≥ 1` and `β ≥ 0`, every translation-invariant
measurable event has plus-state measure `0` or `1`: it agrees almost surely with a tail event, and
the plus state is extremal, hence trivial on the tail events. -/
theorem IsPlusState.measure_eq_zero_or_one [NeZero d] (hβ : 0 ≤ β) (h : ℝ)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) {A : Set (IsingConfig d)}
    (hA : MeasurableSet A) (hinv : ∀ a : Site d, translate a ⁻¹' A = A) :
    μ A = 0 ∨ μ A = 1 := by
  have := hμ.isProbabilityMeasure
  obtain ⟨μ', hμ', hG, hμinv⟩ := exists_isPlusState (d := d) hβ h
  rw [hμ'.unique hμ] at hG hμinv
  have hsmul (g : Multiplicative (Site d)) : (g • · : IsingConfig d → IsingConfig d) =
      translate (-Multiplicative.toAdd g) := by
    rw [translate_eq_smul, neg_neg, ofAdd_toAdd]
  have : SMulInvariantMeasure (Multiplicative (Site d)) (IsingConfig d) μ :=
    ⟨fun g s hs ↦ by rw [← Measure.map_apply (measurable_const_smul g) hs, hsmul, hμinv]⟩
  -- The translations move every finite set of sites off every finite set.
  have hmove := Probability.exists_forall_smul_notMem_of_proper
    (Probability.finite_setOf_exists_smul_mem_of_injective (Γ := Multiplicative (Site d))
      fun i ↦ (add_left_injective i).comp Multiplicative.toAdd.injective)
  obtain ⟨T, hT, hTA⟩ := Subshift.exists_forall_measurableSet_exterior_ae_eq (μ := μ) hmove
    hA.nullMeasurableSet fun g ↦ by rw [hsmul, hinv]
  rw [← measure_congr hTA]
  exact (Specification.mem_extremePoints_gibbsMeasures_iff_measure_eq_zero_or_one
    (Specification.mem_gibbsMeasures_iff.2 (isIsingGibbs_def.1 hG))).1
    (hμ.mem_extremePoints_gibbsMeasures hβ h _ fun Λ ↦ by rw [isingKernel_eq_kernel]) T hT

end TauCeti
