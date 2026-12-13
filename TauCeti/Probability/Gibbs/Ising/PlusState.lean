/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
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

theorem measurable_spinFlip : Measurable (spinFlip (d := d)) :=
  (measurable_pi_iff.2 fun i ↦ (Measurable.of_discrete (f := not)).comp
    ((measurable_pi_apply i).comp measurable_subtypeVal)).subtype_mk

/-- The spin flip of the all-plus configuration is the all-minus configuration. -/
@[simp]
theorem spinFlip_plusConfig : spinFlip (plusConfig d) = minusConfig d :=
  Subtype.ext (funext fun i ↦ by simp)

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

/-- **The events `plusOn A` determine a probability measure.** They form a π-system that
generates the σ-algebra of the configurations. -/
theorem ext_of_forall_measure_plusOn {μ ν : Measure (IsingConfig d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ A, μ (plusOn A) = ν (plusOn A)) : μ = ν := by
  refine ext_of_generate_finite (range plusOn) (le_antisymm ?_
    (MeasurableSpace.generateFrom_le (forall_mem_range.2 measurableSet_plusOn))) ?_
    (forall_mem_range.2 h) (by simp)
  · -- Each spin is measurable for the σ-algebra generated by the events `plusOn A`.
    set m := MeasurableSpace.generateFrom (range (plusOn (d := d)))
    have hcoord (i : Site d) : Measurable[m] fun ω : IsingConfig d ↦ ω.val i := by
      refine @measurable_to_countable' Bool (IsingConfig d) _ _ m _ fun b ↦ ?_
      have hi : MeasurableSet[m] (plusOn {i}) :=
        MeasurableSpace.measurableSet_generateFrom ⟨{i}, rfl⟩
      cases b
      · convert hi using 1
        ext ω
        simp
      · convert hi.compl using 1
        ext ω
        simp
    -- The σ-algebra of the configurations is the one induced by the product σ-algebra.
    change MeasurableSpace.comap Subtype.val MeasurableSpace.pi ≤ m
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_le fun i ↦ by rw [MeasurableSpace.comap_comp]; exact (hcoord i).comap_le
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ -
    refine ⟨A ∪ B, ?_⟩
    ext ω
    simp only [mem_plusOn, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (.inl hi), fun i hi ↦ h i (.inr hi)⟩,
      fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩

/-! ### Local functions -/

/-- A function of the configuration that depends on finitely many spins. -/
def IsLocal (f : IsingConfig d → ℝ) : Prop :=
  ∃ Λ : Finset (Site d), ∀ ω ω' : IsingConfig d, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω'

/-- A function of the spins in `Λ` is the combination of the indicators of the cylinder events
`{σ_Λ = η}` with the values at the configurations `η` on `Λ` and `+1` elsewhere. -/
theorem eq_sum_indicator_of_forall_eq {Λ : Finset (Site d)} {f : IsingConfig d → ℝ}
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

theorem measurableSet_preimage_cylinder_singleton (Λ : Finset (Site d)) (η : Λ → Bool) :
    MeasurableSet
      (Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) Λ {η} : Set (IsingConfig d)) :=
  measurable_subtypeVal (MeasurableSet.cylinder Λ (measurableSet_singleton η))

/-- The integral of a function of the spins in `Λ` against a finite measure is the sum of its
values on the configurations of `Λ` weighted by the masses of the cylinder events. -/
theorem integral_eq_sum_of_forall_eq {Λ : Finset (Site d)} {f : IsingConfig d → ℝ}
    (hf : ∀ ω ω' : IsingConfig d, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω')
    (ρ : Measure (IsingConfig d)) [IsFiniteMeasure ρ] :
    ∫ ω, f ω ∂ρ = ∑ η : Λ → Bool,
      f ⟨Function.updateFinset (fun _ ↦ false) Λ η, Subshift.mem_top _⟩ *
        ρ.real (Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) Λ {η}) := by
  rw [integral_congr_ae (Eventually.of_forall (congrFun (eq_sum_indicator_of_forall_eq hf))),
    integral_finsetSum _ fun η _ ↦ ?_]
  · refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [integral_const_mul,
      integral_indicator_one (measurableSet_preimage_cylinder_singleton Λ η)]
  · exact ((integrable_const 1).indicator
      (measurableSet_preimage_cylinder_singleton Λ η)).const_mul _

/-- A local function is integrable against every finite measure. -/
theorem IsLocal.integrable {f : IsingConfig d → ℝ} (hf : IsLocal f) (ρ : Measure (IsingConfig d))
    [IsFiniteMeasure ρ] : Integrable f ρ := by
  obtain ⟨Λ, hf⟩ := hf
  rw [eq_sum_indicator_of_forall_eq hf]
  exact integrable_finsetSum _ fun η _ ↦ ((integrable_const 1).indicator
    (measurableSet_preimage_cylinder_singleton Λ η)).const_mul _

/-- Integrals of a local function converge along finite measures whose masses of cylinder events
converge. -/
theorem IsLocal.tendsto_integral {f : IsingConfig d → ℝ} (hf : IsLocal f) {ι : Type*}
    {l : Filter ι} {ρ : ι → Measure (IsingConfig d)} [∀ i, IsFiniteMeasure (ρ i)]
    {μ : Measure (IsingConfig d)} [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun i ↦ ρ i (Subtype.val ⁻¹' A)) l (𝓝 (μ (Subtype.val ⁻¹' A)))) :
    Tendsto (fun i ↦ ∫ ω, f ω ∂ρ i) l (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨Λ, hf⟩ := hf
  simp_rw [integral_eq_sum_of_forall_eq hf]
  refine tendsto_finsetSum _ fun η _ ↦ tendsto_const_nhds.mul ?_
  simp_rw [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (h _ (cylinder_mem_measurableCylinders (α := fun _ : Site d ↦ Bool) Λ {η}
      (measurableSet_singleton η)))

/-! ### Symmetries of the Ising kernels -/

/-- The Ising kernels are the kernels of the Gibbsian specification of the Ising potential. -/
theorem isingKernel_eq_kernel (Λ : Finset (Site d)) :
    isingKernel d β h Λ = (Potential.gibbsSpecification (Multiplicative (Site d))
      (isAbsSummable_isingPotential d β h)).kernel Λ := by
  rw [isingKernel_def, Potential.gibbsSpecification_kernel]

/-- The Ising potential is translation invariant. -/
theorem isingPotential_smul (g : Multiplicative (Site d)) (B : Finset (Site d))
    (x : Site d → Bool) :
    isingPotential d β h (g • B) (fun i ↦ x (g⁻¹ • i)) = isingPotential d β h B x := by
  -- `Multiplicative (Site d)` acts on the sites by translation.
  have hsmul (g : Multiplicative (Site d)) (i : Site d) : g • i = Multiplicative.toAdd g + i :=
    rfl
  have hadj (g : Multiplicative (Site d)) {i j : Site d} :
      (latticeGraph d).Adj (g • i) (g • j) ↔ (latticeGraph d).Adj i j := by
    simp only [latticeGraph_adj, hsmul, Pi.add_apply, add_sub_add_left_eq_sub]
  have hpair (g : Multiplicative (Site d)) (i j : Site d) : g • ({i, j} : Finset (Site d)) =
      {g • i, g • j} := by
    rw [Finset.smul_finset_insert, Finset.smul_finset_singleton]
  have hspin (i : Site d) : spin (fun j ↦ x (g⁻¹ • j)) (g • i) = spin x i := by
    simp only [spin_def, inv_smul_smul]
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j
  · obtain ⟨i, j, rfl, hij⟩ := h₁
    rw [hpair, isingPotential_pair ((hadj g).2 hij), isingPotential_pair hij, hspin, hspin]
  by_cases h₂ : ∃ i : Site d, B = {i}
  · obtain ⟨i, rfl⟩ := h₂
    rw [Finset.smul_finset_singleton, isingPotential_singleton, isingPotential_singleton, hspin]
  -- Otherwise `g • B` is neither a nearest-neighbour pair nor a singleton either.
  rw [isingPotential_apply, isingPotential_apply, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right,
    ite_eq_right]
  · rintro ⟨i, hi⟩
    exact h₂ ⟨g⁻¹ • i, by rw [← Finset.smul_finset_singleton, ← hi, inv_smul_smul]⟩
  · rintro ⟨i, j, hB, hij⟩
    exact h₁ ⟨g⁻¹ • i, g⁻¹ • j, by rw [← hpair, ← hB, inv_smul_smul],
      (hadj g).1 (by rwa [smul_inv_smul, smul_inv_smul])⟩

/-- The Ising potential at field `-h` of the flipped spins is the Ising potential at field `h`. -/
theorem isingPotential_neg_not (B : Finset (Site d)) (x : Site d → Bool) :
    isingPotential d β (-h) B (fun i ↦ !x i) = isingPotential d β h B x := by
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j
  · obtain ⟨i, j, rfl, hij⟩ := h₁
    rw [isingPotential_pair hij, isingPotential_pair hij, spin_not, spin_not, neg_mul_neg]
  by_cases h₂ : ∃ i : Site d, B = {i}
  · obtain ⟨i, rfl⟩ := h₂
    rw [isingPotential_singleton, isingPotential_singleton, spin_not]
    ring
  rw [isingPotential_apply, isingPotential_apply, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₁,
    ite_eq_right h₂]

/-- **The Ising specification is translation equivariant.** -/
theorem isEquivariant_isingSpecification :
    (Potential.gibbsSpecification (Multiplicative (Site d))
      (isAbsSummable_isingPotential d β h)).IsEquivariant :=
  Potential.isEquivariant_gibbsSpecification _ isingPotential_smul

/-- Translating the Ising kernel with boundary condition `ω` in the volume `Λ` by `g` gives the
kernel with boundary condition `g • ω` in the volume `g • Λ`. -/
theorem isingKernel_map_smul (g : Multiplicative (Site d)) (Λ : Finset (Site d))
    (ω : IsingConfig d) :
    (isingKernel d β h Λ ω).map (g • ·) = isingKernel d β h (g • Λ) (g • ω) := by
  simp only [isingKernel_eq_kernel]
  exact Specification.isEquivariant_iff.1 isEquivariant_isingSpecification g Λ ω

/-- The translates of the all-plus configuration are the all-plus configuration. -/
@[simp]
theorem smul_plusConfig (g : Multiplicative (Site d)) : g • plusConfig d = plusConfig d :=
  Subtype.ext (funext fun i ↦ by simp [Subshift.smul_apply])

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
    (measurable_pi_iff.2 fun i ↦ (Measurable.of_discrete (f := not)).comp (measurable_pi_apply i))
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

variable (d β h) in
/-- `μ` is the minus state: the limit of the kernels with the minus boundary condition. -/
def IsMinusState (μ : Measure (IsingConfig d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop →
    ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun n ↦ isingKernel d β h (Λ n) (minusConfig d) (Subtype.val ⁻¹' A)) atTop
        (𝓝 (μ (Subtype.val ⁻¹' A)))

/-- The preimage of a measurable cylinder event is clopen. -/
theorem isClopen_preimage_of_mem_measurableCylinders {A : Set (Site d → Bool)}
    (hA : A ∈ measurableCylinders (fun _ : Site d ↦ Bool)) :
    IsClopen (Subtype.val ⁻¹' A : Set (IsingConfig d)) := by
  obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
  exact ((isClopen_discrete t).preimage (Finset.continuous_restrict s)).preimage
    continuous_subtypeVal

/-- A probability measure is determined by its masses of the cylinder events. -/
theorem ext_of_forall_measurableCylinders {μ ν : Measure (IsingConfig d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      μ (Subtype.val ⁻¹' A) = ν (Subtype.val ⁻¹' A)) : μ = ν :=
  ext_of_forall_measure_plusOn fun A ↦ by
    -- `plusOn A` is a cylinder event.
    have : plusOn A = Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) A {fun _ ↦ false} := by
      ext ω
      simp [mem_cylinder, funext_iff]
    rw [this]
    exact h _ (cylinder_mem_measurableCylinders _ _ (measurableSet_singleton _))

/-- There is a sequence of finite volumes tending to `ℤ^d`. -/
theorem exists_tendsto_finset_atTop : ∃ Λ : ℕ → Finset (Site d), Tendsto Λ atTop atTop :=
  exists_seq_tendsto atTop

/-- A plus state is unique. -/
theorem IsPlusState.unique {μ ν : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ)
    (hν : IsPlusState d β h ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  obtain ⟨Λ, hΛ⟩ := exists_tendsto_finset_atTop (d := d)
  exact ext_of_forall_measurableCylinders fun A hA ↦
    tendsto_nhds_unique (hμ.2 Λ hΛ A hA) (hν.2 Λ hΛ A hA)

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

/-- The translation by `a` is the action of `-a`. -/
theorem translate_eq_smul (a : Site d) :
    translate a = (Multiplicative.ofAdd (-a) • · : IsingConfig d → IsingConfig d) := by
  funext ω
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [Subshift.coe_smul]
  -- `Multiplicative (Site d)` acts on the sites by translation.
  change ω.val (i + a) = ω.val (Multiplicative.toAdd (Multiplicative.ofAdd (-a))⁻¹ + i)
  rw [toAdd_inv, toAdd_ofAdd, neg_neg, add_comm]

/-- The translations act on the finite volumes by a map tending to `atTop`. -/
theorem tendsto_smul_finset_atTop (g : Multiplicative (Site d)) :
    Tendsto (g • · : Finset (Site d) → Finset (Site d)) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Finset.smul_finset_subset_smul_finset h)
    fun Λ ↦ ⟨g⁻¹ • Λ, by rw [smul_inv_smul]⟩

/-- **Existence of the plus state.** For `β ≥ 0` the plus state exists; it is an Ising Gibbs
measure and invariant under every translation. -/
theorem exists_isPlusState (hβ : 0 ≤ β) (h : ℝ) :
    ∃ μ, IsPlusState d β h μ ∧ IsIsingGibbs d β h μ ∧ ∀ a : Site d, μ.map (translate a) = μ := by
  obtain ⟨μ, hμ⟩ := exists_tendsto_isingKernel_plusConfig (d := d) hβ h
  refine ⟨μ, ⟨inferInstance, fun Λ hΛ A hA ↦ ?_⟩, isIsingGibbs_def.2 ⟨inferInstance, ?_⟩,
    fun a ↦ ?_⟩
  · have := ENNReal.tendsto_coe.2 (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (hμ.comp hΛ) (isClopen_preimage_of_mem_measurableCylinders hA))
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
    have := tendsto_nhds_unique hmap (hμ.comp (tendsto_smul_finset_atTop g))
    rw [← ProbabilityMeasure.toMeasure_map, this]

/-- A minus state is unique. -/
theorem IsMinusState.unique {μ ν : Measure (IsingConfig d)} (hμ : IsMinusState d β h μ)
    (hν : IsMinusState d β h ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  obtain ⟨Λ, hΛ⟩ := exists_tendsto_finset_atTop (d := d)
  exact ext_of_forall_measurableCylinders fun A hA ↦
    tendsto_nhds_unique (hμ.2 Λ hΛ A hA) (hν.2 Λ hΛ A hA)

/-- The preimage of a cylinder event under the spin flip is a cylinder event. -/
theorem exists_preimage_spinFlip_eq {A : Set (Site d → Bool)}
    (hA : A ∈ measurableCylinders (fun _ : Site d ↦ Bool)) :
    ∃ B ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      spinFlip ⁻¹' (Subtype.val ⁻¹' A : Set (IsingConfig d)) = Subtype.val ⁻¹' B := by
  obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  have hnot : Measurable fun (x : s → Bool) (i : s) ↦ !x i :=
    measurable_pi_iff.2 fun i ↦ (Measurable.of_discrete (f := not)).comp (measurable_pi_apply i)
  refine ⟨cylinder s ((fun x i ↦ !x i) ⁻¹' t), cylinder_mem_measurableCylinders _ _ (hnot ht), ?_⟩
  ext ω
  simp only [mem_preimage, mem_cylinder]
  -- Both sides say that the flipped spins of `ω` on `s` lie in `t`.
  rfl

/-- **The spin flip of the plus state.** It maps the plus state at field `h` to the minus state
at field `-h`. -/
theorem IsPlusState.isMinusState_map_spinFlip {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) : IsMinusState d β (-h) (μ.map spinFlip) := by
  have := hμ.1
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
  simp_rw [integral_eq_sum_of_forall_eq hf]
  refine integrable_finsetSum _ fun η _ ↦ Integrable.const_mul ?_ _
  have hm := (((isingKernel d β h Λ).measurable_coe
    (measurableSet_preimage_cylinder_singleton Δ η)).mono
    ((⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool).exterior_le _)
    le_rfl).ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- **The plus state bounds the Gibbs measures from above.** Every Ising Gibbs measure gives a
local function nondecreasing in the spins at most its expectation in the plus state. -/
theorem IsIsingGibbs.integral_le_of_isPlusState (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  have := hμ.1
  obtain ⟨_, hνG⟩ := isIsingGibbs_def.1 hν
  obtain ⟨Λ, hΛ⟩ := exists_tendsto_finset_atTop (d := d)
  have (n : ℕ) : IsFiniteMeasure (isingKernel d β h (Λ n) (plusConfig d)) := inferInstance
  refine ge_of_tendsto' (hloc.tendsto_integral (hμ.2 Λ hΛ)) fun n ↦ ?_
  rw [← hνG.integral_integral_kernel (Λ n) (hloc.integrable ν), ← isingKernel_eq_kernel]
  calc ∫ ω, ∫ x, f x ∂isingKernel d β h (Λ n) ω ∂ν
      ≤ ∫ _, ∫ x, f x ∂isingKernel d β h (Λ n) (plusConfig d) ∂ν :=
        integral_mono (hloc.integrable_integral_isingKernel _ _) (integrable_const _)
          fun ω ↦ isingKernel_mono_boundary hβ h (Λ n) (plusConfig_le ω) hf
    _ = ∫ x, f x ∂isingKernel d β h (Λ n) (plusConfig d) := by simp

/-- **The minus state bounds the Gibbs measures from below.** -/
theorem IsIsingGibbs.le_integral_of_isMinusState (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsMinusState d β h μ) (hν : IsIsingGibbs d β h ν) {f : IsingConfig d → ℝ}
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have := hμ.1
  obtain ⟨_, hνG⟩ := isIsingGibbs_def.1 hν
  obtain ⟨Λ, hΛ⟩ := exists_tendsto_finset_atTop (d := d)
  have (n : ℕ) : IsFiniteMeasure (isingKernel d β h (Λ n) (minusConfig d)) := inferInstance
  refine le_of_tendsto' (hloc.tendsto_integral (hμ.2 Λ hΛ)) fun n ↦ ?_
  rw [← hνG.integral_integral_kernel (Λ n) (hloc.integrable ν), ← isingKernel_eq_kernel]
  calc ∫ x, f x ∂isingKernel d β h (Λ n) (minusConfig d)
      = ∫ _, ∫ x, f x ∂isingKernel d β h (Λ n) (minusConfig d) ∂ν := by simp
    _ ≤ ∫ ω, ∫ x, f x ∂isingKernel d β h (Λ n) ω ∂ν :=
        integral_mono (integrable_const _) (hloc.integrable_integral_isingKernel _ _)
          fun ω ↦ isingKernel_mono_boundary hβ h (Λ n) (le_minusConfig ω) hf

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
  have := hμ.1
  have := (isIsingGibbs_def.1 hν).1
  have := hν.integral_le_of_isPlusState hβ hμ (antitone_indicator_plusOn A)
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
    Specification.ext fun Λ ↦ DFunLike.coe_injective (by rw [hγ, isingKernel_eq_kernel])
  have := hμ.1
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
  -- If `a x + b y = m` with `a, b > 0`, `a + b = 1` and `x, y ≤ m < ∞`, then `x = m`.
  have key {a b x y m : ℝ≥0∞} (ha : 0 < a) (hab : a + b = 1) (hm : m ≠ ⊤) (hx : x ≤ m)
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
  refine ⟨ext_of_forall_measure_plusOn fun A ↦ ?_, ext_of_forall_measure_plusOn fun A ↦ ?_⟩
  · exact key ha hab (measure_ne_top _ _) (hle₁ A) (hle₂ A) (hsum A)
  · exact key hb ((add_comm b a).trans hab) (measure_ne_top _ _) (hle₂ A) (hle₁ A)
      ((add_comm _ _).trans (hsum A))

/-- **Ergodicity of the plus state.** For `d ≥ 1` and `β ≥ 0`, every translation-invariant
measurable event has plus-state measure `0` or `1`: it agrees almost surely with a tail event, and
the plus state is extremal, hence trivial on the tail events. -/
theorem IsPlusState.measure_eq_zero_or_one [NeZero d] (hβ : 0 ≤ β) (h : ℝ)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) {A : Set (IsingConfig d)}
    (hA : MeasurableSet A) (hinv : ∀ a : Site d, translate a ⁻¹' A = A) :
    μ A = 0 ∨ μ A = 1 := by
  have := hμ.1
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
