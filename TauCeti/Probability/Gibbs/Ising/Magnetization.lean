/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.PlusState
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Uniqueness of the Ising Gibbs measure and the magnetization

For `β ≥ 0` every Ising Gibbs measure lies between the minus and the plus state, so there is exactly
one Gibbs measure if and only if these two states agree. As both are translation invariant, it is
enough that they give the event `σ₀ = +1` the same probability. The probability of a spin `+1`
determines the magnetization `E[σ₀] = 2 P(σ₀ = +1) - 1`, so the Gibbs measure is unique if and only
if the plus and the minus state have the same magnetization. Without external field it is unique if
and only if the magnetization of the plus state is `0`, that is `P(σ₀ = +1) = 1 / 2`.

The expectation of a local function that is nondecreasing in the spins under the plus state is a
nondecreasing and right-continuous function of the field: in finite volume it is nondecreasing by
Holley's inequality and continuous, and the plus state gives the infimum over the finite volumes. In
the same way it is nondecreasing and left-continuous under the minus state.

## Main results

* `TauCeti.existsUnique_isIsingGibbs_iff`: for `β ≥ 0` there is exactly one Ising Gibbs measure if
  and only if the plus and the minus state agree.
* `TauCeti.IsPlusState.eq_iff_measure_plusOn_eq`: the plus and the minus state agree if and only if
  they give the event `σ₀ = +1` the same probability.
* `TauCeti.existsUnique_isIsingGibbs_iff_measureReal_plusOn_eq_half`: at field `0` there is exactly
  one Ising Gibbs measure if and only if the plus state gives `σ₀ = +1` the probability `1 / 2`.
* `TauCeti.IsPlusState.half_le_measureReal_plusOn`: at a field `h ≥ 0` the plus state gives a spin
  the value `+1` with probability at least `1 / 2`.
* `TauCeti.hamiltonian_isingPotential_eq_sub`: in finite volume the energy is affine in the field.
* `TauCeti.isingKernel_mono_field`, `TauCeti.continuous_integral_isingKernel_field`: in finite
  volume, expectations are nondecreasing and continuous in the field.
* `TauCeti.IsIsingGibbs.integral_le_integral_isingKernel_plusConfig`: every Gibbs measure gives a
  function nondecreasing in the spins at most its expectation in a finite volume with the plus
  boundary condition.
* `TauCeti.IsPlusState.monotone_integral_field`,
  `TauCeti.IsPlusState.continuousWithinAt_integral_field`: under the plus state, expectations are
  nondecreasing and right-continuous in the field;
  `TauCeti.plusState_magnetization_mono_continuousWithinAt` is the case of the event `σ₀ = +1`.
* `TauCeti.IsMinusState.monotone_integral_field`,
  `TauCeti.IsMinusState.continuousWithinAt_integral_field`: under the minus state, expectations are
  nondecreasing and left-continuous in the field.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 3.28, p. 111, Lemma 3.31, p. 113, Exercise 3.10, p. 104, and (6.70), p. 308.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} {β h : ℝ} {μp μm : Measure (IsingConfig d)}

/-! ### Uniqueness -/

/-- The number of spins `+1` in `A`, less the indicator that all of them are `+1`, is nondecreasing
in the spins. -/
theorem antitone_sum_indicator_plusOn_sub (A : Finset (Site d)) :
    Antitone (∑ i ∈ A, (plusOn {i}).indicator (1 : IsingConfig d → ℝ) -
      (plusOn A).indicator 1) := by
  intro ω ω' hω
  simp only [Pi.sub_apply, Finset.sum_apply]
  have hi (i : Site d) : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω' ≤
      (plusOn {i}).indicator 1 ω := antitone_indicator_plusOn {i} hω
  by_cases hA : ω ∈ plusOn A
  · by_cases hA' : ω' ∈ plusOn A
    · simpa [Set.indicator_of_mem hA, Set.indicator_of_mem hA'] using
        Finset.sum_le_sum fun i (_ : i ∈ A) ↦ hi i
    · -- One spin in `A` changes, and this makes up for the indicator.
      obtain ⟨j, hj, hj'⟩ : ∃ j ∈ A, ω' ∉ plusOn {j} := by
        simpa [mem_plusOn] using hA'
      have h := Finset.sum_le_sum fun i (_ : i ∈ A.erase j) ↦ hi i
      rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj,
        Set.indicator_of_notMem hj', Set.indicator_of_notMem hA', Set.indicator_of_mem hA,
        Set.indicator_of_mem (show ω ∈ plusOn {j} by simpa using mem_plusOn.1 hA j hj)]
      simpa using h
  · have hA' : ω' ∉ plusOn A := fun h ↦ hA (mem_plusOn_of_le hω h)
    simpa [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA'] using
      Finset.sum_le_sum fun i (_ : i ∈ A) ↦ hi i

/-- **Uniqueness and the magnetization.** For `β ≥ 0` the plus and the minus state agree if and only
if they give the event `σ₀ = +1` the same probability. -/
theorem IsPlusState.eq_iff_measure_plusOn_eq (hβ : 0 ≤ β) (hp : IsPlusState d β h μp)
    (hm : IsMinusState d β h μm) : μp = μm ↔ μp (plusOn {0}) = μm (plusOn {0}) := by
  refine ⟨fun h ↦ by rw [h], fun h0 ↦ ?_⟩
  have := hp.isProbabilityMeasure
  have := hm.isProbabilityMeasure
  have hint (μ : Measure (IsingConfig d)) [IsFiniteMeasure μ] (A : Finset (Site d)) :
      Integrable ((plusOn A).indicator (1 : IsingConfig d → ℝ)) μ :=
    (isLocal_indicator_plusOn A).integrable μ
  refine measure_ext_of_plusOn fun A ↦
    le_antisymm ?_ (hm.isIsingGibbs.measure_plusOn_le hβ hp A)
  have hloc : IsLocal (∑ i ∈ A, (plusOn {i}).indicator (1 : IsingConfig d → ℝ) -
      (plusOn A).indicator 1) := by
    refine IsLocal.sub ?_ (isLocal_indicator_plusOn A)
    exact Finset.sum_induction _ IsLocal (fun _ _ ↦ IsLocal.add)
      (isLocal_def.2 ⟨∅, fun _ _ _ ↦ rfl⟩) fun i _ ↦ isLocal_indicator_plusOn {i}
  have key := hm.isIsingGibbs.integral_le_of_isPlusState hβ hp
    (antitone_sum_indicator_plusOn_sub A) hloc
  have hval (μ : Measure (IsingConfig d)) [IsFiniteMeasure μ]
      (hμ : ∀ a : Site d, μ.map (translate a) = μ) :
      ∫ x, (∑ i ∈ A, (plusOn {i}).indicator 1 - (plusOn A).indicator 1 : IsingConfig d → ℝ) x ∂μ =
        #A * μ.real (plusOn {0}) - μ.real (plusOn A) := by
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hint μ {i}) (hint μ A),
      integral_finsetSum _ fun i _ ↦ hint μ {i}]
    simp only [integral_indicator_one (measurableSet_plusOn _), measureReal_def,
      measure_plusOn_singleton_eq hμ]
    simp
  rw [hval μp hp.map_translate, hval μm hm.map_translate, measureReal_def (s := plusOn {0}),
    measureReal_def (s := plusOn {0}), h0] at key
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (by
    simpa only [measureReal_def] using (sub_le_sub_iff_left _).1 key)

/-- **Uniqueness criterion.** For `β ≥ 0` there is exactly one Ising Gibbs measure if and only if
the plus and the minus state agree. -/
theorem existsUnique_isIsingGibbs_iff (hβ : 0 ≤ β) (hp : IsPlusState d β h μp)
    (hm : IsMinusState d β h μm) : (∃! ν, IsIsingGibbs d β h ν) ↔ μp = μm := by
  refine ⟨fun hν ↦ hν.unique hp.isIsingGibbs hm.isIsingGibbs, ?_⟩
  rintro rfl
  refine ⟨μp, hp.isIsingGibbs, fun ν hν ↦ ?_⟩
  have := hp.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  refine measure_ext_of_plusOn fun A ↦ le_antisymm (hν.measure_plusOn_le hβ hp A) ?_
  have h := hν.le_integral_of_isMinusState hβ hm (antitone_indicator_plusOn A)
    (isLocal_indicator_plusOn A)
  rw [integral_indicator_one (measurableSet_plusOn A),
    integral_indicator_one (measurableSet_plusOn A)] at h
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

/-- **Uniqueness without external field.** For `β ≥ 0` and field `0` there is exactly one Ising
Gibbs measure if and only if the plus state gives the event `σ₀ = +1` the probability `1 / 2`,
that is, if the plus state has magnetization `0`. -/
theorem existsUnique_isIsingGibbs_iff_measureReal_plusOn_eq_half (hβ : 0 ≤ β)
    (hp : IsPlusState d β 0 μp) :
    (∃! ν, IsIsingGibbs d β 0 ν) ↔ μp.real (plusOn {0}) = 1 / 2 := by
  have := hp.isProbabilityMeasure
  have hm : IsMinusState d β 0 (μp.map spinFlip) := by simpa using hp.isMinusState_map_spinFlip
  rw [existsUnique_isIsingGibbs_iff hβ hp hm, hp.eq_iff_measure_plusOn_eq hβ hm,
    ← measureReal_eq_measureReal_iff, Measure.real_map_spinFlip_plusOn]
  constructor <;> intro h <;> linarith

/-! ### Dependence on the field -/

/-- For `h ≤ h'` the interaction energies at field `h'` less those at field `h` are nonincreasing in
the spins. -/
theorem monotone_isingPotential_sub {h h' : ℝ} (hh : h ≤ h') (B : Finset (Site d)) :
    Monotone (isingPotential d β h' B - isingPotential d β h B) := by
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j
  · obtain ⟨i, j, rfl, hij⟩ := h₁
    intro x y _
    simp [isingPotential_pair hij]
  by_cases h₂ : ∃ i : Site d, B = {i}
  · obtain ⟨i, rfl⟩ := h₂
    intro x y hxy
    simp only [Pi.sub_apply, isingPotential_singleton]
    nlinarith [antitone_spin i hxy]
  rw [isingPotential_eq_zero h₁ h₂, isingPotential_eq_zero h₁ h₂, sub_self]
  exact monotone_const

/-- **Monotonicity in the field.** For `β ≥ 0`, the expectation of a function nondecreasing in the
spins under the finite-volume kernel is nondecreasing in the field. -/
theorem isingKernel_mono_field (hβ : 0 ≤ β) (Λ : Finset (Site d)) (ω : IsingConfig d)
    {f : IsingConfig d → ℝ} (hf : Antitone f) :
    Monotone fun h ↦ ∫ x, f x ∂isingKernel d β h Λ ω := by
  intro h h' hh
  have key := Potential.integral_gibbsDistribution_le_of_monotone_sub
    (isAbsSummable_isingPotential d β h') (isAbsSummable_isingPotential d β h)
    (isSubmodular_isingPotential d hβ h') (monotone_isingPotential_sub hh) Λ (le_refl ω.val)
    (f := fun x ↦ -f ⟨x, Subshift.mem_top x⟩) fun _ _ hab ↦ neg_le_neg (hf hab)
  rw [integral_neg, integral_neg, neg_le_neg_iff] at key
  simpa only [integral_isingKernel] using key

/-- **The energy of a configuration is affine in the field**: the field contributes
`-h ∑_{i ∈ Λ} σ_i` to the Hamiltonian of the finite volume `Λ`. -/
theorem hamiltonian_isingPotential_eq_sub (Λ : Finset (Site d)) (ω : Site d → Bool) :
    (isingPotential d β h).hamiltonian Λ ω =
      (isingPotential d β 0).hamiltonian Λ ω - h * ∑ i ∈ Λ, spin ω i := by
  have hs (h : ℝ) := (isAbsSummable_isingPotential d β h).hasSum_hamiltonian Λ
    (fun B _ ↦ (isingPotential d β h).bddAbove_range_abs_apply B) ω
  -- The two potentials differ on the singletons only.
  let g : Λ → {B : Finset (Site d) | ¬Disjoint B Λ} := fun i ↦ ⟨{i.val}, by simp⟩
  have hg : Function.Injective g := fun i j hij ↦
    Subtype.ext (Finset.singleton_injective (congrArg Subtype.val hij))
  have hfield : HasSum (fun B : {B : Finset (Site d) | ¬Disjoint B Λ} ↦
      isingPotential d β h B ω - isingPotential d β 0 B ω) (∑ i : Λ, -h * spin ω i) := by
    have h1 : (fun i : Λ ↦ -h * spin ω i) = (fun B : {B : Finset (Site d) | ¬Disjoint B Λ} ↦
        isingPotential d β h B ω - isingPotential d β 0 B ω) ∘ g := by
      ext i
      simp [g, isingPotential_singleton]
    refine (hg.hasSum_iff fun B hB ↦ ?_).1 (h1 ▸ hasSum_fintype _)
    have h₂ : ¬∃ i : Site d, B.val = {i} := fun ⟨i, hi⟩ ↦
      hB ⟨⟨i, by simpa [hi] using B.property⟩, Subtype.ext hi.symm⟩
    by_cases h₁ : ∃ i j : Site d, B.val = {i, j} ∧ (latticeGraph d).Adj i j
    · obtain ⟨i, j, hij, hadj⟩ := h₁
      rw [hij, isingPotential_pair hadj, isingPotential_pair hadj, sub_self]
    · rw [isingPotential_eq_zero h₁ h₂, isingPotential_eq_zero h₁ h₂, sub_self]
  have key := ((hs h).sub (hs 0)).unique hfield
  rw [Finset.sum_coe_sort Λ fun i ↦ -h * spin ω i, ← Finset.mul_sum] at key
  linarith

/-- The expectation of a function under the finite-volume kernel is continuous in the field. -/
theorem continuous_integral_isingKernel_field (Λ : Finset (Site d)) (ω : IsingConfig d)
    (f : IsingConfig d → ℝ) : Continuous fun h ↦ ∫ x, f x ∂isingKernel d β h Λ ω := by
  classical
  simp only [integral_isingKernel, Potential.integral_gibbsDistribution_eq_sum_updateFinset,
    Potential.partitionFunction_eq_sum_updateFinset]
  have hcont (x : Site d → Bool) :
      Continuous fun h ↦ Real.exp (-(isingPotential d β h).hamiltonian Λ x) :=
    (by fun_prop : Continuous fun h : ℝ ↦
      Real.exp (-((isingPotential d β 0).hamiltonian Λ x - h * ∑ i ∈ Λ, spin x i))).congr
        fun h ↦ by rw [← hamiltonian_isingPotential_eq_sub]
  exact continuous_finsetSum _ fun ζ _ ↦ ((hcont _).div
    (continuous_finsetSum _ fun ζ _ ↦ hcont _) fun h ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').fun_smul
        continuous_const

variable {μ : ℝ → Measure (IsingConfig d)} {f : IsingConfig d → ℝ}

/-- For `β ≥ 0`, every Ising Gibbs measure gives an integrable function nondecreasing in the spins
at most its expectation under every kernel with the plus boundary condition. -/
theorem IsIsingGibbs.integral_le_integral_isingKernel_plusConfig (hβ : 0 ≤ β)
    {ν : Measure (IsingConfig d)} (hν : IsIsingGibbs d β h ν) (hf : Antitone f)
    (hint : Integrable f ν) (Λ : Finset (Site d)) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂isingKernel d β h Λ (plusConfig d) := by
  obtain ⟨hν₁, hdlr⟩ := isIsingGibbs_iff.1 hν
  -- Regard the kernel as measurable for the full σ-algebra, not only for the exterior one.
  let κ := (isingKernel d β h Λ).comap id
    (measurable_id'' ((⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool).exterior_le Λ))
  have hκ : κ ∘ₘ ν = ν := Measure.ext fun A hA ↦ by
    rw [Measure.bind_apply hA κ.aemeasurable]
    simpa only [κ, Kernel.comap_apply, id_eq] using hdlr Λ A hA
  rw [← hκ] at hint
  calc ∫ x, f x ∂ν = ∫ ω, ∫ x, f x ∂κ ω ∂ν := by
        conv_lhs => rw [← hκ]
        exact Measure.integral_bind κ.aemeasurable hint
    _ ≤ ∫ _, ∫ x, f x ∂isingKernel d β h Λ (plusConfig d) ∂ν :=
        integral_mono (Measure.integrable_integral_bind κ.aemeasurable hint)
          (integrable_const _) fun ω ↦ by
            simpa only [κ, Kernel.comap_apply, id_eq] using
              isingKernel_mono_boundary hβ h Λ (plusConfig_le ω) hf
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- For `β ≥ 0` and `h ≤ h'`, the expectation of a local function nondecreasing in the spins under
the plus state at field `h` is at most that under the plus state at field `h'`. -/
theorem IsPlusState.integral_le_integral_of_le (hβ : 0 ≤ β) {h' : ℝ} (hh : h ≤ h')
    {μp' : Measure (IsingConfig d)} (hp : IsPlusState d β h μp) (hp' : IsPlusState d β h' μp')
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂μp ≤ ∫ x, f x ∂μp' := by
  have := hp.isProbabilityMeasure
  have := hp'.isProbabilityMeasure
  obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  exact le_of_tendsto_of_tendsto' (hloc.tendsto_integral ((isPlusState_def.1 hp).2 Δ hΔ))
    (hloc.tendsto_integral ((isPlusState_def.1 hp').2 Δ hΔ))
    fun n ↦ isingKernel_mono_field hβ (Δ n) _ hf hh

/-- **The plus state is monotone in the field.** For `β ≥ 0`, the expectation of a local function
nondecreasing in the spins under the plus state is nondecreasing in the field. -/
theorem IsPlusState.monotone_integral_field (hβ : 0 ≤ β) (hμ : ∀ h, IsPlusState d β h (μ h))
    (hf : Antitone f) (hloc : IsLocal f) : Monotone fun h ↦ ∫ x, f x ∂μ h := fun h h' hh ↦
  (hμ h).integral_le_integral_of_le hβ hh (hμ h') hf hloc

/-- For `β ≥ 0` and a field `h ≥ 0`, the plus state gives a spin the value `+1` with probability at
least `1 / 2`. -/
theorem IsPlusState.half_le_measureReal_plusOn (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hp : IsPlusState d β h μp) (i : Site d) : 1 / 2 ≤ μp.real (plusOn {i}) := by
  have := hp.isProbabilityMeasure
  obtain ⟨ν, hν, -⟩ := exists_isPlusState (d := d) hβ (-h)
  have := hν.isProbabilityMeasure
  -- The flipped plus state is the minus state at field `-h`, which is below the plus state there.
  have h₁ := hp.isMinusState_map_spinFlip.isIsingGibbs.integral_le_of_isPlusState hβ hν
    (antitone_indicator_plusOn {i}) (isLocal_indicator_plusOn {i})
  have h₂ := hν.integral_le_integral_of_le hβ (neg_le_self hh) hp
    (antitone_indicator_plusOn {i}) (isLocal_indicator_plusOn {i})
  have h₃ := h₁.trans h₂
  rw [integral_indicator_one (measurableSet_plusOn _), integral_indicator_one
    (measurableSet_plusOn _), Measure.real_map_spinFlip_plusOn] at h₃
  linarith

/-- **The plus state is right-continuous in the field.** For `β ≥ 0`, the expectation of a local
function nondecreasing in the spins under the plus state is right-continuous in the field. -/
theorem IsPlusState.continuousWithinAt_integral_field (hβ : 0 ≤ β)
    (hμ : ∀ h, IsPlusState d β h (μ h)) (hf : Antitone f) (hloc : IsLocal f) (h : ℝ) :
    ContinuousWithinAt (fun h ↦ ∫ x, f x ∂μ h) (Set.Ici h) h := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h' hh
    exact ha.trans_le (IsPlusState.monotone_integral_field hβ hμ hf hloc hh)
  -- In some finite volume the expectation is below `b`, and so it is at the fields near `h`.
  have (h : ℝ) := (hμ h).isProbabilityMeasure
  obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  obtain ⟨n, hn⟩ := ((hloc.tendsto_integral ((isPlusState_def.1 (hμ h)).2 Δ hΔ)).eventually_lt_const
    hb).exists
  filter_upwards [nhdsWithin_le_nhds
    ((continuous_integral_isingKernel_field (β := β) (Δ n) (plusConfig d) f).continuousAt
      |>.eventually_lt_const hn)] with h' hh'
  exact ((hμ h').isIsingGibbs.integral_le_integral_isingKernel_plusConfig hβ hf
    (hloc.integrable _) (Δ n)).trans_lt hh'

/-- **The magnetization of the plus state** is nondecreasing and right-continuous in the field, for
`β ≥ 0`: the probability of the event `σ₀ = +1` is. -/
theorem plusState_magnetization_mono_continuousWithinAt (hβ : 0 ≤ β)
    (hμ : ∀ h, IsPlusState d β h (μ h)) :
    Monotone (fun h ↦ (μ h).real (plusOn {0})) ∧
      ∀ h, ContinuousWithinAt (fun h ↦ (μ h).real (plusOn {0})) (Set.Ici h) h := by
  simp only [← integral_indicator_one (measurableSet_plusOn _)]
  exact ⟨IsPlusState.monotone_integral_field hβ hμ (antitone_indicator_plusOn _)
    (isLocal_indicator_plusOn _), IsPlusState.continuousWithinAt_integral_field hβ hμ
      (antitone_indicator_plusOn _) (isLocal_indicator_plusOn _)⟩

/-- The expectations under the minus state are those of the flipped function under a plus state. -/
private theorem IsMinusState.integral_eq_neg_integral (hμ : ∀ h, IsMinusState d β h (μ h))
    (hf : Antitone f) (hloc : IsLocal f) : Antitone (-(f ∘ spinFlip)) ∧ IsLocal (-(f ∘ spinFlip)) ∧
      ∀ h, ∫ x, f x ∂μ h = -∫ x, (-(f ∘ spinFlip)) x ∂(μ h).map spinFlip := by
  refine ⟨(hf.comp antitone_spinFlip).neg, hloc.comp_spinFlip.neg, fun h ↦ ?_⟩
  have := (hμ h).isProbabilityMeasure
  rw [integral_neg', neg_neg, integral_map measurable_spinFlip.aemeasurable
    (hloc.comp_spinFlip.integrable _).aestronglyMeasurable]
  simp

/-- **The minus state is monotone in the field.** For `β ≥ 0`, the expectation of a local function
nondecreasing in the spins under the minus state is nondecreasing in the field. -/
theorem IsMinusState.monotone_integral_field (hβ : 0 ≤ β) (hμ : ∀ h, IsMinusState d β h (μ h))
    (hf : Antitone f) (hloc : IsLocal f) : Monotone fun h ↦ ∫ x, f x ∂μ h := by
  obtain ⟨hf', hloc', heq⟩ := IsMinusState.integral_eq_neg_integral hμ hf hloc
  have hν (h : ℝ) : IsPlusState d β h ((μ (-h)).map spinFlip) := by
    simpa using (hμ (-h)).isPlusState_map_spinFlip
  intro h h' hh
  have key := IsPlusState.monotone_integral_field hβ hν hf' hloc' (neg_le_neg hh)
  simp only [neg_neg] at key
  simp only [heq]
  exact neg_le_neg key

/-- **The minus state is left-continuous in the field.** For `β ≥ 0`, the expectation of a local
function nondecreasing in the spins under the minus state is left-continuous in the field. -/
theorem IsMinusState.continuousWithinAt_integral_field (hβ : 0 ≤ β)
    (hμ : ∀ h, IsMinusState d β h (μ h)) (hf : Antitone f) (hloc : IsLocal f) (h : ℝ) :
    ContinuousWithinAt (fun h ↦ ∫ x, f x ∂μ h) (Set.Iic h) h := by
  obtain ⟨hf', hloc', heq⟩ := IsMinusState.integral_eq_neg_integral hμ hf hloc
  have hν (h : ℝ) : IsPlusState d β h ((μ (-h)).map spinFlip) := by
    simpa using (hμ (-h)).isPlusState_map_spinFlip
  have key := (IsPlusState.continuousWithinAt_integral_field hβ hν hf' hloc' (-h)).comp
    (continuous_neg.continuousWithinAt (s := Set.Iic h) (x := h)) fun x hx ↦ neg_le_neg hx
  simp only [Function.comp_def, neg_neg] at key
  simp only [heq]
  exact key.neg

end TauCeti
