/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.PlusState

/-!
# Uniqueness of the Ising Gibbs measure and the magnetization

For `β ≥ 0` every Ising Gibbs measure lies between the minus and the plus state, so there is exactly
one Gibbs measure if and only if these two states agree. As both are translation invariant, it is
enough that they give the event `σ₀ = +1` the same probability. The probability of a spin `+1`
determines the magnetization `E[σ₀] = 2 P(σ₀ = +1) - 1`
(`MeasureTheory.Measure.integral_spin_eq_two_mul_measureReal_plusOn_sub_one`),
so the Gibbs measure is unique if and only if the plus and the minus state have the same
magnetization. Without external field it is
unique if and only if the magnetization of the plus state is `0`, that is `P(σ₀ = +1) = 1 / 2`.

For `β ≥ 0`, the expectation of a local function that is nondecreasing in the spins under the plus
state is a nondecreasing and right-continuous function of the field: in finite volume it is
nondecreasing by Holley's inequality and continuous, and the plus state gives the infimum over the
finite volumes. In the same way it is nondecreasing and left-continuous under the minus state. The
continuity holds for every local function, as it is a difference of two that are nondecreasing in
the spins (`TauCeti.IsLocal.exists_eq_sub_antitone`).

## Main results

* `TauCeti.existsUnique_isIsingGibbs_iff`: for `β ≥ 0` there is exactly one Ising Gibbs measure if
  and only if the plus and the minus state agree.
* `TauCeti.IsPlusState.eq_iff_measure_plusOn_eq`: for `β ≥ 0` the plus and the minus
  state agree if and only if they give the event `σ₀ = +1` the same probability.
* `TauCeti.existsUnique_isIsingGibbs_iff_measureReal_plusOn_eq_half`: for `β ≥ 0` and field
  `0` there is exactly one Ising Gibbs measure if and only if the plus state gives `σ₀ = +1` the
  probability `1 / 2`;
  `TauCeti.existsUnique_isIsingGibbs_iff_integral_spin_eq_zero`: if and only if it has magnetization
  `0`.
* `TauCeti.IsPlusState.half_le_measureReal_plusOn`: for `β ≥ 0` and a field `h ≥ 0` the plus state
  gives a spin the value `+1` with probability at least `1 / 2`;
  `TauCeti.IsMinusState.measureReal_plusOn_le_half`: for `β ≥ 0` and `h ≤ 0` the minus state gives
  it with probability at most `1 / 2`.
* `TauCeti.IsPlusState.monotone_integral_field`,
  `TauCeti.IsPlusState.continuousWithinAt_integral_field`: for `β ≥ 0`, the expectations of local
  functions under the plus state are right-continuous in the field, and nondecreasing if the
  function is nondecreasing in the spins;
  `TauCeti.plusState_magnetization_mono_continuousWithinAt` is the case of the event `σ₀ = +1`.
* `TauCeti.IsMinusState.monotone_integral_field`,
  `TauCeti.IsMinusState.continuousWithinAt_integral_field`: the same under the minus state, with
  left-continuity.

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
      (plusOn A).indicator 1) :=
    (IsLocal.sum fun i _ ↦ isLocal_indicator_plusOn {i}).sub (isLocal_indicator_plusOn A)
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
  have := (isIsingGibbs_def.1 hν).1
  exact measure_ext_of_plusOn fun A ↦
    le_antisymm (hν.measure_plusOn_le hβ hp A) (hν.le_measure_plusOn hβ hm A)

/-- **Uniqueness without external field.** For `β ≥ 0` and field `0` there is exactly one Ising
Gibbs measure if and only if the plus state gives the event `σ₀ = +1` the probability `1 / 2`. -/
theorem existsUnique_isIsingGibbs_iff_measureReal_plusOn_eq_half (hβ : 0 ≤ β)
    (hp : IsPlusState d β 0 μp) :
    (∃! ν, IsIsingGibbs d β 0 ν) ↔ μp.real (plusOn {0}) = 1 / 2 := by
  have := hp.isProbabilityMeasure
  have hm : IsMinusState d β 0 (μp.map spinFlip) := by simpa using hp.isMinusState_map_spinFlip
  rw [existsUnique_isIsingGibbs_iff hβ hp hm, hp.eq_iff_measure_plusOn_eq hβ hm,
    ← measureReal_eq_measureReal_iff, Measure.real_map_spinFlip_plusOn]
  constructor <;> intro h <;> linarith

/-- **Uniqueness and spontaneous magnetization.** For `β ≥ 0` and field `0` there is exactly one
Ising Gibbs measure if and only if the plus state has magnetization `0`. -/
theorem existsUnique_isIsingGibbs_iff_integral_spin_eq_zero (hβ : 0 ≤ β)
    (hp : IsPlusState d β 0 μp) :
    (∃! ν, IsIsingGibbs d β 0 ν) ↔ ∫ ω, spin ω.val 0 ∂μp = 0 := by
  have := hp.isProbabilityMeasure
  rw [existsUnique_isIsingGibbs_iff_measureReal_plusOn_eq_half hβ hp,
    μp.integral_spin_eq_two_mul_measureReal_plusOn_sub_one]
  constructor <;> intro h <;> linarith

/-! ### Dependence on the field -/

variable {μ : ℝ → Measure (IsingConfig d)} {f : IsingConfig d → ℝ}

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

private theorem IsPlusState.continuousWithinAt_integral_field_of_antitone (hβ : 0 ≤ β)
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

/-- **The plus state is right-continuous in the field.** For `β ≥ 0`, the expectation of a local
function under the plus state is right-continuous in the field. -/
theorem IsPlusState.continuousWithinAt_integral_field (hβ : 0 ≤ β)
    (hμ : ∀ h, IsPlusState d β h (μ h)) (hloc : IsLocal f) (h : ℝ) :
    ContinuousWithinAt (fun h ↦ ∫ x, f x ∂μ h) (Set.Ici h) h := by
  obtain ⟨g, k, hg, hgloc, hk, hkloc, rfl⟩ := hloc.exists_eq_sub_antitone
  have (h : ℝ) := (hμ h).isProbabilityMeasure
  simp only [Pi.sub_apply, integral_sub (hgloc.integrable _) (hkloc.integrable _)]
  exact (IsPlusState.continuousWithinAt_integral_field_of_antitone hβ hμ hg hgloc h).sub
    (IsPlusState.continuousWithinAt_integral_field_of_antitone hβ hμ hk hkloc h)

/-- **The magnetization of the plus state** is nondecreasing and right-continuous in the field, for
`β ≥ 0`: the probability of the event `σ₀ = +1` is. -/
theorem plusState_magnetization_mono_continuousWithinAt (hβ : 0 ≤ β)
    (hμ : ∀ h, IsPlusState d β h (μ h)) :
    Monotone (fun h ↦ (μ h).real (plusOn {0})) ∧
      ∀ h, ContinuousWithinAt (fun h ↦ (μ h).real (plusOn {0})) (Set.Ici h) h := by
  simp only [← integral_indicator_one (measurableSet_plusOn _)]
  exact ⟨IsPlusState.monotone_integral_field hβ hμ (antitone_indicator_plusOn _)
    (isLocal_indicator_plusOn _), IsPlusState.continuousWithinAt_integral_field hβ hμ
      (isLocal_indicator_plusOn _)⟩

/-- The expectation of a local function under the minus state is that of the flipped function under
the flipped measure, the plus state at the opposite field. -/
private theorem integral_eq_integral_comp_spinFlip (hloc : IsLocal f) (ν : Measure (IsingConfig d))
    [IsFiniteMeasure ν] : ∫ x, f x ∂ν = ∫ x, (f ∘ spinFlip) x ∂ν.map spinFlip := by
  rw [integral_map measurable_spinFlip.aemeasurable
    (hloc.comp_spinFlip.integrable _).aestronglyMeasurable]
  simp

/-- For `β ≥ 0` and `h ≤ h'`, the expectation of a local function nondecreasing in the spins under
the minus state at field `h` is at most that under the minus state at field `h'`. -/
theorem IsMinusState.integral_le_integral_of_le (hβ : 0 ≤ β) {h' : ℝ} (hh : h ≤ h')
    {μm' : Measure (IsingConfig d)} (hm : IsMinusState d β h μm) (hm' : IsMinusState d β h' μm')
    (hf : Antitone f) (hloc : IsLocal f) : ∫ x, f x ∂μm ≤ ∫ x, f x ∂μm' := by
  have := hm.isProbabilityMeasure
  have := hm'.isProbabilityMeasure
  have key := hm'.isPlusState_map_spinFlip.integral_le_integral_of_le hβ (neg_le_neg hh)
    hm.isPlusState_map_spinFlip (hf.comp antitone_spinFlip).neg hloc.comp_spinFlip.neg
  simp only [integral_neg, neg_le_neg_iff] at key
  rwa [integral_eq_integral_comp_spinFlip hloc μm, integral_eq_integral_comp_spinFlip hloc μm']

/-- **The minus state is monotone in the field.** For `β ≥ 0`, the expectation of a local function
nondecreasing in the spins under the minus state is nondecreasing in the field. -/
theorem IsMinusState.monotone_integral_field (hβ : 0 ≤ β) (hμ : ∀ h, IsMinusState d β h (μ h))
    (hf : Antitone f) (hloc : IsLocal f) : Monotone fun h ↦ ∫ x, f x ∂μ h := fun h h' hh ↦
  (hμ h).integral_le_integral_of_le hβ hh (hμ h') hf hloc

/-- For `β ≥ 0` and a field `h ≤ 0`, the minus state gives a spin the value `+1` with probability at
most `1 / 2`. -/
theorem IsMinusState.measureReal_plusOn_le_half (hβ : 0 ≤ β) (hh : h ≤ 0)
    (hm : IsMinusState d β h μm) (i : Site d) : μm.real (plusOn {i}) ≤ 1 / 2 := by
  have := hm.isProbabilityMeasure
  have key := hm.isPlusState_map_spinFlip.half_le_measureReal_plusOn hβ (neg_nonneg.2 hh) i
  rw [Measure.real_map_spinFlip_plusOn] at key
  linarith

/-- **The minus state is left-continuous in the field.** For `β ≥ 0`, the expectation of a local
function under the minus state is left-continuous in the field. -/
theorem IsMinusState.continuousWithinAt_integral_field (hβ : 0 ≤ β)
    (hμ : ∀ h, IsMinusState d β h (μ h)) (hloc : IsLocal f) (h : ℝ) :
    ContinuousWithinAt (fun h ↦ ∫ x, f x ∂μ h) (Set.Iic h) h := by
  have (h : ℝ) := (hμ h).isProbabilityMeasure
  have hν (h : ℝ) : IsPlusState d β h ((μ (-h)).map spinFlip) := by
    simpa using (hμ (-h)).isPlusState_map_spinFlip
  have key := (IsPlusState.continuousWithinAt_integral_field hβ hν hloc.comp_spinFlip (-h)).comp
    (continuous_neg.continuousWithinAt (s := Set.Iic h) (x := h)) fun x hx ↦ neg_le_neg hx
  simp only [Function.comp_def, neg_neg] at key
  simp only [integral_eq_integral_comp_spinFlip hloc]
  exact key

end TauCeti
