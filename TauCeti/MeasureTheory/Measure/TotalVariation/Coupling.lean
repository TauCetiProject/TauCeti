/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Order.KrullDimension
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Total variation distance as the least probability of disagreement of a coupling

Let `μ` and `ν` be measures on `α`, and let `γ` be a coupling of them, a
measure on `α × α` with marginals `μ` and `ν`. Whatever the coupling, the two marginals can only
differ on the event where the two coordinates differ, so, for finite `μ`,

```text
etvDist μ ν ≤ 2 * γ {z | z.1 ≠ z.2}.
```

If `α` has a measurable diagonal (`MeasurableEq α`; for example if `α` is a standard Borel space, or
a countable space with measurable singletons) and `μ` and `ν` have the same mass, some coupling
attains equality, so `etvDist μ ν / 2` is the least probability of disagreement over all couplings.
This optimal coupling, the **maximal coupling**, puts the common part `μ ⊓ ν` on the diagonal, which
gives mass `min (μ {x}) (ν {x})` to `(x, x)` when singletons are measurable, and couples the two
remaining excesses arbitrarily; all of the disagreement comes from these excesses, whose mass is
`etvDist μ ν / 2`. Without a measurable diagonal equality can fail: on two points with the trivial
σ-algebra, every coupling of a probability measure with itself gives the event of disagreement
outer measure one.

This characterization turns bounds on total variation into constructions of couplings and back;
in the theory of Markov chain mixing, optimal couplings of the rows of a kernel are composed into
couplings of its powers.

The factor two comes from Mathlib's normalization of `MeasureTheory.tvDist`, under which the
distance between probability measures lies in `[0, 2]`.

For a *monotone* coupling the inequality reverses up to a factor. If `α` is a countable partial
order in which every element has height at most `ℓ` (`Order.height`, the number of strict steps in
the longest chain below it), and the first coordinate of `γ` lies below the second almost surely,
then

```text
γ {z | z.1 ≠ z.2} ≤ ℓ * (tvDist μ ν / 2).
```

Indeed, where the coordinates differ the second is strictly larger, so its height is larger by at
least one: the probability of disagreement is at most the difference of the mean heights under `ν`
and under `μ`, which total variation controls because the height takes values in `[0, ℓ]`. This
is how a monotone grand coupling of a Markov chain on a finite partial order bounds its meeting
time, and the probability that coupling from the past has not coalesced, by the distance between
the rows of the kernel started at the least and the greatest state.

## Main statements

* `TauCeti.IsCoupling.etvDist_le_two_mul_measure_ne` and
  `TauCeti.IsCoupling.tvDist_le_two_mul_measureReal_ne`: the **coupling inequality**, total
  variation is at most twice the probability of disagreement of any coupling;
* `TauCeti.IsCoupling.etvDist_dirac_left_eq_two_mul_measure_ne` and
  `TauCeti.IsCoupling.tvDist_dirac_left_eq_two_mul_measureReal_ne`: equality holds for every
  coupling of a point mass at `x` with another measure, if `{x}` is measurable;
* `TauCeti.etvDist_map_le_two_mul_measure_ne` and `TauCeti.tvDist_map_le_two_mul_measureReal_ne`:
  the same inequality for the laws of two random variables on a common space, with no
  measurability assumption on the event where they differ;
* `TauCeti.tvDist_pi_le_two_mul_sum_measureReal_ne`: a bound for finite products in terms of
  the disagreement probabilities of couplings of the individual factors;
* `TauCeti.exists_isCoupling_measure_ne_eq`: the **maximal coupling**; on a space with measurable
  diagonal, `etvDist μ ν / 2` is the probability of disagreement of some coupling of `μ` and `ν`,
  and a lower bound for that of every coupling;
* `TauCeti.isLeast_measureReal_ne_of_isCoupling`: the same statement for the real-valued distance:
  `tvDist μ ν / 2` is the least probability of disagreement over all couplings of `μ` and `ν`;
* `TauCeti.IsCoupling.measureReal_ne_le_mul_tvDist_div_two_of_ae_le`: on a countable partial order
  of height at most `ℓ`, a monotone coupling disagrees with probability at most
  `ℓ * (tvDist μ ν / 2)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, Lemma 8.1 (the maximal coupling).
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 4.7 and Remark 4.8; for
  monotone couplings, the proof of Theorem 22.26 and Chapter 25 (by J. G. Propp and D. B. Wilson).
* J. G. Propp and D. B. Wilson, Exact sampling with coupled Markov chains and applications to
  statistical mechanics, *Random Structures and Algorithms* 9 (1996), 223–252.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {γ : Measure (α × α)} {μ ν : Measure α}

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → α}

/-- **The coupling inequality for random variables, in `ℝ≥0∞`.** The total variation distance
between the laws of two random variables on a finite measure space is at most twice the mass of the
event where they differ (twice its probability when `P` is a probability measure). Neither that
event nor the diagonal of `α × α` has to be measurable. -/
theorem etvDist_map_le_two_mul_measure_ne [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) : etvDist (P.map X) (P.map Y) ≤ 2 * P {ω | X ω ≠ Y ω} := by
  rw [etvDist_le_two_mul_iff (isCoupling_map_prodMk_of_aemeasurable hX hY rfl rfl).measure_univ_eq]
  intro A hA
  rw [Measure.map_apply_of_aemeasurable hX hA, Measure.map_apply_of_aemeasurable hY hA]
  -- Where the two variables agree, the first lies in `A` exactly when the second does.
  calc P (X ⁻¹' A)
      ≤ P (Y ⁻¹' A ∪ {ω | X ω ≠ Y ω}) := measure_mono fun ω hω => by
        by_cases h : X ω = Y ω
        · exact Or.inl (by simpa only [mem_preimage, ← h] using hω)
        · exact Or.inr h
    _ ≤ P (Y ⁻¹' A) + P {ω | X ω ≠ Y ω} := measure_union_le _ _

/-- **The coupling inequality for random variables.** The total variation distance between the
laws of two random variables is at most twice the mass of the event where they differ (twice its
probability when `P` is a probability measure). For an infinite measure the left side is the junk
value `0`. -/
theorem tvDist_map_le_two_mul_measureReal_ne (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    tvDist (P.map X) (P.map Y) ≤ 2 * P.real {ω | X ω ≠ Y ω} := by
  by_cases hP : IsFiniteMeasure P
  · rw [tvDist, measureReal_def, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) (etvDist_map_le_two_mul_measure_ne hX hY)
  · rw [tvDist_of_not_isFiniteMeasure_left fun h => hP ((Measure.isFiniteMeasure_map_iff hX).mp h)]
    positivity

end RandomVariables

namespace IsCoupling

/-- **The coupling inequality, in `ℝ≥0∞`.** The total variation distance between two finite
measures is at most twice the mass that any coupling of them gives to the event where the two
coordinates differ. -/
theorem etvDist_le_two_mul_measure_ne [IsFiniteMeasure μ] (hγ : IsCoupling γ μ ν) :
    etvDist μ ν ≤ 2 * γ {z | z.1 ≠ z.2} := by
  have := hγ.isFiniteMeasure
  rw [← hγ.fst_eq, ← hγ.snd_eq]
  exact etvDist_map_le_two_mul_measure_ne measurable_fst.aemeasurable measurable_snd.aemeasurable

/-- **The coupling inequality.** The total variation distance between two measures is at most
twice the mass that any coupling of them gives to the event where the two coordinates differ.
For infinite measures the left side is the junk value `0`. -/
theorem tvDist_le_two_mul_measureReal_ne (hγ : IsCoupling γ μ ν) :
    tvDist μ ν ≤ 2 * γ.real {z | z.1 ≠ z.2} := by
  rw [← hγ.fst_eq, ← hγ.snd_eq]
  exact tvDist_map_le_two_mul_measureReal_ne measurable_fst.aemeasurable
    measurable_snd.aemeasurable

/-- **Every coupling of a point mass is optimal, in `ℝ≥0∞`.** If the singleton `{x}` is measurable,
then for a coupling of the point mass at `x` with a measure `ν`, the coupling inequality
`TauCeti.IsCoupling.etvDist_le_two_mul_measure_ne` is an equality. -/
theorem etvDist_dirac_left_eq_two_mul_measure_ne {x : α}
    (hγ : IsCoupling γ (Measure.dirac x) ν) (hx : MeasurableSet {x}) :
    etvDist (Measure.dirac x) ν = 2 * γ {z | z.1 ≠ z.2} := by
  have := hγ.isProbabilityMeasure_right
  have hfst : ∀ᵐ z ∂γ, z.1 = x :=
    hγ.measurePreserving_fst.quasiMeasurePreserving.ae (p := (· = x)) (by simp [ae_dirac_eq' hx])
  have hne : {z : α × α | z.1 ≠ z.2} =ᵐ[γ] Prod.snd ⁻¹' {x}ᶜ := by
    refine Filter.eventuallyEqSet_iff.2 (hfst.mono fun z hz ↦ ?_)
    simp [← hz, eq_comm]
  rw [etvDist_dirac_left, measure_congr hne,
    hγ.measurePreserving_snd.measure_preimage hx.compl.nullMeasurableSet, prob_compl_eq_one_sub hx]

/-- **Every coupling of a point mass is optimal.** If the singleton `{x}` is measurable, then for a
coupling of the point mass at `x` with a measure `ν`, the coupling inequality
`TauCeti.IsCoupling.tvDist_le_two_mul_measureReal_ne` is an equality. -/
theorem tvDist_dirac_left_eq_two_mul_measureReal_ne {x : α}
    (hγ : IsCoupling γ (Measure.dirac x) ν) (hx : MeasurableSet {x}) :
    tvDist (Measure.dirac x) ν = 2 * γ.real {z | z.1 ≠ z.2} := by
  simp [tvDist, hγ.etvDist_dirac_left_eq_two_mul_measure_ne hx, measureReal_def]

end IsCoupling

/-- The total variation distance between two finite products of probability measures is at most
twice the sum of the disagreement probabilities of any couplings of the corresponding factors.
The coordinate spaces need not have measurable diagonals. -/
theorem tvDist_pi_le_two_mul_sum_measureReal_ne {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {γ : ∀ i, Measure (X i × X i)}
    (hγ : ∀ i, IsCoupling (γ i) (μ i) (ν i)) :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ 2 * ∑ i, (γ i).real {z | z.1 ≠ z.2} := by
  have : ∀ i, IsProbabilityMeasure (γ i) := fun i ↦ (hγ i).isProbabilityMeasure
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ (hγ i).isProbabilityMeasure_right
  have h₁ := measurePreserving_pi γ μ fun i ↦ (hγ i).measurePreserving_fst
  have h₂ := measurePreserving_pi γ ν fun i ↦ (hγ i).measurePreserving_snd
  rw [← h₁.map_eq, ← h₂.map_eq]
  refine (tvDist_map_le_two_mul_measureReal_ne h₁.aemeasurable h₂.aemeasurable).trans ?_
  let D (i : ι) := {z : X i × X i | z.1 ≠ z.2}
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (b := (Measure.pi γ).real (⋃ i, Function.eval i ⁻¹' D i)) ?_ ?_
  · refine measureReal_mono fun w hw ↦ mem_iUnion.mpr ?_
    exact not_forall.mp fun h ↦ hw (funext h)
  · refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((measurePreserving_eval γ i).measure_preimage_le (D i))

/-- **Monotone couplings.** On a countable partial order with measurable singletons in which every
element has height at most `ℓ`, a coupling `γ` of a finite measure `μ` and a measure `ν` whose first
coordinate lies below its second `γ`-almost everywhere gives the event where the two coordinates
differ mass at most `ℓ * (tvDist μ ν / 2)`. -/
theorem IsCoupling.measureReal_ne_le_mul_tvDist_div_two_of_ae_le [Countable α]
    [MeasurableSingletonClass α] [PartialOrder α] [IsFiniteMeasure μ] (hγ : IsCoupling γ μ ν)
    (hle : ∀ᵐ z ∂γ, z.1 ≤ z.2) {ℓ : ℕ} (hℓ : ∀ x : α, Order.height x ≤ ℓ) :
    γ.real {z | z.1 ≠ z.2} ≤ ℓ * (tvDist μ ν / 2) := by
  have := hγ.isFiniteMeasure
  have : IsFiniteMeasure ν := ⟨hγ.measure_univ_eq ▸ measure_lt_top μ univ⟩
  -- The height, which is finite and at most `ℓ`, as a real-valued function.
  set h : α → ℝ := fun x => ((Order.height x).toNat : ℝ) with h_def
  have hfin (x : α) : Order.height x ≠ ⊤ := ((hℓ x).trans_lt (ENat.natCast_lt_top ℓ)).ne
  have hh (x : α) : h x ∈ Icc 0 (ℓ : ℝ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_le.2 (ENat.toNat_le_of_le_natCast (hℓ x))⟩
  have hint {ρ : Measure α} [IsFiniteMeasure ρ] : Integrable h ρ :=
    .of_mem_Icc 0 ℓ (measurable_of_countable h).aemeasurable (ae_of_all _ hh)
  -- Where the coordinates differ, the height increases by at least one.
  have hstep (z : α × α) (hz : z.1 ≤ z.2) :
      {z : α × α | z.1 ≠ z.2}.indicator 1 z ≤ h z.2 - h z.1 := by
    by_cases heq : z.1 = z.2
    · simp [heq]
    · have hlt := Order.height_strictMono (hz.lt_of_ne heq) (hfin z.1).lt_top
      rw [← ENat.natCast_toNat (hfin z.1), ← ENat.natCast_toNat (hfin z.2), Nat.cast_lt] at hlt
      have : h z.1 + 1 ≤ h z.2 := by
        simp only [h_def]
        exact_mod_cast Nat.add_one_le_of_lt hlt
      rw [indicator_of_mem heq, Pi.one_apply]
      linarith
  have hmeas : MeasurableSet {z : α × α | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  calc γ.real {z | z.1 ≠ z.2} = ∫ z, {z : α × α | z.1 ≠ z.2}.indicator 1 z ∂γ :=
        (integral_indicator_one hmeas).symm
    _ ≤ ∫ z, (h z.2 - h z.1) ∂γ :=
        integral_mono_ae ((integrable_const 1).indicator hmeas)
          ((hγ.integrable_comp_snd hint).sub (hγ.integrable_comp_fst hint)) (hle.mono hstep)
    _ = ∫ x, h x ∂ν - ∫ x, h x ∂μ := by
        rw [integral_sub (hγ.integrable_comp_snd hint) (hγ.integrable_comp_fst hint),
          hγ.integral_comp_snd hint.aestronglyMeasurable,
          hγ.integral_comp_fst hint.aestronglyMeasurable]
    _ ≤ |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
        rw [abs_sub_comm]
        exact le_abs_self _
    _ ≤ (ℓ - 0) * (tvDist μ ν / 2) :=
        abs_integral_sub_integral_le_mul_tvDist_div_two hγ.measure_univ_eq
          hint.aestronglyMeasurable hint.aestronglyMeasurable (ae_of_all _ hh) (ae_of_all _ hh)
    _ = ℓ * (tvDist μ ν / 2) := by rw [sub_zero]

/-- **The maximal coupling.** On a space with measurable diagonal, such as a standard Borel space,
let `μ` be a finite measure and `ν` a measure of the same total mass (e.g. two probability
measures). Some coupling of `μ` and `ν` gives the event where the two coordinates differ mass
exactly `etvDist μ ν / 2`, and no coupling gives it less. -/
theorem exists_isCoupling_measure_ne_eq [MeasurableEq α] [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    (∃ γ : Measure (α × α), IsCoupling γ μ ν ∧ γ {z | z.1 ≠ z.2} = etvDist μ ν / 2) ∧
      ∀ γ : Measure (α × α), IsCoupling γ μ ν → etvDist μ ν / 2 ≤ γ {z | z.1 ≠ z.2} := by
  have hle (γ : Measure (α × α)) (hγ : IsCoupling γ μ ν) :
      etvDist μ ν / 2 ≤ γ {z | z.1 ≠ z.2} :=
    ENNReal.div_le_of_le_mul' hγ.etvDist_le_two_mul_measure_ne
  refine ⟨?_, hle⟩
  -- Put the common part `μ ⊓ ν` on the diagonal and couple the two excesses.
  have hdiag := (μ ⊓ ν).isCoupling_diagonalCoupling
  obtain ⟨ρ, -, hγ, hρ⟩ := exists_isCoupling_add_of_le_marginals h
    (hdiag.fst_eq.trans_le inf_le_left) (hdiag.snd_eq.trans_le inf_le_right)
  refine ⟨_, hγ, le_antisymm ?_ (hle _ hγ)⟩
  have hmeas : MeasurableSet {z : α × α | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hne : (μ ⊓ ν).diagonalCoupling {z : α × α | z.1 ≠ z.2} = 0 := by
    rw [Measure.diagonalCoupling_apply _ hmeas]
    simp
  calc ((μ ⊓ ν).diagonalCoupling + ρ) {z | z.1 ≠ z.2} ≤ ρ univ := by
        rw [_root_.add_apply, hne, zero_add]
        exact measure_mono (subset_univ _)
    _ = etvDist μ ν / 2 := by
        rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, hρ, ← hdiag.measure_univ_left,
          etvDist_eq_two_mul_measure_univ_sub_inf h]

/-- **Total variation as the least probability of disagreement.** On a space with measurable
diagonal, such as a standard Borel space, for a finite measure `μ` and a measure `ν` of the same
total mass (e.g. two probability measures), `tvDist μ ν / 2` is the least mass that a coupling of
`μ` and `ν` gives to the event where the two coordinates differ. -/
theorem isLeast_measureReal_ne_of_isCoupling [MeasurableEq α] [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    IsLeast ((fun γ : Measure (α × α) => γ.real {z | z.1 ≠ z.2}) '' {γ | IsCoupling γ μ ν})
      (tvDist μ ν / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, hγ, heq⟩ := (exists_isCoupling_measure_ne_eq h).1
    refine ⟨γ, hγ, ?_⟩
    simp [tvDist, heq, measureReal_def]
  · rintro _ ⟨γ, hγ, rfl⟩
    linarith [hγ.tvDist_le_two_mul_measureReal_ne]

end TauCeti
