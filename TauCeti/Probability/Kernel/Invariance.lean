/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.PMF
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.ProbabilityMassFunction.Integrals

/-!
# Invariant measures and detailed balance for kernels

Every measure is invariant under `Kernel.id`, the zero measure is invariant under every kernel,
a probability measure is invariant under the constant kernel all of whose rows are that measure,
and the `κ`-invariant measures are closed under scalar multiplication and binary addition. Holding
with a fixed weight below one does not change the finite invariant measures: a kernel that stays
put with weight `a` and otherwise moves by `κ` with weight `1 - a` has the same ones as `κ`.

On a countable space with measurable singletons, Mathlib's set-level notions
`Kernel.Invariant` and `Kernel.IsReversible` reduce to identities between singleton masses.
A measure `π` is invariant under `κ` exactly when every state receives its own mass,
`∑' x, π {x} * κ x {y} = π {y}`, and `κ` satisfies detailed balance with respect to `π`
exactly when the flux between every two states is the same in both directions,
`π {x} * κ x {y} = π {y} * κ y {x}`.

Neither characterization needs the measure to be finite or the kernel to be Markov, and
the state space may be infinite. For a Markov kernel, the singleton form of detailed balance
therefore gives invariance through Mathlib's `Kernel.IsReversible.invariant`. The deterministic
kernel of a bijection `e` leaves `π` invariant exactly when `e` preserves the singleton masses.
Detailed balance is much more restrictive for deterministic kernels: the kernel of a map `f`
satisfies it exactly when `f` is an involution preserving the singleton masses on the support of
`π`.

On a general measurable space, a measure `μ` invariant under a Markov kernel `κ` makes the
averaging operator `f ↦ (x ↦ ∫ y, f y ∂κ x)` a contraction of every `L^p(μ)` with `1 ≤ p ≤ ∞`,
and it preserves `μ`-integrals: `∫ x, ∫ y, f y ∂κ x ∂μ = ∫ x, f x ∂μ`. A measurable map that
sends the rows of `κ` to the rows of a kernel `η` sends `κ`-invariant measures to `η`-invariant
measures. A kernel whose rows have a symmetric density with respect to `π` satisfies detailed
balance. Detailed balance with respect to any `π` carries a law `f · π` to the law with the averaged
density; when `π` is finite, it also makes the averaging operator of a Markov kernel symmetric on
`L²(π)`.

On a finite space, a finite invariant measure also satisfies the balance equation in real masses,
`∑ x, π.real {x} * (κ x).real {y} = π.real {y}`. Summed against weights `w` on the target
states, this gives `∑ x, ∑ y, w y * π.real {x} * (κ x).real {y} = ∑ y, w y * π.real {y}`; for a
Markov kernel, weights on the starting states are preserved in the same way, since the rows sum
to `1`.

For kernels given by transition weights, `Kernel.ofPMF p`, and laws given by a probability
mass function, the same criteria are stated in terms of the weights alone. The criterion for
detailed balance then also holds on an uncountable discrete measurable space, for a counting measure
weighted by any function with values in `[0, ∞]`. The finite row-vector and symmetric-matrix forms
are in `TauCeti.Probability.Kernel.Matrix.Invariance`.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.id`, `ProbabilityTheory.Kernel.Invariant.zero`,
  `ProbabilityTheory.Kernel.Invariant.smul`, `ProbabilityTheory.Kernel.Invariant.add`:
  invariance under `Kernel.id` and closure of `κ`-invariant measures under `0`, scalar
  multiples, and binary sums.
* `ProbabilityTheory.Kernel.IsReversible.smul`: detailed balance passes to scalar multiples of
  the measure.
* `ProbabilityTheory.Kernel.invariant_const`: a probability measure is invariant under the
  constant kernel with that measure as its rows.
* `ProbabilityTheory.Kernel.invariant_iff_of_apply_eq_smul_dirac_add_smul`: a kernel that
  stays put with weight `a` and otherwise moves by `κ` has the same finite invariant measures
  as `κ`.
* `ProbabilityTheory.Kernel.Invariant.smul_apply_le` and
  `ProbabilityTheory.Kernel.Invariant.integrable_apply`: an invariant measure dominates each row of
  the kernel weighted by the mass of its state, so a function integrable for the measure is
  integrable for every row at a state of positive mass.
* `ProbabilityTheory.Kernel.Invariant.integral_integral` and
  `ProbabilityTheory.Kernel.Invariant.eLpNorm_integral_le_eLpNorm`: averaging against a kernel
  preserves the integrals of an invariant measure and contracts its `L^p` seminorms for
  `1 ≤ p`.
* `ProbabilityTheory.Kernel.Invariant.map_of_map_apply`: a measurable map intertwining two
  kernels transports invariant measures.
* `ProbabilityTheory.Kernel.invariant_iff_singleton`: invariance as a balance equation at
  each state.
* `ProbabilityTheory.Kernel.Invariant.sum_measureReal_mul_measureReal`: on a finite space, the
  balance equation of a finite invariant measure in real masses.
* `ProbabilityTheory.Kernel.Invariant.sum_sum_mul_measureReal_right` and
  `ProbabilityTheory.Kernel.sum_sum_mul_measureReal_left`: weighted sums over the transitions
  of an invariant measure and of a Markov kernel.
* `ProbabilityTheory.Kernel.isReversible_iff_map_swap_compProd_eq`: detailed balance as
  symmetry of the two-time law under exchanging coordinates.
* `ProbabilityTheory.Kernel.IsReversible.measurePreserving_swap`: under detailed balance,
  exchanging the coordinates preserves the two-time law.
* `ProbabilityTheory.Kernel.isReversible_iff_on_disjoint`: detailed balance can be checked on
  disjoint measurable sets.
* `ProbabilityTheory.Kernel.isReversible_id`, `ProbabilityTheory.Kernel.isReversible_zero`: every
  measure satisfies detailed balance for the identity kernel and for the zero kernel.
* `ProbabilityTheory.Kernel.isReversible_const`: every measure satisfies detailed balance for the
  constant kernel with that measure as its rows.
* `ProbabilityTheory.Kernel.isReversible_of_ae_eq_withDensity`: a kernel whose rows have a
  symmetric density with respect to `π` satisfies detailed balance with respect to `π`.
* `ProbabilityTheory.Kernel.IsReversible.withDensity_bind`: under detailed balance, the law
  `f · π` moves to the law whose density is `f` averaged against the kernel.
* `ProbabilityTheory.Kernel.IsReversible.withDensity_ofReal_bind`: the same for a Markov kernel and
  an integrable, almost everywhere nonnegative real density.
* `ProbabilityTheory.Kernel.IsReversible.setLIntegral_comp`: under detailed balance, the mass
  moving from `A` into `B` by a step of `κ` and then a step of `η` is the integral of
  `κ x A * η x B`.
* `ProbabilityTheory.Kernel.IsReversible.mul_of_commute`,
  `ProbabilityTheory.Kernel.IsReversible.pow` and `ProbabilityTheory.Kernel.IsReversible.sum`:
  detailed balance passes to the product of two commuting kernels, to every power of a kernel and to
  countable sums of kernels.
* `ProbabilityTheory.Kernel.IsReversible.measure_singleton_mul_apply` and
  `ProbabilityTheory.Kernel.IsReversible.measure_singleton_mul_apply_singleton`: detailed balance
  between a state and a measurable set, and between any two states, on a space that may be
  uncountable.
* `ProbabilityTheory.Kernel.IsReversible.tsum_apply_singleton`: under detailed balance with respect
  to a measure that charges every state, the rows of the kernel are carried by their atoms, on a
  space with measurable points that may be uncountable. For the row at `x` it is enough that the
  measure charges `x` and the states that move to `x`.
* `ProbabilityTheory.Kernel.IsReversible.measure_singleton_mul_tsum_pow_apply_singleton`: detailed
  balance passes to the Green function `∑' n, (κ ^ n) x {y}`, the expected number of visits to `y`
  of the chain started at `x`.
* `ProbabilityTheory.Kernel.IsReversible.integral_mul_integral_comm`: a Markov kernel satisfying
  detailed balance with respect to a finite measure `π` is symmetric on `L²(π)`.
* `ProbabilityTheory.Kernel.Invariant.compProd_prod_compl_comm`: for an invariant finite measure
  `π` of a Markov kernel `κ`, the edge measure `π ⊗ₘ κ` gives the transitions out of a measurable
  set the same mass as the transitions into it.
* `ProbabilityTheory.Kernel.invariant_withDensity_count_iff` and
  `ProbabilityTheory.Kernel.isReversible_withDensity_count_iff`: invariance and detailed balance,
  state by state, for a kernel whose rows are carried by their atoms and a weighted counting
  measure, on a space with measurable points that may be uncountable.
* `ProbabilityTheory.Kernel.isReversible_iff_singleton`: detailed balance as equality of the
  two directed fluxes between each pair of states.
* `ProbabilityTheory.Kernel.invariant_deterministic_equiv_iff`: the deterministic kernel of a
  bijection leaves a measure invariant exactly when the bijection preserves the singleton masses.
* `ProbabilityTheory.Kernel.isReversible_deterministic_iff`: a deterministic kernel satisfies
  detailed balance exactly when its map is a mass-preserving involution on the support of the
  measure.
* `ProbabilityTheory.Kernel.invariant_ofPMF_withDensity_count_iff` and
  `ProbabilityTheory.Kernel.isReversible_ofPMF_withDensity_count_iff`: invariance and detailed
  balance, state by state, for transition weights and a weighted counting measure, on a discrete
  measurable space that may be uncountable.
* `ProbabilityTheory.Kernel.invariant_ofPMF_toMeasure_iff` and
  `ProbabilityTheory.Kernel.isReversible_ofPMF_toMeasure_iff`: the same criteria for
  transition weights and a probability mass function.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §§1.7 and 1.9.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

section Basic

variable {α : Type*} [MeasurableSpace α]

/-- Every measure is invariant under the identity kernel. -/
@[simp]
theorem Invariant.id (μ : Measure α) : Kernel.id.Invariant μ :=
  Measure.id_comp

/-- The zero measure is invariant under every kernel. -/
@[simp]
theorem Invariant.zero (κ : Kernel α α) : κ.Invariant 0 :=
  Measure.bind_zero_left κ

/-- A probability measure `μ` is invariant under the constant kernel all of whose rows are `μ`,
the kernel of independent draws from `μ`. -/
@[simp]
theorem invariant_const (μ : Measure α) [IsProbabilityMeasure μ] :
    (Kernel.const α μ).Invariant μ := by
  rw [Invariant, Measure.const_comp, measure_univ, one_smul]

/-- Scalar multiples of a `κ`-invariant measure remain `κ`-invariant. -/
theorem Invariant.smul {κ : Kernel α α} {μ : Measure α} (h : κ.Invariant μ) (c : ℝ≥0∞) :
    κ.Invariant (c • μ) := by
  rw [Invariant, Measure.comp_smul, h.def]

/-- The sum of two `κ`-invariant measures is `κ`-invariant. -/
theorem Invariant.add {κ : Kernel α α} {μ ν : Measure α}
    (hμ : κ.Invariant μ) (hν : κ.Invariant ν) :
    κ.Invariant (μ + ν) := by
  rw [Invariant, Measure.comp_add, hμ.def, hν.def]

/-- Detailed balance with respect to `π` gives detailed balance with respect to every scalar
multiple of `π`, in particular with respect to a normalization of `π`. -/
theorem IsReversible.smul {κ : Kernel α α} {π : Measure α} (h : κ.IsReversible π) (c : ℝ≥0∞) :
    κ.IsReversible (c • π) := fun A B hA hB ↦ by
  rw [Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, h hA hB]

/-- A kernel `η` that stays put with weight `a` and otherwise moves by `κ` with weight `b`, where
`a + b = 1` and `b ≠ 0`, has the same finite invariant measures as `κ`. For `a = b = 1 / 2`,
`η` is the lazy version of `κ`. -/
theorem invariant_iff_of_apply_eq_smul_dirac_add_smul {κ η : Kernel α α} {a b : ℝ≥0∞}
    (hab : a + b = 1) (hb : b ≠ 0) (hη : ∀ x, η x = a • Measure.dirac x + b • κ x)
    {μ : Measure α} [IsFiniteMeasure μ] : η.Invariant μ ↔ κ.Invariant μ := by
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  rw [Invariant, Invariant, Measure.ext_iff, Measure.ext_iff]
  refine forall₂_congr fun s hs => ?_
  -- One step of `η` keeps the fraction `a` of the mass of `s` and moves the rest by `κ`.
  have hstep : (η ∘ₘ μ) s = a * μ s + b * (κ ∘ₘ μ) s := by
    simp only [Measure.bind_apply hs η.aemeasurable, Measure.bind_apply hs κ.aemeasurable, hη,
      add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    rw [lintegral_add_left ((measurable_one.indicator hs).const_mul a),
      lintegral_const_mul _ (measurable_one.indicator hs), lintegral_indicator_one hs,
      lintegral_const_mul _ (κ.measurable_coe hs)]
  calc (η ∘ₘ μ) s = μ s ↔ a * μ s + b * (κ ∘ₘ μ) s = a * μ s + b * μ s := by
        rw [hstep, ← add_mul, hab, one_mul]
    _ ↔ (κ ∘ₘ μ) s = μ s := by
        rw [ENNReal.add_right_inj (ENNReal.mul_ne_top ha (measure_ne_top μ s)),
          ENNReal.mul_right_inj hb hb']

/-- Detailed balance for a finite kernel is equivalent to symmetry of its two-time law.
No standard Borel or measurable-singleton assumption is needed. -/
theorem isReversible_iff_map_swap_compProd_eq {κ : Kernel α α} [IsFiniteKernel κ]
    {π : Measure α} [IsFiniteMeasure π] :
    κ.IsReversible π ↔ (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ := by
  rw [IsReversible, Measure.ext_prod_iff]
  refine forall₂_congr fun A B => forall₂_congr fun hA hB => ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB, eq_comm]

/-- Under detailed balance for a finite kernel and a finite measure, exchanging the coordinates
preserves the two-time law `π ⊗ₘ κ`. -/
theorem IsReversible.measurePreserving_swap {κ : Kernel α α} [IsFiniteKernel κ]
    {π : Measure α} [IsFiniteMeasure π] (h : κ.IsReversible π) :
    MeasurePreserving Prod.swap (π ⊗ₘ κ) (π ⊗ₘ κ) :=
  ⟨measurable_swap, isReversible_iff_map_swap_compProd_eq.1 h⟩

/-- **An invariant measure dominates its weighted rows.** If `μ` is `κ`-invariant, then
`μ {x} • κ x ≤ μ` for every state `x`: the mass that `μ` gives to a set includes the part that
flows into it from `x` in one step. -/
theorem Invariant.smul_apply_le {κ : Kernel α α} {μ : Measure α} (h : κ.Invariant μ) (x : α) :
    μ {x} • κ x ≤ μ := fun s => by
  simpa only [smul_apply, smul_eq_mul, h.def] using
    Measure.singleton_mul_apply_le_bind_apply μ κ.measurable.aemeasurable x (s := s)

/-- **Integrability for an invariant measure passes to the rows.** If `μ` is `κ`-invariant, a
function integrable for `μ` is integrable for the row `κ x` at every state `x` of positive
`μ`-mass. When that mass is infinite, such a function vanishes almost everywhere for `κ x`. -/
theorem Invariant.integrable_apply {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {κ : Kernel α α} {μ : Measure α} (h : κ.Invariant μ) {x : α} (hx : μ {x} ≠ 0) {f : α → ε}
    (hf : Integrable f μ) : Integrable f (κ x) := by
  have hle := hf.mono_measure (h.smul_apply_le x)
  refine ⟨hle.1.mono_ac (Measure.absolutelyContinuous_smul hx), ?_⟩
  have hfin := hle.2
  rw [HasFiniteIntegral, lintegral_smul_measure] at hfin
  exact ENNReal.lt_top_of_mul_ne_top_right hfin.ne hx

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Kernel α α} {μ : Measure α}
  {f : α → E}

/-- Averaging against a kernel preserves the integral with respect to an invariant measure. -/
theorem Invariant.integral_integral (h : κ.Invariant μ) (hf : Integrable f μ) :
    ∫ x, ∫ y, f y ∂κ x ∂μ = ∫ x, f x ∂μ := by
  rw [← Measure.integral_bind κ.measurable.aemeasurable (by rwa [h.def]), h.def]

/-- Averaging against a Markov kernel is a contraction of `L^p(μ)` for `1 ≤ p ≤ ∞` when `μ` is
invariant under the kernel. -/
theorem Invariant.eLpNorm_integral_le_eLpNorm [IsMarkovKernel κ] (h : κ.Invariant μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, f y ∂κ x) p μ ≤ eLpNorm f p μ := by
  -- Every component has mass `1`, so the mixture bound has constant factor `1`.
  have := Measure.eLpNorm_integral_bind_le (μ := μ) (f := f) hp (c := 1)
    κ.measurable.aemeasurable (ae_of_all _ fun x ↦ by simp)
  rwa [h.def, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at this

end Integral

/-- A kernel is reversible if and only if it satisfies detailed balance between disjoint
measurable sets. This criterion applies to any reference measure. -/
theorem isReversible_iff_on_disjoint {κ : Kernel α α} {π : Measure α} :
    κ.IsReversible π ↔ ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∫⁻ x in A, κ x B ∂π = ∫⁻ x in B, κ x A ∂π := by
  refine ⟨fun h _ _ hA hB _ ↦ h hA hB, fun h A B hA hB ↦ ?_⟩
  -- Split both the source and destination into the common part and their differences.
  have split {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ∫⁻ x in S, κ x T ∂π =
        ((∫⁻ x in S ∩ T, κ x (T ∩ S) ∂π) + (∫⁻ x in S ∩ T, κ x (T \ S) ∂π)) +
        ((∫⁻ x in S \ T, κ x (T ∩ S) ∂π) + (∫⁻ x in S \ T, κ x (T \ S) ∂π)) := by
    rw [← lintegral_inter_add_sdiff _ S hT]
    have splitTarget (x : α) : κ x T = κ x (T ∩ S) + κ x (T \ S) :=
      (measure_inter_add_sdiff T hS).symm
    simp_rw [splitTarget, lintegral_add_left (κ.measurable_coe (hT.inter hS))]
  have hAB : Disjoint (A \ B) (B \ A) :=
    Set.disjoint_sdiff_left.mono_right Set.sdiff_subset
  have hAI : Disjoint (A \ B) (A ∩ B) :=
    Set.disjoint_sdiff_left.mono_right Set.inter_subset_right
  have hIB : Disjoint (A ∩ B) (B \ A) :=
    Set.disjoint_sdiff_right.mono_left Set.inter_subset_left
  rw [split hA hB, split hB hA, Set.inter_comm B A,
    h (hA.inter hB) (hB.diff hA) hIB, h (hA.diff hB) (hA.inter hB) hAI,
    h (hA.diff hB) (hB.diff hA) hAB]
  ac_rfl

/-- For an invariant finite measure `π` of a Markov kernel `κ`, the edge measure `π ⊗ₘ κ` gives
the transitions out of a measurable set `A` the same mass as the transitions into it. -/
theorem Invariant.compProd_prod_compl_comm {κ : Kernel α α} [IsMarkovKernel κ] {π : Measure α}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) {A : Set α} (hA : MeasurableSet A) :
    (π ⊗ₘ κ) (A ×ˢ Aᶜ) = (π ⊗ₘ κ) (Aᶜ ×ˢ A) := by
  have hout : (π ⊗ₘ κ) (A ×ˢ A) + (π ⊗ₘ κ) (A ×ˢ Aᶜ) = π A := by
    rw [← measure_union (Set.disjoint_prod.2 (.inr disjoint_compl_right)) (hA.prod hA.compl),
      ← Set.prod_union, Set.union_compl_self, Measure.compProd_apply_prod hA .univ]
    simp
  have hin : (π ⊗ₘ κ) (A ×ˢ A) + (π ⊗ₘ κ) (Aᶜ ×ˢ A) = π A := by
    rw [← measure_union (Set.disjoint_prod.2 (.inl disjoint_compl_right)) (hA.compl.prod hA),
      ← Set.union_prod, Set.union_compl_self, Set.univ_prod, ← Measure.snd_apply hA,
      Measure.snd_compProd, hπ.def]
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 (hout.trans hin.symm)

/-- A measurable map `f` that sends every row `κ x` to the row `η (f x)` sends `κ`-invariant
measures to `η`-invariant measures. -/
theorem Invariant.map_of_map_apply {β : Type*} [MeasurableSpace β] {κ : Kernel α α}
    {η : Kernel β β} {μ : Measure α} {f : α → β} (hf : Measurable f)
    (h : ∀ x, (κ x).map f = η (f x)) (hμ : κ.Invariant μ) : η.Invariant (μ.map f) := by
  rw [Invariant, Measure.bind_map hf.aemeasurable η.aemeasurable]
  simp_rw [← h]
  rw [← Measure.map_bind κ.aemeasurable hf.aemeasurable, hμ]

/-- Every measure satisfies detailed balance for the identity kernel. -/
@[simp]
theorem isReversible_id (π : Measure α) : Kernel.id.IsReversible π := by
  intro A B hA hB
  simp only [Kernel.id_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB,
    lintegral_indicator_one hA, lintegral_indicator_one hB, Measure.restrict_apply hA,
    Measure.restrict_apply hB, Set.inter_comm]

/-- Every measure satisfies detailed balance for the zero kernel: both fluxes vanish. -/
@[simp]
theorem isReversible_zero (π : Measure α) : (0 : Kernel α α).IsReversible π := fun _ _ _ _ => by
  simp

/-- Every measure `μ` satisfies detailed balance for the constant kernel all of whose rows are `μ`:
the flux from `A` to `B` is `μ A * μ B`. -/
@[simp]
theorem isReversible_const (μ : Measure α) : (Kernel.const α μ).IsReversible μ := fun _ _ _ _ => by
  simp only [Kernel.const_apply, MeasureTheory.setLIntegral_const, mul_comm]

/-- A kernel whose rows have a symmetric density with respect to `π`, `κ x = π.withDensity (k x)`
for `π`-almost every `x` with `k x y = k y x`, satisfies detailed balance with respect to `π`. -/
theorem isReversible_of_ae_eq_withDensity {κ : Kernel α α} {π : Measure α} [SFinite π]
    {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) (hsymm : ∀ x y, k x y = k y x)
    (hκ : ∀ᵐ x ∂π, κ x = π.withDensity (k x)) : κ.IsReversible π := by
  -- Both fluxes are the integral of `k` over the product of the two sets, by Tonelli's theorem.
  have hflux {A B : Set α} (hB : MeasurableSet B) :
      ∫⁻ x in A, κ x B ∂π = ∫⁻ x in A, ∫⁻ y in B, k x y ∂π ∂π :=
    lintegral_congr_ae (ae_restrict_of_ae (hκ.mono fun x hx ↦ by
      simp only [hx, withDensity_apply _ hB]))
  intro A B hA hB
  rw [hflux hB, hflux hA, lintegral_lintegral_swap hk.aemeasurable]
  exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ hsymm x y

/-- Under a kernel satisfying detailed balance with respect to a measure `π`, the law `f · π` moves
to `(x ↦ ∫⁻ y, f y ∂κ x) · π`: the density is averaged against the kernel. Neither the measure nor
the kernel need be finite. -/
theorem IsReversible.withDensity_bind {κ : Kernel α α} {π : Measure α} (h : κ.IsReversible π)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (π.withDensity f).bind κ = π.withDensity fun x ↦ ∫⁻ y, f y ∂κ x := by
  ext B hB
  have hκB := κ.measurable_coe hB
  rw [Measure.bind_apply hB κ.aemeasurable, withDensity_apply _ hB,
    lintegral_withDensity_eq_lintegral_mul _ hf hκB]
  simp only [Pi.mul_apply]
  have hmul {g : α → ℝ≥0∞} (hg : Measurable g) : Measurable fun x ↦ g x * κ x B := hg.mul hκB
  -- For the indicator of a set this is detailed balance; both sides are linear and continuous
  -- along increasing sequences in `f`.
  refine Measurable.ennreal_induction (motive := fun f ↦
    ∫⁻ x, f x * κ x B ∂π = ∫⁻ x in B, ∫⁻ y, f y ∂κ x ∂π) (fun c A hA ↦ ?_)
    (fun f g _ hf _ ihf ihg ↦ ?_) (fun f hf hmono ih ↦ ?_) hf
  · simp_rw [← Set.indicator_mul_left A (fun _ ↦ c) fun x ↦ κ x B, lintegral_indicator_const hA]
    rw [lintegral_indicator hA, lintegral_const_mul _ hκB,
      lintegral_const_mul _ (κ.measurable_coe hA), h hA hB]
  · simp only [Pi.add_apply, add_mul]
    simp_rw [lintegral_add_left hf]
    rw [lintegral_add_left (hmul hf), lintegral_add_left hf.lintegral_kernel, ihf, ihg]
  · simp only [ENNReal.iSup_mul]
    simp_rw [lintegral_iSup hf hmono]
    rw [lintegral_iSup (fun n ↦ hmul (hf n)) fun _ _ hnm x ↦ mul_le_mul_left (hmono hnm x) _,
      lintegral_iSup (fun n ↦ (hf n).lintegral_kernel) fun _ _ hnm x ↦ lintegral_mono (hmono hnm)]
    exact iSup_congr ih

/-- Under detailed balance of `κ` with respect to `π`, the mass moving from a measurable set `A`
into a measurable set `B` by a step of `κ` followed by a step of any kernel `η` is the integral of
`κ x A * η x B` over the intermediate state `x`. -/
theorem IsReversible.setLIntegral_comp {β : Type*} [MeasurableSpace β] {κ : Kernel α α}
    {π : Measure α} (h : κ.IsReversible π) (η : Kernel α β) {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, (η ∘ₖ κ) x B ∂π = ∫⁻ x, κ x A * η x B ∂π := by
  have hηB := η.measurable_coe hB
  simp_rw [Kernel.comp_apply' _ _ _ hB]
  rw [← withDensity_apply _ hA, ← h.withDensity_bind hηB, Measure.bind_apply hA κ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hηB (κ.measurable_coe hA)]
  simp_rw [Pi.mul_apply, mul_comm]

/-- The product of two commuting kernels satisfying detailed balance with respect to a measure
satisfies detailed balance with respect to the same measure. Neither finiteness of the measure nor
the Markov property of the kernels is needed. -/
theorem IsReversible.mul_of_commute {κ η : Kernel α α} {π : Measure α} (hκ : κ.IsReversible π)
    (hη : η.IsReversible π) (hcomm : Commute κ η) : (κ * η).IsReversible π := by
  intro A B hA hB
  -- Both fluxes are the integral of `η x A * κ x B`, by detailed balance for `η` and, in the other
  -- direction, for `κ`.
  calc ∫⁻ x in A, (κ * η) x B ∂π = ∫⁻ x, η x A * κ x B ∂π := by
        rw [mul_def, hη.setLIntegral_comp _ hA hB]
    _ = ∫⁻ x in B, (κ * η) x A ∂π := by
        rw [hcomm.eq, mul_def, hκ.setLIntegral_comp _ hB hA]
        simp only [mul_comm]

/-- Every power of a kernel satisfying detailed balance with respect to a measure satisfies detailed
balance with respect to the same measure. Neither finiteness of the measure nor the Markov property
of the kernel is needed. -/
theorem IsReversible.pow {κ : Kernel α α} {π : Measure α} (h : κ.IsReversible π) (n : ℕ) :
    (κ ^ n).IsReversible π := by
  induction n with
  | zero => rw [pow_zero, one_def]; exact isReversible_id π
  | succ n ih => rw [pow_succ]; exact ih.mul_of_commute h (.pow_self κ n)

/-- A countable sum of kernels satisfying detailed balance with respect to a measure satisfies
detailed balance with respect to the same measure. -/
theorem IsReversible.sum {ι : Type*} [Countable ι] {κ : ι → Kernel α α} {π : Measure α}
    (h : ∀ i, (κ i).IsReversible π) : (Kernel.sum κ).IsReversible π := by
  intro A B hA hB
  simp_rw [Kernel.sum_apply' _ _ hB, Kernel.sum_apply' _ _ hA]
  rw [lintegral_tsum fun i => ((κ i).measurable_coe hB).aemeasurable,
    lintegral_tsum fun i => ((κ i).measurable_coe hA).aemeasurable]
  exact tsum_congr fun i => h i hA hB

/-- If a kernel `κ` satisfies detailed balance with respect to a measure `π`, then for every state
`x` and every measurable set `B` the flux `π {x} * κ x B` from `x` to `B` equals the flux from `B`
to `x`. The space may be uncountable. -/
theorem IsReversible.measure_singleton_mul_apply [MeasurableSingletonClass α] {κ : Kernel α α}
    {π : Measure α} (h : κ.IsReversible π) (x : α) {B : Set α} (hB : MeasurableSet B) :
    π {x} * κ x B = ∫⁻ y in B, κ y {x} ∂π := by
  rw [← h (measurableSet_singleton x) hB, lintegral_singleton, mul_comm]

/-- If a kernel `κ` satisfies detailed balance with respect to a measure `π`, then for every two
states `x` and `y` the flux `π {x} * κ x {y}` from `x` to `y` equals the flux from `y` to `x`. The
space may be uncountable. -/
theorem IsReversible.measure_singleton_mul_apply_singleton [MeasurableSingletonClass α]
    {κ : Kernel α α} {π : Measure α} (h : κ.IsReversible π) (x y : α) :
    π {x} * κ x {y} = π {y} * κ y {x} := by
  rw [h.measure_singleton_mul_apply x (measurableSet_singleton y), lintegral_singleton, mul_comm]

/-- **Detailed balance for the Green function.** Let a kernel `κ` be reversible with respect to a
measure `π`. Then `π {x}` times the expected number of visits to `y` from `x` equals `π {y}` times
the expected number of visits to `x` from `y`, counting time zero. Both sides may be infinite, and
the space may be uncountable. -/
theorem IsReversible.measure_singleton_mul_tsum_pow_apply_singleton [MeasurableSingletonClass α]
    {κ : Kernel α α} {π : Measure α} (h : κ.IsReversible π) (x y : α) :
    π {x} * ∑' n, (κ ^ n) x {y} = π {y} * ∑' n, (κ ^ n) y {x} := by
  simpa only [Kernel.sum_apply' (fun n => κ ^ n) _ (measurableSet_singleton _)] using
    (IsReversible.sum fun n => h.pow n).measure_singleton_mul_apply_singleton x y

/-- On a space with measurable points, let a kernel `κ` satisfy detailed balance with respect to a
measure that charges the state `x` and every state from which `κ` moves to `x` with positive mass.
Then the masses `κ x {y}` of the states add up to the total mass of the row of `κ` at `x`. The space
may be uncountable. -/
theorem IsReversible.tsum_apply_singleton [MeasurableSingletonClass α] {κ : Kernel α α}
    {π : Measure α} (h : κ.IsReversible π) {x : α} (hx : π {x} ≠ 0)
    (h0 : ∀ y, κ y {x} ≠ 0 → π {y} ≠ 0) : ∑' y, κ x {y} = κ x Set.univ := by
  by_cases htop : ∑' y, κ x {y} = ∞
  · -- The points are disjoint, so the whole row has at least the mass `∞` of its atoms.
    refine htop.trans (top_le_iff.1 (htop.symm.trans_le ?_)).symm
    exact tsum_measure_le_measure_univ (fun y => (measurableSet_singleton y).nullMeasurableSet)
      fun _ _ hyz => (Set.disjoint_singleton.2 hyz).aedisjoint
  -- Otherwise the row at `x` has countably many atoms.
  have hS : (Function.support fun y => κ x {y}).Countable :=
    Summable.countable_support_ennreal htop
  -- A state `y` that is not an atom of this row does not step to `x`, by detailed balance. So there
  -- is no flux between `x` and the set of these states.
  have hzero : Set.EqOn (fun y => κ y {x}) (fun _ => 0) (Function.support fun y => κ x {y})ᶜ := by
    intro y hy
    have hxy := h.measure_singleton_mul_apply_singleton x y
    rw [Function.notMem_support.1 hy, mul_zero] at hxy
    exact by_contra fun hne => mul_ne_zero (h0 y hne) hne hxy.symm
  have hflux := h.measure_singleton_mul_apply x hS.measurableSet.compl
  rw [setLIntegral_congr_fun hS.measurableSet.compl hzero, lintegral_zero] at hflux
  calc ∑' y, κ x {y} = ∑' y : Function.support fun y => κ x {y}, κ x {(y : α)} :=
        (tsum_subtype_support fun y => κ x {y}).symm
    _ = κ x (Function.support fun y => κ x {y}) := by
        simpa using tsum_measure_preimage_singleton (μ := κ x) hS (f := id)
          fun _ _ => measurableSet_singleton _
    _ = κ x Set.univ := by
        rw [← measure_add_measure_compl hS.measurableSet,
          (mul_eq_zero.1 hflux).resolve_left hx, add_zero]

/-- Under a Markov kernel satisfying detailed balance with respect to a measure `π`, the
law `f · π`, for an integrable `f` that is almost everywhere nonnegative, moves to
`(x ↦ ∫ y, f y ∂κ x) · π`: the real density is averaged against the kernel. -/
theorem IsReversible.withDensity_ofReal_bind {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} (h : κ.IsReversible π) {f : α → ℝ}
    (hf : Integrable f π) (hf0 : 0 ≤ᵐ[π] f) :
    (π.withDensity fun x ↦ ENNReal.ofReal (f x)).bind κ =
      π.withDensity fun x ↦ ENNReal.ofReal (∫ y, f y ∂κ x) := by
  have hinv : κ ∘ₘ π = π := h.invariant.def
  -- Replace `f` by a measurable version, which agrees with it on almost every row of the kernel.
  set f' := hf.aestronglyMeasurable.mk f
  have hf' : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[π] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hrows : ∀ᵐ x ∂π, f =ᵐ[κ x] f' := Measure.ae_ae_of_ae_comp (by rwa [hinv])
  have hrows0 : ∀ᵐ x ∂π, 0 ≤ᵐ[κ x] f := Measure.ae_ae_of_ae_comp (by rwa [hinv])
  have hint : ∀ᵐ x ∂π, Integrable f (κ x) :=
    ((Measure.integrable_comp_iff (by rw [hinv]; exact hf.aestronglyMeasurable)).1
      (by rwa [hinv])).1
  have hae' : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[π] fun x ↦ ENNReal.ofReal (f' x) :=
    hae.mono fun x hx ↦ by simp only [hx]
  rw [withDensity_congr_ae hae', h.withDensity_bind hf'.measurable.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [hrows, hrows0, hint] with x hx hx0 hxi
  rw [ofReal_integral_eq_lintegral_ofReal hxi hx0]
  exact lintegral_congr_ae (hx.mono fun y hy ↦ by simp only [hy])

/-- A Markov kernel satisfying detailed balance with respect to a finite measure `π` is symmetric
on `L²(π)`: `∫ f · Kg dπ = ∫ g · Kf dπ`, where `Kf x = ∫ y, f y ∂κ x`. -/
theorem IsReversible.integral_mul_integral_comm {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} [IsFiniteMeasure π] (h : κ.IsReversible π) {f g : α → ℝ}
    (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    ∫ x, f x * ∫ y, g y ∂κ x ∂π = ∫ x, g x * ∫ y, f y ∂κ x ∂π := by
  -- The two-time law has both marginals equal to `π`, so it pairs `L²(π)` functions of the two
  -- coordinates into an integrable product.
  have hrepr {u v : α → ℝ} (hu : MemLp u 2 π) (hv : MemLp v 2 π) :
      ∫ x, u x * ∫ y, v y ∂κ x ∂π = ∫ p, u p.1 * v p.2 ∂(π ⊗ₘ κ) := by
    have hu' : MemLp (fun p : α × α ↦ u p.1) 2 (π ⊗ₘ κ) :=
      MemLp.comp_of_map (by rwa [← Measure.fst, Measure.fst_compProd]) measurable_fst.aemeasurable
    have hv' : MemLp (fun p : α × α ↦ v p.2) 2 (π ⊗ₘ κ) :=
      MemLp.comp_of_map (by rwa [← Measure.snd, Measure.snd_compProd, h.invariant.def])
        measurable_snd.aemeasurable
    rw [Measure.integral_compProd (f := fun p : α × α ↦ u p.1 * v p.2)
      (hu'.integrable_mul hv')]
    simp_rw [integral_const_mul]
  rw [hrepr hf hg, hrepr hg hf,
    ← h.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- Pushing a reversible measure forward along a measurable map `f` intertwining the rows
`(κ x).map f = η (f x)` produces a measure with respect to which `η` is reversible. -/
theorem IsReversible.map_of_map_apply {β : Type*} [MeasurableSpace β] {κ : Kernel α α}
    {η : Kernel β β} {π : Measure α} (hrev : κ.IsReversible π) {f : α → β} (hf : Measurable f)
    (h : ∀ x, (κ x).map f = η (f x)) :
    η.IsReversible (π.map f) := by
  intro A B hA hB
  rw [setLIntegral_map hA (η.measurable_coe hB) hf,
    setLIntegral_map hB (η.measurable_coe hA) hf]
  have hrow (C : Set β) (hC : MeasurableSet C) (x : α) : η (f x) C = κ x (f ⁻¹' C) := by
    rw [← h x, Measure.map_apply hf hC]
  simp_rw [hrow B hB, hrow A hA]
  exact hrev (hf hA) (hf hB)

/-- On a space with measurable points, possibly uncountable, let every row of the kernel `κ` be
carried by its atoms. Then counting measure weighted by `w` is invariant under `κ` exactly when
`∑' x, w x * κ x {y} = w y` for every state `y`. The weight `w` need not be measurable. -/
theorem invariant_withDensity_count_iff [MeasurableSingletonClass α] {κ : Kernel α α}
    {w : α → ℝ≥0∞} (hκ : ∀ x (B : Set α), MeasurableSet B → κ x B = ∑' y : B, κ x {(y : α)}) :
    κ.Invariant (Measure.count.withDensity w) ↔ ∀ y, ∑' x, w x * κ x {y} = w y := by
  -- One step of the kernel leads from the density `w` to the density `∑' x, w x * κ x {y}`.
  have hstep : κ ∘ₘ Measure.count.withDensity w =
      Measure.count.withDensity fun y => ∑' x, w x * κ x {y} := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_count, ← tsum_subtype, count_withDensity, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hκ _ s hs,
      ← ENNReal.tsum_mul_left]
    exact tsum_comm
  rw [Invariant, hstep]
  refine ⟨fun h y => ?_, fun h => congrArg _ (funext h)⟩
  simpa only [count_withDensity, Measure.sum_smul_dirac_singleton] using DFunLike.congr_fun h {y}

/-- On a space with measurable points, possibly uncountable, let every row of the kernel `κ` be
carried by its atoms. Then `κ` is reversible with respect to counting measure weighted by `w`
exactly when `w x * κ x {y} = w y * κ y {x}` for every two states `x` and `y`. The weight `w` need
not be measurable. -/
theorem isReversible_withDensity_count_iff [MeasurableSingletonClass α] {κ : Kernel α α}
    {w : α → ℝ≥0∞} (hκ : ∀ x (B : Set α), MeasurableSet B → κ x B = ∑' y : B, κ x {(y : α)}) :
    κ.IsReversible (Measure.count.withDensity w) ↔ ∀ x y, w x * κ x {y} = w y * κ y {x} := by
  refine ⟨fun h x y => ?_, fun h A B hA hB => ?_⟩
  · simpa only [count_withDensity, Measure.sum_smul_dirac_singleton] using
      h.measure_singleton_mul_apply_singleton x y
  -- The flux from `A` to `B` is the double sum of the fluxes between their states.
  have hflux {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in A, κ x B ∂(Measure.count.withDensity w) =
        ∑' x : A, ∑' y : B, w x * κ x {(y : α)} := by
    simp only [ENNReal.tsum_mul_left, ← hκ _ B hB]
    rw [count_withDensity]
    exact setLIntegral_sum_smul_dirac w id _ hA
  rw [hflux hA hB, hflux hB hA, tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => h x y

end Basic

section Countable

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

/-- On a countable space, a measure is invariant under a kernel exactly when each state
receives, from all states together, precisely its own mass. Neither finiteness of the
measure nor the Markov property of the kernel is needed. -/
theorem invariant_iff_singleton {κ : Kernel α α} {π : Measure α} :
    κ.Invariant π ↔ ∀ y, ∑' x, π {x} * κ x {y} = π {y} := by
  rw [Invariant, Measure.ext_iff_singleton]
  refine forall_congr' fun y => ?_
  rw [Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_countable']
  simp_rw [mul_comm]

/-- On a countable space, a kernel satisfies detailed balance with respect to a measure
exactly when, for every two states, the flux `π {x} * κ x {y}` from `x` to `y` equals the
flux from `y` to `x`. Neither finiteness of the measure nor the Markov property of the
kernel is needed. -/
theorem isReversible_iff_singleton {κ : Kernel α α} {π : Measure α} :
    κ.IsReversible π ↔ ∀ x y, π {x} * κ x {y} = π {y} * κ y {x} := by
  -- Every measure on a countable space is counting measure weighted by its point masses.
  have h := isReversible_withDensity_count_iff (κ := κ) (w := fun x => π {x})
    fun x B hB => ((tsum_subtype B fun y => κ x {y}).trans <|
      Measure.tsum_indicator_apply_singleton (κ x) B hB).symm
  rwa [count_withDensity, π.sum_smul_dirac] at h

/-- On a countable space, the deterministic kernel of a bijection `e` leaves `π` invariant exactly
when `e` preserves the singleton masses, `π {e x} = π {x}` for every state `x`. -/
@[simp]
theorem invariant_deterministic_equiv_iff (e : α ≃ α) (he : Measurable e) {π : Measure α} :
    (deterministic e he).Invariant π ↔ ∀ x, π {e x} = π {x} := by
  -- Invariance says that the image measure of `π` under `e` has the masses of `π` on singletons.
  have hmap : (deterministic e he).Invariant π ↔ ∀ y, π.map e {y} = π {y} := by
    simp only [Invariant, Measure.deterministic_comp_eq_map, Measure.ext_iff_singleton]
  -- The singleton `{e x}` has the preimage `{x}` under the bijection `e`.
  have hpre (x : α) : e ⁻¹' {e x} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, e.apply_eq_iff_eq]
  have hmap_apply (x : α) : π.map e {e x} = π {x} := by
    simp only [Measure.map_apply he (measurableSet_singleton _), hpre]
  rw [hmap, ← e.forall_congr_right]
  simp only [hmap_apply, eq_comm]

/-- On a countable space, the deterministic kernel of `f` satisfies detailed balance with respect
to `π` exactly when every state `x` with `f (f x) = x` has the mass of its image `f x` and every
other state has mass zero. So on the support of `π`, the map `f` is an involution that preserves
the singleton masses. -/
@[simp]
theorem isReversible_deterministic_iff [DecidableEq α] {f : α → α} (hf : Measurable f)
    {π : Measure α} :
    (deterministic f hf).IsReversible π ↔ ∀ x, π {x} = if f (f x) = x then π {f x} else 0 := by
  have hd (x y : α) : deterministic f hf x {y} = if f x = y then 1 else 0 := by
    rw [deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]
    simp [Pi.single_apply]
  simp only [isReversible_iff_singleton, hd, mul_ite, mul_one, mul_zero]
  -- The flux out of `x` goes to `f x` only, so the balance equations are those for `y = f x`.
  refine ⟨fun h x => by simpa using h x (f x), fun h x y => ?_⟩
  by_cases hxy : f x = y
  · subst hxy
    simpa using h x
  · by_cases hyx : f y = x
    · subst hyx
      simpa [hxy] using (h y).symm
    · simp [hxy, hyx]

end Countable

section Discrete

variable {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- On a discrete measurable space, possibly uncountable, counting measure weighted by `w` is
invariant under the kernel with transition probabilities `p x y` exactly when
`∑' x, w x * p x y = w y` for every state `y`. -/
theorem invariant_ofPMF_withDensity_count_iff (p : α → PMF α) (w : α → ℝ≥0∞) :
    (ofPMF p).Invariant (Measure.count.withDensity w) ↔ ∀ y, ∑' x, w x * p x y = w y := by
  refine (invariant_withDensity_count_iff fun x B hB => ?_).trans ?_
  · simp only [ofPMF_apply_singleton]
    rw [ofPMF_apply, PMF.toMeasure_apply _ hB, ← tsum_subtype]
  · simp only [ofPMF_apply_singleton]

/-- On a discrete measurable space, transition weights `p` leave a probability mass function `π`
invariant exactly when `∑' x, π x * p x y = π y` for every state `y`. -/
theorem invariant_ofPMF_toMeasure_iff (p : α → PMF α) (π : PMF α) :
    (ofPMF p).Invariant π.toMeasure ↔ ∀ y, ∑' x, π x * p x y = π y := by
  rw [π.toMeasure_eq_withDensity_count, invariant_ofPMF_withDensity_count_iff]

/-- On a discrete measurable space, possibly uncountable, the kernel with transition probabilities
`p x y` is reversible with respect to counting measure weighted by `w` exactly when
`w x * p x y = w y * p y x` for every two states `x` and `y`. -/
theorem isReversible_ofPMF_withDensity_count_iff (p : α → PMF α) (w : α → ℝ≥0∞) :
    (ofPMF p).IsReversible (Measure.count.withDensity w) ↔ ∀ x y, w x * p x y = w y * p y x := by
  refine (isReversible_withDensity_count_iff fun x B hB => ?_).trans ?_
  · simp only [ofPMF_apply_singleton]
    rw [ofPMF_apply, PMF.toMeasure_apply _ hB, ← tsum_subtype]
  · simp only [ofPMF_apply_singleton]

/-- On a discrete measurable space, transition weights `p` satisfy detailed balance with respect to
a probability mass function `π` exactly when `π x * p x y = π y * p y x` for every two states. -/
theorem isReversible_ofPMF_toMeasure_iff (p : α → PMF α) (π : PMF α) :
    (ofPMF p).IsReversible π.toMeasure ↔ ∀ x y, π x * p x y = π y * p y x := by
  rw [π.toMeasure_eq_withDensity_count, isReversible_ofPMF_withDensity_count_iff]

end Discrete

section Fintype

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- On a finite space, a finite measure `π` invariant under a kernel gives every state its own
real mass: `∑ x, π {x} * κ x {y} = π {y}`. The kernel need not be finite. -/
theorem Invariant.sum_measureReal_mul_measureReal {κ : Kernel S S} {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (y : S) :
    ∑ x, π.real {x} * (κ x).real {y} = π.real {y} := by
  have h := invariant_iff_singleton.1 hπ y
  rw [tsum_fintype] at h
  -- Each flux into `y` is at most `π {y} < ∞`.
  have hfin (x : S) : π {x} * κ x {y} ≠ ∞ :=
    ne_top_of_le_ne_top (h.symm ▸ measure_ne_top π {y})
      (Finset.single_le_sum (f := fun z => π {z} * κ z {y}) (fun z _ => zero_le)
        (Finset.mem_univ x))
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  rw [← ENNReal.toReal_sum fun x _ => hfin x, h]

/-- On a finite space, a finite measure `π` invariant under a kernel preserves weights attached to
the target states: `∑ x, ∑ y, w y * π {x} * κ x {y} = ∑ y, w y * π {y}`. -/
theorem Invariant.sum_sum_mul_measureReal_right {κ : Kernel S S} {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (w : S → ℝ) :
    ∑ x, ∑ y, w y * π.real {x} * (κ x).real {y} = ∑ y, w y * π.real {y} := by
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hπ.sum_measureReal_mul_measureReal]

/-- The transition probabilities of a Markov kernel into a finite space sum to `1`, so weights
attached to the starting states are preserved: `∑ x, ∑ y, w x * κ x {y} = ∑ x, w x`. -/
theorem sum_sum_mul_measureReal_left {T : Type*} [Fintype T] [MeasurableSpace T]
    (κ : Kernel T S) [IsMarkovKernel κ] (w : T → ℝ) :
    ∑ x, ∑ y, w x * (κ x).real {y} = ∑ x, w x := by
  simp [← Finset.mul_sum]

end Fintype

end ProbabilityTheory.Kernel
