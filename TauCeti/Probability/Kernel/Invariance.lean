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
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Invariant measures and detailed balance for kernels

Every measure is invariant under `Kernel.id`, the zero measure is invariant under every kernel,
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
and it preserves `μ`-integrals: `∫ x, ∫ y, f y ∂κ x ∂μ = ∫ x, f x ∂μ`.

On a finite space, a finite invariant measure also satisfies the balance equation in real masses,
`∑ x, π.real {x} * (κ x).real {y} = π.real {y}`. Summed against weights `w` on the target
states, this gives `∑ x, ∑ y, w y * π.real {x} * (κ x).real {y} = ∑ y, w y * π.real {y}`; for a
Markov kernel, weights on the starting states are preserved in the same way, since the rows sum
to `1`.

For kernels given by transition weights, `Kernel.ofPMF p`, and laws given by a probability
mass function, the same criteria are stated in terms of the weights alone. The finite
row-vector and symmetric-matrix forms are in `TauCeti.Probability.Kernel.Matrix.Invariance`.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.id`, `ProbabilityTheory.Kernel.Invariant.zero`,
  `ProbabilityTheory.Kernel.Invariant.smul`, `ProbabilityTheory.Kernel.Invariant.add`:
  invariance under `Kernel.id` and closure of `κ`-invariant measures under `0`, scalar
  multiples, and binary sums.
* `ProbabilityTheory.Kernel.invariant_iff_of_apply_eq_smul_dirac_add_smul`: a kernel that
  stays put with weight `a` and otherwise moves by `κ` has the same finite invariant measures
  as `κ`.
* `ProbabilityTheory.Kernel.Invariant.integral_integral` and
  `ProbabilityTheory.Kernel.Invariant.eLpNorm_integral_le_eLpNorm`: averaging against a kernel
  preserves the integrals of an invariant measure and contracts its `L^p` seminorms for
  `1 ≤ p`.
* `ProbabilityTheory.Kernel.invariant_iff_singleton`: invariance as a balance equation at
  each state.
* `ProbabilityTheory.Kernel.Invariant.sum_measureReal_mul_measureReal`: on a finite space, the
  balance equation of a finite invariant measure in real masses.
* `ProbabilityTheory.Kernel.Invariant.sum_sum_mul_measureReal_right` and
  `ProbabilityTheory.Kernel.sum_sum_mul_measureReal_left`: weighted sums over the transitions
  of an invariant measure and of a Markov kernel.
* `ProbabilityTheory.Kernel.isReversible_iff_map_swap_compProd_eq`: detailed balance as
  symmetry of the two-time law under exchanging coordinates.
* `ProbabilityTheory.Kernel.isReversible_iff_on_disjoint`: detailed balance can be checked on
  disjoint measurable sets.
* `ProbabilityTheory.Kernel.Invariant.compProd_prod_compl_comm`: for an invariant finite measure
  `π` of a Markov kernel `κ`, the edge measure `π ⊗ₘ κ` gives the transitions out of a measurable
  set the same mass as the transitions into it.
* `ProbabilityTheory.Kernel.isReversible_iff_singleton`: detailed balance as equality of the
  two directed fluxes between each pair of states.
* `ProbabilityTheory.Kernel.IsReversible.pow`: on a countable space, detailed balance passes to
  every power of the kernel.
* `ProbabilityTheory.Kernel.invariant_deterministic_equiv_iff`: the deterministic kernel of a
  bijection leaves a measure invariant exactly when the bijection preserves the singleton masses.
* `ProbabilityTheory.Kernel.isReversible_deterministic_iff`: a deterministic kernel satisfies
  detailed balance exactly when its map is a mass-preserving involution on the support of the
  measure.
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

/-- Scalar multiples of a `κ`-invariant measure remain `κ`-invariant. -/
theorem Invariant.smul {κ : Kernel α α} {μ : Measure α} (h : κ.Invariant μ) (c : ℝ≥0∞) :
    κ.Invariant (c • μ) := by
  rw [Invariant, Measure.comp_smul, h.def]

/-- The sum of two `κ`-invariant measures is `κ`-invariant. -/
theorem Invariant.add {κ : Kernel α α} {μ ν : Measure α}
    (hμ : κ.Invariant μ) (hν : κ.Invariant ν) :
    κ.Invariant (μ + ν) := by
  rw [Invariant, Measure.comp_add, hμ.def, hν.def]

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

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Kernel α α} {μ : Measure α}
  {f : α → E}

/-- Invariance of `μ` under `κ`, phrased with the kernel composition `κ ∘ₖ Kernel.const Unit μ`:
its value at the unique point of `Unit` is again `μ`. -/
theorem Invariant.comp_const_apply (h : κ.Invariant μ) : (κ ∘ₖ Kernel.const Unit μ) () = μ := by
  rw [← Measure.comp_eq_comp_const_apply, h.def]

/-- Averaging an a.e. strongly measurable function against a kernel gives an a.e. strongly
measurable function, for an invariant measure of the kernel. -/
theorem Invariant.aestronglyMeasurable_integral (h : κ.Invariant μ)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x ↦ ∫ y, f y ∂κ x) μ := by
  have hf' : AEStronglyMeasurable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [h.comp_const_apply]
  simpa only [Kernel.const_apply] using hf'.integral_kernel_comp

/-- Averaging against a kernel preserves the integral with respect to an invariant measure. -/
theorem Invariant.integral_integral (h : κ.Invariant μ) (hf : Integrable f μ) :
    ∫ x, ∫ y, f y ∂κ x ∂μ = ∫ x, f x ∂μ := by
  have hf' : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [h.comp_const_apply]
  calc ∫ x, ∫ y, f y ∂κ x ∂μ = ∫ z, f z ∂(κ ∘ₖ Kernel.const Unit μ) () := by
        rw [Kernel.integral_comp hf', Kernel.const_apply]
    _ = ∫ x, f x ∂μ := by rw [h.comp_const_apply]

/-- Averaging against a Markov kernel is a contraction of `L^p(μ)` for `1 ≤ p ≤ ∞` when `μ` is
invariant under the kernel. -/
theorem Invariant.eLpNorm_integral_le_eLpNorm [IsMarkovKernel κ] (h : κ.Invariant μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, f y ∂κ x) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  -- Pointwise, the average is bounded by the `L^p` seminorm of `f` under the kernel.
  have hpt (x : α) : ‖∫ y, f y ∂κ x‖ₑ ≤ eLpNorm f p (κ x) :=
    (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))
  have hfx : ∀ᵐ x ∂μ, AEStronglyMeasurable f (κ x) := by
    have hf' : AEStronglyMeasurable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      rwa [h.comp_const_apply]
    simpa only [Kernel.const_apply] using hf'.comp
  have hPf := h.aestronglyMeasurable_integral hf
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hPf]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hfx, Measure.ae_ae_of_ae_comp (κ := κ)
      (by rw [h.def]; exact ae_le_eLpNormEssSup (f := f))]
      with x hx hbound
    exact (hpt x).trans ((eLpNorm_exponent_top hx).trans_le
      (eLpNormEssSup_le_of_ae_eNorm_bound hbound))
  -- For finite `p`, integrate the `p`-th power of the pointwise bound and use invariance.
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hPf]
  gcongr ?_ ^ _
  calc ∫⁻ x, ‖∫ y, f y ∂κ x‖ₑ ^ p.toReal ∂μ
      ≤ ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂κ x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfx] with x hx
        rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr, ← eLpNorm_eq_eLpNorm' hp0 hptop hx]
        gcongr
        exact hpt x
    _ = ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μ := by
        rw [← Measure.lintegral_bind κ.aemeasurable (by rw [h.def]; fun_prop), h.def]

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

end Basic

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
  -- The flux from `A` to `B` is the double sum of the singleton fluxes over `A × B`.
  have hflux (A B : Set α) : ∫⁻ x in A, κ x B ∂π =
      ∑' x, ∑' y, A.indicator (fun x => B.indicator (fun y => π {x} * κ x {y}) y) x := by
    rw [← lintegral_indicator A.to_countable.measurableSet, lintegral_countable']
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp_rw [Set.indicator_of_mem hx, ← Measure.tsum_indicator_apply_singleton (κ x) B
        B.to_countable.measurableSet, ← ENNReal.tsum_mul_right, mul_comm (π {x}),
        Set.indicator_mul_left]
    · simp [Set.indicator_of_notMem hx]
  refine ⟨fun h x y => ?_, fun h A B _ _ => ?_⟩
  · simpa [lintegral_singleton, mul_comm] using h (measurableSet_singleton x)
      (measurableSet_singleton y)
  · rw [hflux, hflux, tsum_comm]
    refine tsum_congr fun y => tsum_congr fun x => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, h y x]

/-- On a countable space, every power of a kernel satisfying detailed balance with respect to a
measure satisfies detailed balance with respect to the same measure. Neither finiteness of the
measure nor the Markov property of the kernel is needed. -/
theorem IsReversible.pow {κ : Kernel α α} {π : Measure α} (h : κ.IsReversible π) (n : ℕ) :
    (κ ^ n).IsReversible π := by
  rw [isReversible_iff_singleton] at h ⊢
  induction n with
  | zero =>
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · simp [hxy, hxy.symm]
  | succ n ih =>
    intro x y
    -- Split `n + 1` steps as `n` steps followed by one step from `x`, and as one step followed
    -- by `n` steps from `y`; detailed balance moves the weight `π` across both factors.
    rw [pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton y), Nat.add_comm n 1,
      pow_add_apply_eq_lintegral _ _ _ _ (measurableSet_singleton x), pow_one,
      lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    calc π {x} * (κ z {y} * (κ ^ n) x {z}) = κ z {y} * (π {x} * (κ ^ n) x {z}) := by ring
      _ = κ z {y} * (π {z} * (κ ^ n) z {x}) := by rw [ih x z]
      _ = (κ ^ n) z {x} * (π {z} * κ z {y}) := by ring
      _ = (κ ^ n) z {x} * (π {y} * κ y {z}) := by rw [h z y]
      _ = π {y} * ((κ ^ n) z {x} * κ y {z}) := by ring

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

/-- Transition weights `p` leave a probability mass function `π` invariant exactly when
`∑' x, π x * p x y = π y` for every state `y`. -/
theorem invariant_ofPMF_toMeasure_iff (p : α → PMF α) (π : PMF α) :
    (ofPMF p).Invariant π.toMeasure ↔ ∀ y, ∑' x, π x * p x y = π y := by
  simp [invariant_iff_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Transition weights `p` satisfy detailed balance with respect to a probability mass
function `π` exactly when `π x * p x y = π y * p y x` for every two states. -/
theorem isReversible_ofPMF_toMeasure_iff (p : α → PMF α) (π : PMF α) :
    (ofPMF p).IsReversible π.toMeasure ↔ ∀ x y, π x * p x y = π y * p y x := by
  simp [isReversible_iff_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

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
