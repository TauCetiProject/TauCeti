/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# The first steps of a walk conditioned on its endpoint

Let `x 0, …, x (n - 1)` be independent letters of law `μ`, let `f` be a function of a letter with
values in an additive commutative monoid, and condition the word on the event that the sum
`∑ i, f (x i)` lies in a measurable set `A`. For `k ≤ n` the first `k` letters of the conditioned
word have a density with respect to `k` independent letters: at a word `y` it is

`P(∑ i < k, f (y i) + S (n - k) ∈ A) / P(S n ∈ A)`,

where `S j`, a sum of `j` independent terms of law `μ.map f`, has the law
`(μ.map f).convolutionPower j`. This is the Markov property of the walk of steps `f (x i)` at
time `k`. The statements include the case of a null conditioning event, where the conditioned law
is the zero measure by convention.

`TauCeti.Condensation.sumCond_real_take` gives the atoms of the same law for letters in `ℕ`, `f` the
identity and `A` a point.

## Main results

* `MeasureTheory.Measure.map_take_cond_pi_sum_mem`: the density of the first `k` letters.
* `MeasureTheory.Measure.integral_cond_pi_sum_mem_of_dependsOn`: the conditioned mean of a function
  of the first `k` letters is its mean for independent letters, weighted by the density.
* `MeasureTheory.Measure.integral_cond_pi_sum_eq_of_dependsOn`: the case of a walk in a commutative
  group conditioned on its endpoint.

## References

* T. M. Liggett, *An invariance principle for conditioned sums of independent random variables*,
  J. Math. Mech. **18** (1968), 559–570.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α M : Type*} [MeasurableSpace α] [MeasurableSpace M] [AddCommMonoid M] [MeasurableAdd₂ M]

/-- `map_take_cond_pi_sum_mem` for an everywhere measurable `f`. -/
private theorem map_take_cond_pi_sum_mem_of_measurable (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → M} (hf : Measurable f) {k n : ℕ} (hk : k ≤ n) {A : Set M} (hA : MeasurableSet A) :
    ((Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) ∈ A}]).map (Fin.take k hk) =
      (Measure.pi fun _ : Fin k ↦ μ).withDensity fun y ↦
        (μ.map f).convolutionPower (n - k) {z | ∑ i, f (y i) + z ∈ A} /
          (μ.map f).convolutionPower n A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hS (j : ℕ) : Measurable fun x : Fin j → α ↦ ∑ i, f (x i) := by fun_prop
  have hconv (j : ℕ) : (Measure.pi fun _ : Fin j ↦ μ).map (fun x ↦ ∑ i, f (x i)) =
      (μ.map f).convolutionPower j := by
    have h := map_sum_pi_eq_convolutionPower (ι := Fin j) (μ.map f)
    rwa [Fintype.card_fin, ← pi_map_pi fun _ ↦ hf.aemeasurable,
      map_map (by fun_prop) (by fun_prop)] at h
  have hE : MeasurableSet {x : Fin (k + m) → α | ∑ i, f (x i) ∈ A} := hS _ hA
  have happ := measurePreserving_finAppend (m := k) (k := m) fun _ ↦ μ
  have htake : Measurable (Fin.take k hk : (Fin (k + m) → α) → Fin k → α) :=
    .of_eval fun i ↦ measurable_pi_apply (Fin.castLE hk i)
  have hcomp : Fin.take k hk ∘ (fun z : (Fin k → α) × (Fin m → α) ↦ Fin.append z.1 z.2) =
      Prod.fst :=
    funext fun z ↦ (Fin.take_append_left k le_rfl z.1 z.2).trans (Fin.take_eq_self z.1)
  have hmass : (Measure.pi fun _ : Fin (k + m) ↦ μ) {x | ∑ i, f (x i) ∈ A} =
      (μ.map f).convolutionPower (k + m) A := by
    rw [← hconv, map_apply (hS _) hA, Set.preimage]
  have hsec (y : Fin k → α) : (Measure.pi fun _ : Fin m ↦ μ) (Prod.mk y ⁻¹'
      ((fun z : (Fin k → α) × (Fin m → α) ↦ Fin.append z.1 z.2) ⁻¹' {x | ∑ i, f (x i) ∈ A})) =
      (μ.map f).convolutionPower m {z | ∑ i, f (y i) + z ∈ A} := by
    have hmem : MeasurableSet {z | ∑ i, f (y i) + z ∈ A} := measurable_const_add _ hA
    rw [← hconv, map_apply (hS _) hmem]
    simp [Set.preimage, Fin.sum_univ_add]
  have hsecm : Measurable fun y : Fin k → α ↦
      (μ.map f).convolutionPower m {z | ∑ i, f (y i) + z ∈ A} := by
    simp_rw [← hsec]
    exact measurable_measure_prodMk_left (happ.measurable hE)
  -- On the event, the prefix is the first marginal of the product of prefix and suffix.
  have hfst : ((Measure.pi fun _ : Fin (k + m) ↦ μ).restrict {x | ∑ i, f (x i) ∈ A}).map
      (Fin.take k hk) = (Measure.pi fun _ : Fin k ↦ μ).withDensity fun y ↦
        (μ.map f).convolutionPower m {z | ∑ i, f (y i) + z ∈ A} := by
    rw [← happ.map_eq, restrict_map happ.measurable hE, map_map htake happ.measurable, hcomp,
      map_fst_restrict_prod_eq_withDensity _ _ (happ.measurable hE)]
    simp only [hsec]
  rw [ProbabilityTheory.cond, Measure.map_smul _ htake.aemeasurable, hmass, hfst,
    Nat.add_sub_cancel_left, ← withDensity_smul _ hsecm]
  simp only [Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- **The first letters of a word conditioned on its sum.** Let `x` be a word of `n` independent
letters of law `μ`, conditioned on `∑ i, f (x i) ∈ A`. For `k ≤ n` the law of its first `k` letters
has, with respect to the law of `k` independent letters, the density
`y ↦ P(∑ i, f (y i) + S (n - k) ∈ A) / P(S n ∈ A)`, where `S j` has law
`(μ.map f).convolutionPower j`. When the conditioning event is null both sides are `0`. -/
theorem map_take_cond_pi_sum_mem (μ : Measure α) [IsFiniteMeasure μ] {f : α → M}
    (hf : AEMeasurable f μ) {k n : ℕ} (hk : k ≤ n) {A : Set M} (hA : MeasurableSet A) :
    ((Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) ∈ A}]).map (Fin.take k hk) =
      (Measure.pi fun _ : Fin k ↦ μ).withDensity fun y ↦
        (μ.map f).convolutionPower (n - k) {z | ∑ i, f (y i) + z ∈ A} /
          (μ.map f).convolutionPower n A := by
  -- Replace `f` by a measurable function equal to it almost everywhere.
  have hsum (j : ℕ) : ∀ᵐ x ∂Measure.pi fun _ : Fin j ↦ μ,
      ∑ i, f (x i) = ∑ i, hf.mk f (x i) := by
    filter_upwards [ae_pi_of_ae fun _ : Fin j ↦ hf.ae_eq_mk] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ hx i
  have hE : {x : Fin n → α | ∑ i, f (x i) ∈ A} =ᵐ[Measure.pi fun _ ↦ μ]
      {x | ∑ i, hf.mk f (x i) ∈ A} := by
    filter_upwards [hsum n] with x hx
    exact iff_of_eq (congrArg (· ∈ A) hx)
  rw [cond_congr_ae hE, map_take_cond_pi_sum_mem_of_measurable μ hf.measurable_mk hk hA,
    ← map_congr hf.ae_eq_mk]
  refine withDensity_congr_ae ?_
  filter_upwards [hsum k] with y hy
  rw [hy]

/-- A function of the first `k` of `n` independent letters is almost everywhere strongly measurable
on the words of length `k` if it is so on the words of length `n`. -/
private theorem aestronglyMeasurable_of_comp_take {X : Type*} [TopologicalSpace X] {μ : Measure α}
    [IsProbabilityMeasure μ] {k n : ℕ} (hk : k ≤ n) {H : (Fin k → α) → X}
    (hH : AEStronglyMeasurable (fun x ↦ H (Fin.take k hk x)) (Measure.pi fun _ : Fin n ↦ μ)) :
    AEStronglyMeasurable H (Measure.pi fun _ : Fin k ↦ μ) := by
  -- Under the splitting of a word into prefix and suffix, this is a function of the prefix.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine .of_comp_fst (ν := Measure.pi fun _ : Fin m ↦ μ) ?_ (NeZero.ne _)
  convert hH.comp_measurePreserving (measurePreserving_finAppend (m := k) (k := m) fun _ ↦ μ)
    using 1
  funext z
  exact congrArg H ((Fin.take_append_left k le_rfl z.1 z.2).trans (Fin.take_eq_self z.1)).symm

/-- **The Markov property of a conditioned walk, for integrals.** Let `x` be a word of `n`
independent letters of law `μ`, and let `G` be a function of the word, almost everywhere strongly
measurable for the unconditioned law, that depends only on the letters `x i` with `i < k`. Its mean
under the law conditioned on `∑ i, f (x i) ∈ A` is its mean under the unconditioned law, weighted by
the density
`P(∑ i < k, f (x i) + S (n - k) ∈ A) / P(S n ∈ A)` of `map_take_cond_pi_sum_mem`. When the
conditioning event is null both sides are `0`. For `k ≥ n` the density is the one of the
conditioned word itself. -/
theorem integral_cond_pi_sum_mem_of_dependsOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → M} (hf : AEMeasurable f μ) {k n : ℕ}
    {A : Set M} (hA : MeasurableSet A) {G : (Fin n → α) → E}
    (hG : AEStronglyMeasurable G (Measure.pi fun _ : Fin n ↦ μ))
    (hdep : DependsOn G {i | (i : ℕ) < k}) :
    ∫ x, G x ∂(Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) ∈ A}] =
      ∫ x, (((μ.map f).convolutionPower (n - k)).real
          {z | ∑ i : Fin n with i.val < k, f (x i) + z ∈ A} /
            ((μ.map f).convolutionPower n).real A) • G x ∂Measure.pi fun _ : Fin n ↦ μ := by
  wlog hk : k ≤ n generalizing k
  · have hlt (i : Fin n) : (i : ℕ) < k := i.isLt.trans (not_le.1 hk)
    simpa [hlt, Nat.sub_eq_zero_of_le (not_le.1 hk).le] using
      this (k := n) (by simpa [hlt] using hdep) le_rfl
  have := (isProbabilityMeasure_map_iff hf).2 ‹IsProbabilityMeasure μ›
  obtain ⟨a⟩ := μ.nonempty_of_neZero
  -- Complete a prefix by the constant letter `a`; since `G` ignores the added letters, it is a
  -- function of the prefix.
  set e : (Fin k → α) → Fin n → α := fun y i ↦ if h : (i : ℕ) < k then y ⟨i, h⟩ else a
  have hGe (x : Fin n → α) : G (e (Fin.take k hk x)) = G x :=
    hdep fun i (hi : (i : ℕ) < k) ↦ by simp [e, hi, Fin.take]
  have htake : MeasurePreserving (Fin.take k hk) (Measure.pi fun _ : Fin n ↦ μ)
      (Measure.pi fun _ : Fin k ↦ μ) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) (Fin.castLEEmb hk)
  have hsum (x : Fin n → α) :
      ∑ i, f (Fin.take k hk x i) = ∑ i : Fin n with i.val < k, f (x i) :=
    (TauCeti.prefixSum_eq_sum_castLE hk fun i ↦ f (x i)).symm.trans (TauCeti.prefixSum_def _ _)
  have hdens : AEMeasurable (fun y : Fin k → α ↦
      (μ.map f).convolutionPower (n - k) {z | ∑ i, f (y i) + z ∈ A} /
        (μ.map f).convolutionPower n A) (Measure.pi fun _ ↦ μ) := by
    have hS : AEMeasurable (fun y : Fin k → α ↦ ∑ i, f (y i)) (Measure.pi fun _ ↦ μ) :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦
        hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_eval _ i)
    exact ((measurable_measure_prodMk_left (ν := (μ.map f).convolutionPower (n - k))
      (measurable_add hA)).comp_aemeasurable hS).div_const _
  have hGm : AEStronglyMeasurable (G ∘ e) (Measure.pi fun _ : Fin k ↦ μ) :=
    aestronglyMeasurable_of_comp_take hk (by simpa only [Function.comp_apply, hGe] using hG)
  have hmap := map_take_cond_pi_sum_mem μ hf hk hA
  have hfin : ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ μ),
      (μ.map f).convolutionPower (n - k) {z | ∑ i, f (y i) + z ∈ A} /
        (μ.map f).convolutionPower n A < ∞ := by
    refine ae_lt_top' hdens ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hmap]
    exact measure_ne_top _ _
  calc ∫ x, G x ∂(Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) ∈ A}]
      = ∫ y, (G ∘ e) y ∂((Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) ∈ A}]).map
          (Fin.take k hk) := by
        rw [integral_map htake.measurable.aemeasurable
          (hGm.mono_ac (hmap ▸ withDensity_absolutelyContinuous _ _))]
        simp only [Function.comp_apply, hGe]
    _ = ∫ y, (((μ.map f).convolutionPower (n - k)).real {z | ∑ i, f (y i) + z ∈ A} /
            ((μ.map f).convolutionPower n).real A) • (G ∘ e) y ∂Measure.pi fun _ : Fin k ↦ μ := by
        rw [hmap, integral_withDensity_eq_integral_toReal_smul₀ hdens hfin]
        simp only [ENNReal.toReal_div, measureReal_def]
    _ = _ := by
        have hm := hdens.ennreal_toReal.aestronglyMeasurable.smul hGm
        simp only [ENNReal.toReal_div, ← measureReal_def] at hm
        rw [← htake.map_eq]
        refine (integral_map htake.measurable.aemeasurable (htake.map_eq.symm ▸ hm)).trans ?_
        simp only [Function.comp_apply, hGe, hsum]

/-- **The Markov property of a walk conditioned on its endpoint.** This is
`integral_cond_pi_sum_mem_of_dependsOn` for steps in a commutative group, conditioned on
`∑ i, f (x i) = b`: the density at a word is `P(S (n - k) = b - s) / P(S n = b)`, where `s` is the
sum of the first `k` steps. When the conditioning event is null both sides are `0`. -/
theorem integral_cond_pi_sum_eq_of_dependsOn {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace M] [AddCommGroup M] [MeasurableAdd₂ M]
    [MeasurableSingletonClass M] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → M}
    (hf : AEMeasurable f μ) {k n : ℕ} (b : M) {G : (Fin n → α) → E}
    (hG : AEStronglyMeasurable G (Measure.pi fun _ : Fin n ↦ μ))
    (hdep : DependsOn G {i | (i : ℕ) < k}) :
    ∫ x, G x ∂(Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) = b}] =
      ∫ x, (((μ.map f).convolutionPower (n - k)).real
          {b - ∑ i : Fin n with i.val < k, f (x i)} /
            ((μ.map f).convolutionPower n).real {b}) • G x ∂Measure.pi fun _ : Fin n ↦ μ := by
  simpa only [Set.mem_singleton_iff, ← eq_sub_iff_add_eq', Set.ofPred_eq_eq_singleton] using
    integral_cond_pi_sum_mem_of_dependsOn μ hf (measurableSet_singleton b) hG hdep

end MeasureTheory.Measure
