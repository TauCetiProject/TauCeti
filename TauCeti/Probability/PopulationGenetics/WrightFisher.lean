/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# The neutral Wright–Fisher Markov chain

In the neutral Wright–Fisher model for a population of `N` genes, each of the `N` genes in the next
generation independently copies a uniformly chosen parent from the current generation. If `i ≤ N`
copies of an allele are present, the next generation has `Binomial(N, i / N)` copies. The kernel
`TauCeti.Probability.wrightFisherKernel N` extends this transition law to all of `ℕ` by clipping
the success probability `i / N` to `[0, 1]`.

## Main definitions

* `TauCeti.Probability.wrightFisherKernel N`: the neutral Wright–Fisher Markov kernel on `ℕ`.

## Main results

* `TauCeti.Probability.wrightFisherKernel_zero`, `TauCeti.Probability.wrightFisherKernel_self`,
  and `TauCeti.Probability.isClosedSet_Iic_wrightFisherKernel`: the boundary states `0` and `N`
  are absorbing, and `{0, …, N}` is closed under transitions.
* `TauCeti.Probability.wrightFisher_ae_forall_le`,
  `TauCeti.Probability.wrightFisher_ae_eq_zero_of_le`,
  `TauCeti.Probability.wrightFisher_ae_eq_self_of_le`, and
  `TauCeti.Probability.wrightFisher_ae_eventually_eq_zero_or_self`: started in `{0, …, N}`, the
  chain stays in `{0, …, N}` and almost surely reaches `0` or `N` and remains there thereafter.
* `TauCeti.Probability.two_zpow_one_sub_le_wrightFisherKernel_apply_real_pair` and
  `TauCeti.Probability.wrightFisherKernel_pow_apply_real_compl_pair_le`: for `N ≥ 1`, every state
  enters `{0, N}` in one step with probability at least `2 ^ (1 - N)`, yielding a geometric tail
  bound on non-absorption.
* `TauCeti.Probability.wrightFisher_martingale_of_ae_le` and
  `TauCeti.Probability.wrightFisher_martingale`: the allele count is a martingale for its natural
  filtration.
* `TauCeti.Probability.wrightFisher_integral_eq_of_ae_le`,
  `TauCeti.Probability.wrightFisher_integral_eq`,
  `TauCeti.Probability.wrightFisher_fixation_of_ae_le`,
  `TauCeti.Probability.wrightFisher_fixation`,
  `TauCeti.Probability.wrightFisher_extinction_of_ae_le`, and
  `TauCeti.Probability.wrightFisher_extinction`: the expected allele count is constant across
  generations, and for `N ≥ 1` and `i ≤ N`, fixation occurs with probability `i / N` and
  extinction with probability `1 - i / N`.
* `TauCeti.Probability.wrightFisher_heterozygosity_of_ae_le`,
  `TauCeti.Probability.wrightFisher_heterozygosity`, and
  `TauCeti.Probability.wrightFisher_heterozygosity_prob`: expected heterozygosity decays by the
  factor `1 - 1 / N` per generation.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Example 5.1.4.
* R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, 2008,
  Chapter 1, Theorems 1.1 and 1.3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.Probability

/-! ### The neutral Wright–Fisher kernel -/

/-- The neutral Wright–Fisher transition kernel for a population of `N` genes: from `i` copies of
an allele, the next generation has law `Binomial(N, i / N)`, with success probability clipped to
`[0, 1]` for states `i > N`. -/
def wrightFisherKernel (N : ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun i ↦
    binomial N (Set.projIcc 0 1 zero_le_one ((i : ℝ) / N))

instance (N : ℕ) : IsMarkovKernel (wrightFisherKernel N) :=
  ⟨fun i ↦ inferInstanceAs
    (IsProbabilityMeasure (binomial N (Set.projIcc 0 1 zero_le_one ((i : ℝ) / N))))⟩

/-- Unfolding lemma for `wrightFisherKernel`. -/
theorem wrightFisherKernel_apply (N i : ℕ) :
    wrightFisherKernel N i = binomial N (Set.projIcc 0 1 zero_le_one ((i : ℝ) / N)) := by
  rw [wrightFisherKernel]
  rfl

private theorem div_mem_unitInterval {N i : ℕ} (hi : i ≤ N) :
    ((i : ℝ) / N) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr (Nat.cast_le.mpr hi)

private theorem coe_projIcc_div {N i : ℕ} (hi : i ≤ N) :
    ((Set.projIcc 0 1 zero_le_one ((i : ℝ) / N) : unitInterval) : ℝ) = (i : ℝ) / N :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (div_mem_unitInterval hi))

/-- State `0` is absorbing for the neutral Wright–Fisher kernel. -/
@[simp]
theorem wrightFisherKernel_zero (N : ℕ) : wrightFisherKernel N 0 = Measure.dirac 0 := by
  rw [wrightFisherKernel_apply]
  have hp : Set.projIcc 0 1 zero_le_one ((0 : ℕ) / (N : ℝ)) = 0 := by
    ext
    simp
  rw [hp, binomial_zero_right]

/-- State `N` is absorbing for the neutral Wright–Fisher kernel. -/
@[simp]
theorem wrightFisherKernel_self (N : ℕ) : wrightFisherKernel N N = Measure.dirac N := by
  rw [wrightFisherKernel_apply]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hp : Set.projIcc 0 1 zero_le_one ((N : ℝ) / N) = 1 := by
      ext
      rw [coe_projIcc_div le_rfl, div_self (Nat.cast_ne_zero.mpr hN)]
      rfl
    rw [hp, binomial_one_right]

/-- For `N ≥ 1`, any state `i ≥ N` has clipped success probability `1` and jumps deterministically
to `N`. -/
theorem wrightFisherKernel_apply_of_ge {N i : ℕ} (hN : 0 < N) (hi : N ≤ i) :
    wrightFisherKernel N i = Measure.dirac N := by
  rw [wrightFisherKernel_apply]
  have hge : (1 : ℝ) ≤ (i : ℝ) / N :=
    (one_le_div (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hi)
  have hp : Set.projIcc 0 1 zero_le_one ((i : ℝ) / N) = 1 := by
    ext
    exact congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hge)
  rw [hp, binomial_one_right]

/-- Every one-step transition of `wrightFisherKernel N` is supported in `{0, …, N}`. -/
@[simp]
theorem wrightFisherKernel_apply_Iic (N i : ℕ) : wrightFisherKernel N i (Iic N) = 1 := by
  rw [wrightFisherKernel_apply, ← prob_compl_eq_zero_iff measurableSet_Iic]
  exact ae_iff.mp (ae_le_of_hasLaw_binomial
    (HasLaw.id (μ := binomial N (Set.projIcc 0 1 zero_le_one ((i : ℝ) / N)))))

/-- The set `{0, …, N}` is closed for `wrightFisherKernel N`. -/
theorem isClosedSet_Iic_wrightFisherKernel (N : ℕ) :
    (wrightFisherKernel N).IsClosedSet (Iic N) :=
  (Kernel.isClosedSet_iff_forall_apply_eq_one measurableSet_Iic).mpr fun i _ ↦
    wrightFisherKernel_apply_Iic N i

/-- The one-step transition probabilities from a valid state `i ≤ N` are the binomial weights
with parameters `N` and `i / N`. -/
theorem wrightFisherKernel_apply_real_singleton {N i : ℕ} (hi : i ≤ N) (k : ℕ) :
    (wrightFisherKernel N i).real {k} =
      (N.choose k : ℝ) * ((i : ℝ) / N) ^ k * (1 - (i : ℝ) / N) ^ (N - k) := by
  rw [wrightFisherKernel_apply, binomial_real_singleton, coe_projIcc_div hi]

private theorem two_zpow_one_sub_le_pow_add_one_sub_pow (N : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (2 : ℝ) ^ (1 - (N : ℤ)) ≤ p ^ N + (1 - p) ^ N := by
  obtain ⟨_, hconv⟩ := convexOn_pow (𝕜 := ℝ) N
  have hineq := hconv (Set.mem_Ici.mpr hp0) (Set.mem_Ici.mpr (sub_nonneg.mpr hp1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hmid] at hineq
  have hpow : (2 : ℝ) ^ (1 - (N : ℤ)) = 2 * (1 / 2 : ℝ) ^ N := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  rw [hpow]
  linarith

/-- For `N ≥ 1` and `i ≤ N`, the probability of hitting `{0, N}` in one step from `i` is
`(i / N) ^ N + (1 - i / N) ^ N`. -/
theorem wrightFisherKernel_apply_real_pair_zero_self {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    (wrightFisherKernel N i).real {0, N} = ((i : ℝ) / N) ^ N + (1 - (i : ℝ) / N) ^ N := by
  have hdisj : Disjoint ({0} : Set ℕ) {N} := Set.disjoint_singleton.mpr hN.ne
  rw [Set.insert_eq, measureReal_union hdisj (measurableSet_singleton N),
    wrightFisherKernel_apply, binomial_real_zero, binomial_real_self, coe_projIcc_div hi,
    add_comm]

/-- For `N ≥ 1`, from any state `i : ℕ`, the next state lies in `{0, N}` with probability at least
`2 ^ (1 - N)`. -/
theorem two_zpow_one_sub_le_wrightFisherKernel_apply_real_pair {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (2 : ℝ) ^ (1 - (N : ℤ)) ≤ (wrightFisherKernel N i).real {0, N} := by
  have hdisj : Disjoint ({0} : Set ℕ) {N} := Set.disjoint_singleton.mpr hN.ne
  set p := Set.projIcc 0 1 zero_le_one ((i : ℝ) / N)
  rw [Set.insert_eq, measureReal_union hdisj (measurableSet_singleton N),
    wrightFisherKernel_apply, binomial_real_zero, binomial_real_self, add_comm]
  exact two_zpow_one_sub_le_pow_add_one_sub_pow N p.property.left p.property.right

/-! ### One-step and multi-step moments -/

private theorem integral_natCast_binomial (N : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂binomial N p = (p : ℝ) * N := by
  have hlaw : HasLaw (id : ℝ → ℝ) Bin(ℝ, N, p) Bin(ℝ, N, p) := HasLaw.id
  have hmean := integral_of_hasLaw_binomial hlaw
  rw [integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id] at hmean
  exact hmean

private theorem integral_heterozygosity_binomial (N : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) * (N - k) ∂binomial N p = (N : ℝ) * ((N : ℝ) - 1) * p * (1 - p) := by
  have hsq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂binomial N p =
      (p : ℝ) * (1 - p) * N + ((p : ℝ) * N) ^ 2 := by
    have h := integral_sq_id_map_cast_binomial N p
    rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h
    exact h
  have hlin : (fun k : ℕ ↦ (k : ℝ) * ((N : ℝ) - k)) =
      fun k : ℕ ↦ (N : ℝ) * (k : ℝ) - (k : ℝ) ^ 2 := by
    funext k
    ring
  rw [hlin, integral_sub (integrable_binomial _) (integrable_binomial _), integral_const_mul,
    integral_natCast_binomial, hsq]
  ring

/-- The one-step expected allele count from `i ≤ N` is `i`. -/
theorem integral_wrightFisherKernel_apply {N i : ℕ} (hi : i ≤ N) :
    ∫ k : ℕ, (k : ℝ) ∂wrightFisherKernel N i = (i : ℝ) := by
  rw [wrightFisherKernel_apply, integral_natCast_binomial, coe_projIcc_div hi]
  rcases eq_or_ne N 0 with rfl | hN
  · have hi0 : i = 0 := Nat.le_zero.mp hi
    simp [hi0]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN)

/-- The one-step expected heterozygosity from `i ≤ N` shrinks by `1 - 1 / N`. -/
theorem integral_heterozygosity_wrightFisherKernel_apply {N i : ℕ} (hi : i ≤ N) :
    ∫ k : ℕ, (k : ℝ) * (N - k) ∂wrightFisherKernel N i =
      (1 - 1 / (N : ℝ)) * (i * (N - i)) := by
  rw [wrightFisherKernel_apply, integral_heterozygosity_binomial, coe_projIcc_div hi]
  rcases eq_or_ne N 0 with rfl | hN
  · have hi0 : i = 0 := Nat.le_zero.mp hi
    simp [hi0]
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hNr]

private theorem ae_le_wrightFisherKernel_pow_apply {N i : ℕ} (hi : i ≤ N) (n : ℕ) :
    ∀ᵐ k ∂(wrightFisherKernel N ^ n) i, k ≤ N := by
  rw [ae_iff]
  exact Kernel.pow_apply_compl_eq_zero (wrightFisherKernel N)
    measurableSet_Iic (isClosedSet_Iic_wrightFisherKernel N) n (mem_Iic.mpr hi)

private theorem integrable_of_ae_le {N : ℕ} {ρ : Measure ℕ} [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ k ∂ρ, k ≤ N) {f : ℕ → ℝ} :
    Integrable f ρ := by
  obtain ⟨C, hC⟩ := ((finite_Iic N).image fun k ↦ ‖f k‖).bddAbove
  refine ⟨Measurable.of_discrete.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C) ?_⟩
  filter_upwards [hρ] with k hk
  exact hC ⟨k, hk, rfl⟩

private theorem integral_measure_comp {κ : Kernel ℕ ℕ} {ρ : Measure ℕ}
    {f : ℕ → ℝ} (hf : Integrable f (κ ∘ₘ ρ)) :
    ∫ y, f y ∂(κ ∘ₘ ρ) = ∫ x, ∫ y, f y ∂κ x ∂ρ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa using Kernel.integral_comp hf

/-- After `n` generations started at `i ≤ N`, the expected allele count remains `i`. -/
theorem integral_wrightFisherKernel_pow_apply {N i : ℕ} (hi : i ≤ N) (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂(wrightFisherKernel N ^ n) i = (i : ℝ) := by
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    have hle := ae_le_wrightFisherKernel_pow_apply hi (n + 1)
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one] at hle ⊢
    rw [Kernel.integral_comp (integrable_of_ae_le hle)]
    have hcongr : (fun k ↦ ∫ j : ℕ, (j : ℝ) ∂wrightFisherKernel N k) =ᵐ[
        (wrightFisherKernel N ^ n) i] fun k ↦ (k : ℝ) := by
      filter_upwards [ae_le_wrightFisherKernel_pow_apply hi n] with k hk
      exact integral_wrightFisherKernel_apply hk
    rw [integral_congr_ae hcongr, ih]

/-- After `n` generations started at `i ≤ N`, the expected heterozygosity is
`(1 - 1 / N) ^ n * (i * (N - i))`. -/
theorem integral_heterozygosity_wrightFisherKernel_pow_apply {N i : ℕ} (hi : i ≤ N) (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) * (N - k) ∂(wrightFisherKernel N ^ n) i =
      (1 - 1 / (N : ℝ)) ^ n * (i * (N - i)) := by
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    have hle := ae_le_wrightFisherKernel_pow_apply hi (n + 1)
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one] at hle ⊢
    rw [Kernel.integral_comp (integrable_of_ae_le hle)]
    have hcongr : (fun k ↦ ∫ j : ℕ, (j : ℝ) * (N - j) ∂wrightFisherKernel N k) =ᵐ[
        (wrightFisherKernel N ^ n) i] fun k ↦ (1 - 1 / (N : ℝ)) * (k * (N - k)) := by
      filter_upwards [ae_le_wrightFisherKernel_pow_apply hi n] with k hk
      exact integral_heterozygosity_wrightFisherKernel_apply hk
    rw [integral_congr_ae hcongr, integral_const_mul, ih]
    ring

private theorem wrightFisherKernel_apply_compl_pair_le {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (wrightFisherKernel N j).real ({0, N}ᶜ) ≤
      ({0, N}ᶜ : Set ℕ).indicator (fun _ ↦ 1 - (2 : ℝ) ^ (1 - (N : ℤ))) j := by
  by_cases hj : j ∈ ({0, N}ᶜ : Set ℕ)
  · rw [Set.indicator_of_mem hj, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    exact sub_le_sub_left (two_zpow_one_sub_le_wrightFisherKernel_apply_real_pair hN j) 1
  · rw [Set.indicator_of_notMem hj]
    have hmem : j = 0 ∨ j = N := by
      rw [Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      exact hj
    rcases hmem with rfl | rfl
    · rw [wrightFisherKernel_zero]
      simp
    · rw [wrightFisherKernel_self]
      simp

private theorem wrightFisherKernel_pow_succ_real_compl_pair (N i n : ℕ) :
    ((wrightFisherKernel N ^ (n + 1)) i).real ({0, N}ᶜ) =
      ∫ j, (wrightFisherKernel N j).real ({0, N}ᶜ) ∂(wrightFisherKernel N ^ n) i := by
  have hmeas : MeasurableSet ({0, N}ᶜ : Set ℕ) := (Set.toFinite _).measurableSet.compl
  have h1 : ∀ ρ : Measure ℕ,
      ∫ x, ({0, N}ᶜ : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) x ∂ρ = ρ.real ({0, N}ᶜ) := fun ρ ↦ by
    rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, ← h1,
    Kernel.integral_comp ((integrable_const (1 : ℝ)).indicator hmeas)]
  congr 1 with j
  exact h1 (wrightFisherKernel N j)

/-- For `N ≥ 1`, the probability of not having been absorbed in `{0, N}` by generation `n` decays
at least geometrically with factor `1 - 2 ^ (1 - N)`. -/
theorem wrightFisherKernel_pow_apply_real_compl_pair_le {N : ℕ} (hN : 0 < N) (i n : ℕ) :
    ((wrightFisherKernel N ^ n) i).real ({0, N}ᶜ) ≤ (1 - (2 : ℝ) ^ (1 - (N : ℤ))) ^ n := by
  have hmeas : MeasurableSet ({0, N}ᶜ : Set ℕ) := (Set.toFinite _).measurableSet.compl
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, pow_zero]
    exact measureReal_le_one
  | succ n ih =>
    have hint1 : Integrable (fun j ↦ (wrightFisherKernel N j).real ({0, N}ᶜ))
        ((wrightFisherKernel N ^ n) i) :=
      ⟨Measurable.of_discrete.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun j ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)⟩
    have hnonneg : 0 ≤ 1 - (2 : ℝ) ^ (1 - (N : ℤ)) :=
      sub_nonneg.mpr ((zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))
    calc ((wrightFisherKernel N ^ (n + 1)) i).real ({0, N}ᶜ)
        = ∫ j, (wrightFisherKernel N j).real ({0, N}ᶜ) ∂(wrightFisherKernel N ^ n) i :=
          wrightFisherKernel_pow_succ_real_compl_pair N i n
      _ ≤ ∫ j, ({0, N}ᶜ : Set ℕ).indicator (fun _ ↦ 1 - (2 : ℝ) ^ (1 - (N : ℤ))) j
          ∂(wrightFisherKernel N ^ n) i :=
        integral_mono hint1 ((integrable_const _).indicator hmeas)
          (wrightFisherKernel_apply_compl_pair_le hN)
      _ = ((wrightFisherKernel N ^ n) i).real ({0, N}ᶜ) * (1 - (2 : ℝ) ^ (1 - (N : ℤ))) := by
        rw [integral_indicator_const _ hmeas, smul_eq_mul]
      _ ≤ (1 - (2 : ℝ) ^ (1 - (N : ℤ))) ^ n * (1 - (2 : ℝ) ^ (1 - (N : ℤ))) :=
        mul_le_mul_of_nonneg_right ih hnonneg
      _ = (1 - (2 : ℝ) ^ (1 - (N : ℤ))) ^ (n + 1) := by ring

/-! ### Pathwise invariance of `{0, …, N}` and almost-sure absorption -/

private theorem ae_forall_le_markovChainLaw {N : ℕ} {ν : Measure ℕ} (hν : ∀ᵐ x ∂ν, x ≤ N) :
    ∀ᵐ w ∂markovChainLaw ν (wrightFisherKernel N), ∀ n, w n ≤ N := by
  refine ae_all_iff.mpr fun n ↦ ?_
  rw [ae_iff]
  have hpre : {w : ℕ → ℕ | ¬ w n ≤ N} = (fun w : ℕ → ℕ ↦ w n) ⁻¹' (Iic N)ᶜ := by
    ext w; simp
  rw [hpre, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Iic.compl]
  cases n with
  | zero =>
    rw [markovChainLaw_map_eval_zero]
    exact ae_iff.mp hν
  | succ n =>
    rw [Measure.markovChainLaw_map_eval, Nat.add_comm n 1, Kernel.pow_add, pow_one,
      ← Measure.comp_assoc, Measure.bind_apply measurableSet_Iic.compl (Kernel.aemeasurable _)]
    have hzero : ∀ j : ℕ, wrightFisherKernel N j (Iic N)ᶜ = 0 := fun j ↦
      (prob_compl_eq_zero_iff measurableSet_Iic).mpr (wrightFisherKernel_apply_Iic N j)
    simp only [hzero, lintegral_zero]

/-- Started from any initial law supported on `{0, …, N}`, a neutral Wright–Fisher chain stays
in `{0, …, N}` at all times almost surely. -/
theorem wrightFisher_ae_forall_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ν : Measure ℕ}
    (hν : ∀ᵐ x ∂ν, x ≤ N) {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    ∀ᵐ ω ∂μ, ∀ n, X n ω ≤ N := by
  have hmeas : MeasurableSet {w : ℕ → ℕ | ∀ n, w n ≤ N} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ measurableSet_Iic.preimage (measurable_pi_apply n)
  exact (hlaw.ae_iff (measurableSet_setOfPred.mp hmeas)).mpr (ae_forall_le_markovChainLaw hν)

/-- Absorption at `0` is permanent for any neutral Wright–Fisher chain. -/
theorem wrightFisher_ae_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ν : Measure ℕ}
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → X m ω = 0 → X n ω = 0 := by
  have hmeas : MeasurableSet {w : ℕ → ℕ | ∀ m n, m ≤ n → w m = 0 → w n = 0} := by
    simp only [ofPred_forall]
    measurability
  exact (hlaw.ae_iff (measurableSet_setOfPred.mp hmeas)).mpr
    (Kernel.ae_markovChainLaw_eq_of_le (wrightFisherKernel_zero N) ν)

/-- Absorption at `N` is permanent for any neutral Wright–Fisher chain. -/
theorem wrightFisher_ae_eq_self_of_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ν : Measure ℕ}
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → X m ω = N → X n ω = N := by
  have hmeas : MeasurableSet {w : ℕ → ℕ | ∀ m n, m ≤ n → w m = N → w n = N} := by
    simp only [ofPred_forall]
    measurability
  exact (hlaw.ae_iff (measurableSet_setOfPred.mp hmeas)).mpr
    (Kernel.ae_markovChainLaw_eq_of_le (wrightFisherKernel_self N) ν)

private theorem measurableSet_exists_eq_zero_or_self (N : ℕ) :
    MeasurableSet {w : ℕ → ℕ | ∃ n, w n = 0 ∨ w n = N} := by
  simp only [ofPred_exists, ofPred_or]
  exact MeasurableSet.iUnion fun n ↦
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const).union
      (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)

private theorem ae_exists_eq_zero_or_self_markovChainLaw_dirac_pos {N : ℕ} (hN : 0 < N) (i : ℕ) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac i) (wrightFisherKernel N),
      ∃ n, w n = 0 ∨ w n = N := by
  set P := markovChainLaw (Measure.dirac i) (wrightFisherKernel N)
  set q : ℝ := 1 - (2 : ℝ) ^ (1 - (N : ℤ))
  have hq0 : 0 ≤ q :=
    sub_nonneg.mpr ((zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))
  have hq1 : q < 1 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - (N : ℤ)) := zpow_pos two_pos _
    linarith
  have hle : ∀ n : ℕ, P.real {w : ℕ → ℕ | ∀ k, w k ≠ 0 ∧ w k ≠ N} ≤ q ^ n := fun n ↦ by
    have hsub : {w : ℕ → ℕ | ∀ k, w k ≠ 0 ∧ w k ≠ N} ⊆
        (fun w : ℕ → ℕ ↦ w n) ⁻¹' ({0, N}ᶜ : Set ℕ) := fun w hw ↦ by
      simpa [not_or] using hw n
    have hmeas : MeasurableSet ({0, N}ᶜ : Set ℕ) := (Set.toFinite _).measurableSet.compl
    calc P.real {w : ℕ → ℕ | ∀ k, w k ≠ 0 ∧ w k ≠ N}
        ≤ P.real ((fun w : ℕ → ℕ ↦ w n) ⁻¹' ({0, N}ᶜ : Set ℕ)) := measureReal_mono hsub
      _ = ((wrightFisherKernel N ^ n) i).real ({0, N}ᶜ) := by
        rw [← map_measureReal_apply (measurable_pi_apply n) hmeas,
          Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
      _ ≤ q ^ n := wrightFisherKernel_pow_apply_real_compl_pair_le hN i n
  have hzero : P.real {w : ℕ → ℕ | ∀ k, w k ≠ 0 ∧ w k ≠ N} = 0 :=
    le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) hle)
      measureReal_nonneg
  rw [ae_iff]
  have hset : {w : ℕ → ℕ | ¬ ∃ n, w n = 0 ∨ w n = N} =
      {w : ℕ → ℕ | ∀ k, w k ≠ 0 ∧ w k ≠ N} := by
    ext w; simp [not_or]
  rw [hset, ← measureReal_eq_zero_iff]
  exact hzero

private theorem ae_exists_eq_zero_or_self_markovChainLaw_dirac (N i : ℕ) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac i) (wrightFisherKernel N),
      ∃ n, w n = 0 ∨ w n = N := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h1 : ∀ᵐ w ∂markovChainLaw (Measure.dirac i) (wrightFisherKernel 0), w 1 = 0 := by
      have hlaw := HasLaw.eval_markovChainLaw (Measure.dirac i) (wrightFisherKernel 0) HasLaw.id 1
      rw [pow_one, Measure.dirac_bind (Kernel.measurable _), wrightFisherKernel_apply,
        binomial_zero] at hlaw
      exact HasLaw.ae_eq_of_dirac hlaw
    filter_upwards [h1] with w hw
    exact ⟨1, Or.inl hw⟩
  · exact ae_exists_eq_zero_or_self_markovChainLaw_dirac_pos (Nat.pos_of_ne_zero hN) i

private theorem ae_exists_eq_zero_or_self_markovChainLaw (N : ℕ) (ν : Measure ℕ) :
    ∀ᵐ w ∂markovChainLaw ν (wrightFisherKernel N), ∃ n, w n = 0 ∨ w n = N := by
  rw [Measure.markovChainLaw_eq_comp]
  refine Measure.ae_comp_of_ae_ae (measurableSet_exists_eq_zero_or_self N)
    (ae_of_all _ fun i ↦ ?_)
  rw [Kernel.markovChainKernel_apply]
  exact ae_exists_eq_zero_or_self_markovChainLaw_dirac N i

/-- Every neutral Wright–Fisher chain almost surely reaches `0` or `N`. -/
theorem wrightFisher_ae_exists_eq_zero_or_self {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ν : Measure ℕ} {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    ∀ᵐ ω ∂μ, ∃ n, X n ω = 0 ∨ X n ω = N :=
  (hlaw.ae_iff (measurableSet_setOfPred.mp (measurableSet_exists_eq_zero_or_self N))).mpr
    (ae_exists_eq_zero_or_self_markovChainLaw N ν)

/-- Almost surely, a neutral Wright–Fisher chain is eventually absorbed at `0` or at `N`. -/
theorem wrightFisher_ae_eventually_eq_zero_or_self {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ν : Measure ℕ} {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    ∀ᵐ ω ∂μ, (∃ n, ∀ m, n ≤ m → X m ω = 0) ∨ (∃ n, ∀ m, n ≤ m → X m ω = N) := by
  filter_upwards [wrightFisher_ae_exists_eq_zero_or_self hlaw,
    wrightFisher_ae_eq_zero_of_le hlaw, wrightFisher_ae_eq_self_of_le hlaw] with ω hhit h0 hN
  obtain ⟨n, hn | hn⟩ := hhit
  · exact Or.inl ⟨n, fun m hnm ↦ h0 n m hnm hn⟩
  · exact Or.inr ⟨n, fun m hnm ↦ hN n m hnm hn⟩

/-! ### The martingale property -/

private theorem wrightFisher_setIntegral_succ_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ν : Measure ℕ} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω} (hX : ∀ n, Measurable (X n))
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ)
    (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[Filtration.natural X (fun k ↦ (hX k).stronglyMeasurable) n] s) :
    ∫ ω in s, (X n ω : ℝ) ∂μ = ∫ ω in s, (X (n + 1) ω : ℝ) ∂μ := by
  have : IsFiniteMeasure μ := hlaw.isFiniteMeasure
  have hs' : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance] s := by
    rwa [← Filtration.natural_eq_comap_prefix X (fun k ↦ (hX k).stronglyMeasurable) n]
  have hnext : (μ.restrict s).map (X (n + 1)) =
      wrightFisherKernel N ∘ₘ (μ.restrict s).map (X n) := by
    have h1 := congrArg (Measure.map fun w : ℕ → ℕ ↦ w 1)
      (hlaw.markovChainLaw_restrict_map_processShift hX n hs')
    rw [Measure.map_map (measurable_pi_apply 1) (measurable_processShift fun k ↦ hX (n + k)),
      Measure.markovChainLaw_map_eval, pow_one] at h1
    simpa only [Function.comp_def, processShift_apply] using h1
  have haele : ∀ k, ∀ᵐ ω ∂μ, X k ω ≤ N := fun k ↦ by
    filter_upwards [wrightFisher_ae_forall_le hν hlaw] with ω hω using hω k
  have hmap_le : ∀ᵐ k ∂(μ.restrict s).map (X n), k ≤ N :=
    (ae_map_iff (hX n).aemeasurable measurableSet_Iic).mpr (ae_restrict_of_ae (haele n))
  have hmap_next_le : ∀ᵐ k ∂(μ.restrict s).map (X (n + 1)), k ≤ N :=
    (ae_map_iff (hX (n + 1)).aemeasurable measurableSet_Iic).mpr (ae_restrict_of_ae (haele (n + 1)))
  have hcast : AEStronglyMeasurable (Nat.cast : ℕ → ℝ) ((μ.restrict s).map (X n)) :=
    Measurable.of_discrete.aestronglyMeasurable
  have hcast' : AEStronglyMeasurable (Nat.cast : ℕ → ℝ) ((μ.restrict s).map (X (n + 1))) :=
    Measurable.of_discrete.aestronglyMeasurable
  calc ∫ ω in s, (X n ω : ℝ) ∂μ
      = ∫ k : ℕ, (k : ℝ) ∂(μ.restrict s).map (X n) :=
        (integral_map (hX n).aemeasurable hcast).symm
    _ = ∫ k : ℕ, (∫ j : ℕ, (j : ℝ) ∂wrightFisherKernel N k) ∂(μ.restrict s).map (X n) :=
        integral_congr_ae (by
          filter_upwards [hmap_le] with k hk
          exact (integral_wrightFisherKernel_apply hk).symm)
    _ = ∫ j : ℕ, (j : ℝ) ∂(wrightFisherKernel N ∘ₘ (μ.restrict s).map (X n)) :=
        (integral_measure_comp (by rw [← hnext]; exact integrable_of_ae_le hmap_next_le)).symm
    _ = ∫ j : ℕ, (j : ℝ) ∂(μ.restrict s).map (X (n + 1)) := by rw [← hnext]
    _ = ∫ ω in s, (X (n + 1) ω : ℝ) ∂μ :=
        integral_map (hX (n + 1)).aemeasurable hcast'

/-- For any finite initial law supported on `{0, …, N}`, the allele count of a measurable neutral
Wright–Fisher chain is a martingale for its natural filtration. -/
theorem wrightFisher_martingale_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ν : Measure ℕ} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω} (hX : ∀ n, Measurable (X n))
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    Martingale (fun n ω ↦ (X n ω : ℝ)) (Filtration.natural X fun n ↦ (hX n).stronglyMeasurable)
      μ := by
  have : IsFiniteMeasure μ := hlaw.isFiniteMeasure
  have hadp : StronglyAdapted (Filtration.natural X fun n ↦ (hX n).stronglyMeasurable)
      (fun n ω ↦ (X n ω : ℝ)) := fun n ↦
    continuous_of_discreteTopology.comp_stronglyMeasurable
      (Filtration.stronglyAdapted_natural (fun k ↦ (hX k).stronglyMeasurable) n)
  have hint : ∀ n, Integrable (fun ω ↦ (X n ω : ℝ)) μ := fun n ↦
    ⟨((continuous_of_discreteTopology.measurable).comp (hX n)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := (N : ℝ)) (by
        filter_upwards [wrightFisher_ae_forall_le hν hlaw] with ω hω
        rw [Real.norm_natCast]
        exact Nat.cast_le.mpr (hω n))⟩
  exact martingale_of_setIntegral_eq_succ hadp hint fun n _ hs ↦
    wrightFisher_setIntegral_succ_eq hν hX hlaw n hs

/-- The number of copies of an allele in the neutral Wright–Fisher model started at `i ≤ N` is a
martingale for its natural filtration. -/
theorem wrightFisher_martingale {Ω : Type*} [MeasurableSpace Ω] {N i : ℕ} (hi : i ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω} (hX : ∀ n, Measurable (X n))
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac i) (wrightFisherKernel N)) μ) :
    Martingale (fun n ω ↦ (X n ω : ℝ)) (Filtration.natural X fun n ↦ (hX n).stronglyMeasurable)
      μ :=
  wrightFisher_martingale_of_ae_le (by simpa [ae_dirac_iff measurableSet_Iic] using hi) hX hlaw

/-! ### Mean, fixation, extinction, and heterozygosity decay -/

/-- For any finite initial law supported on `{0, …, N}`, the expected allele count is constant
across generations. -/
theorem wrightFisher_integral_eq_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ν : Measure ℕ} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) (n : ℕ) :
    ∫ ω, (X n ω : ℝ) ∂μ = ∫ x : ℕ, (x : ℝ) ∂ν := by
  have heval := HasLaw.eval_markovChainLaw ν (wrightFisherKernel N) hlaw n
  have hle : ∀ᵐ k ∂((wrightFisherKernel N ^ n) ∘ₘ ν), k ≤ N := by
    rw [← heval.map_eq, ae_map_iff heval.aemeasurable measurableSet_Iic]
    filter_upwards [wrightFisher_ae_forall_le hν hlaw] with ω hω using hω n
  have hcomp : ∫ ω, (X n ω : ℝ) ∂μ = ∫ k : ℕ, (k : ℝ) ∂((wrightFisherKernel N ^ n) ∘ₘ ν) :=
    heval.integral_comp Measurable.of_discrete.aestronglyMeasurable
  rw [hcomp, integral_measure_comp (integrable_of_ae_le hle)]
  refine integral_congr_ae ?_
  filter_upwards [hν] with i hi
  exact integral_wrightFisherKernel_pow_apply hi n

/-- Started at `i ≤ N`, the expected allele count in generation `n` of a neutral Wright–Fisher
chain is `i`. -/
theorem wrightFisher_integral_eq {Ω : Type*} [MeasurableSpace Ω] {N i : ℕ} (hi : i ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac i) (wrightFisherKernel N)) μ)
    (n : ℕ) :
    ∫ ω, (X n ω : ℝ) ∂μ = (i : ℝ) := by
  simpa [integral_dirac] using wrightFisher_integral_eq_of_ae_le
    (by simpa [ae_dirac_iff measurableSet_Iic] using hi) hlaw n

private theorem ae_tendsto_indicator_fixation {N : ℕ} (hN : 0 < N) (ν : Measure ℕ) :
    ∀ᵐ w ∂markovChainLaw ν (wrightFisherKernel N),
      Tendsto (fun n ↦ (w n : ℝ)) atTop
        (𝓝 ({w : ℕ → ℕ | ∃ n, w n = N}.indicator (fun _ ↦ (N : ℝ)) w)) := by
  set P := markovChainLaw ν (wrightFisherKernel N)
  have hcoord : HasLaw (fun (w : ℕ → ℕ) n ↦ w n) P P := HasLaw.id
  filter_upwards [wrightFisher_ae_eventually_eq_zero_or_self hcoord,
    wrightFisher_ae_eq_self_of_le hcoord] with w hw hNstay
  rcases hw with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hnotF : w ∉ {w : ℕ → ℕ | ∃ n, w n = N} := by
      rintro ⟨m, hm⟩
      have h0 : w (max k m) = 0 := hk (max k m) (le_max_left k m)
      have h1 : w (max k m) = N := hNstay m (max k m) (le_max_right k m) hm
      exact hN.ne (h0.symm.trans h1)
    rw [Set.indicator_of_notMem hnotF]
    exact tendsto_atTop_of_eventually_const (i₀ := k) fun m hkm ↦ by
      rw [hk m hkm]
      simp
  · have hmemF : w ∈ {w : ℕ → ℕ | ∃ n, w n = N} := ⟨k, hk k le_rfl⟩
    rw [Set.indicator_of_mem hmemF]
    exact tendsto_atTop_of_eventually_const (i₀ := k) fun m hkm ↦ congrArg Nat.cast (hk m hkm)

private theorem fixation_markovChainLaw_of_ae_le {N : ℕ} (hN : 0 < N)
    {ν : Measure ℕ} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ≤ N) :
    (markovChainLaw ν (wrightFisherKernel N)).real {w : ℕ → ℕ | ∃ n, w n = N} =
      (∫ x : ℕ, (x : ℝ) ∂ν) / N := by
  set P := markovChainLaw ν (wrightFisherKernel N)
  set F : Set (ℕ → ℕ) := {w : ℕ → ℕ | ∃ n, w n = N}
  have hF : MeasurableSet F := by
    simp only [F, ofPred_exists]
    measurability
  have hdom : Tendsto (fun n ↦ ∫ w, (w n : ℝ) ∂P) atTop
      (𝓝 (∫ w, F.indicator (fun _ ↦ (N : ℝ)) w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (N : ℝ))
      (fun n ↦ (Measurable.of_discrete.comp (measurable_pi_apply n)).aestronglyMeasurable)
      (integrable_const (N : ℝ)) (fun n ↦ ?_) (ae_tendsto_indicator_fixation hN ν)
    filter_upwards [ae_forall_le_markovChainLaw hν] with w hw
    rw [Real.norm_natCast]
    exact Nat.cast_le.mpr (hw n)
  have hconst : Tendsto (fun n ↦ ∫ w, (w n : ℝ) ∂P) atTop (𝓝 (∫ x : ℕ, (x : ℝ) ∂ν)) := by
    have hcoord : HasLaw (fun (w : ℕ → ℕ) n ↦ w n) P P := HasLaw.id
    simp_rw [wrightFisher_integral_eq_of_ae_le hν hcoord]
    exact tendsto_const_nhds
  have heq : P.real F * (N : ℝ) = ∫ x : ℕ, (x : ℝ) ∂ν := by
    simpa only [integral_indicator_const _ hF, smul_eq_mul] using tendsto_nhds_unique hdom hconst
  exact (eq_div_iff (Nat.cast_ne_zero.mpr hN.ne')).mpr heq

/-- For `N ≥ 1` and any finite initial law `ν` supported on `{0, …, N}`, the real measure of the
fixation event `{∃ n, X n = N}` equals `(∫ x, x ∂ν) / N`. -/
theorem wrightFisher_fixation_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {ν : Measure ℕ} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    μ.real {ω | ∃ n, X n ω = N} = (∫ x : ℕ, (x : ℝ) ∂ν) / N := by
  have hmeas : MeasurableSet {w : ℕ → ℕ | ∃ n, w n = N} := by
    simp only [ofPred_exists]
    measurability
  rw [hlaw.measureReal_eq hmeas, fixation_markovChainLaw_of_ae_le hN hν]

/-- In the neutral Wright–Fisher model, an allele initially present in `i ≤ N` copies among `N ≥ 1`
genes is fixed with probability `i / N`. -/
theorem wrightFisher_fixation {Ω : Type*} [MeasurableSpace Ω] {N i : ℕ} (hN : 0 < N) (hi : i ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac i) (wrightFisherKernel N)) μ) :
    μ.real {ω | ∃ n, X n ω = N} = (i : ℝ) / N := by
  simpa [integral_dirac] using wrightFisher_fixation_of_ae_le hN
    (by simpa [ae_dirac_iff measurableSet_Iic] using hi) hlaw

/-- For `N ≥ 1` and any finite initial law `ν` supported on `{0, …, N}`, the real measure of the
extinction event `{∃ n, X n = 0}` equals `ν.real Set.univ - (∫ x, x ∂ν) / N`. -/
theorem wrightFisher_extinction_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {ν : Measure ℕ} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) :
    μ.real {ω | ∃ n, X n ω = 0} = ν.real Set.univ - (∫ x : ℕ, (x : ℝ) ∂ν) / N := by
  have hmeas0 : MeasurableSet {w : ℕ → ℕ | ∃ n, w n = 0} := by
    simp only [ofPred_exists]
    measurability
  have hmeasN : MeasurableSet {w : ℕ → ℕ | ∃ n, w n = N} := by
    simp only [ofPred_exists]
    measurability
  have hae : ({w : ℕ → ℕ | ∃ n, w n = 0} : Set (ℕ → ℕ)) =ᵐ[
      markovChainLaw ν (wrightFisherKernel N)]
      {w : ℕ → ℕ | ∃ n, w n = N}ᶜ := by
    filter_upwards [ae_exists_eq_zero_or_self_markovChainLaw N ν,
      Kernel.ae_markovChainLaw_eq_of_le (wrightFisherKernel_zero N) ν,
      Kernel.ae_markovChainLaw_eq_of_le (wrightFisherKernel_self N) ν] with
      w hhit h0 hNstay
    simp only [mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro ⟨m, hm⟩ ⟨k, hk⟩
      have h1 : w (max m k) = 0 := h0 m (max m k) (le_max_left m k) hm
      have h2 : w (max m k) = N := hNstay k (max m k) (le_max_right m k) hk
      exact hN.ne (h1.symm.trans h2)
    · intro hnotN
      obtain ⟨m, hm | hm⟩ := hhit
      · exact ⟨m, hm⟩
      · exact absurd ⟨m, hm⟩ hnotN
  have huniv : (markovChainLaw ν (wrightFisherKernel N)).real Set.univ = ν.real Set.univ := by
    have h0 := congrArg (fun ρ : Measure ℕ ↦ ρ.real Set.univ)
      (markovChainLaw_map_eval_zero ν (wrightFisherKernel N))
    rwa [map_measureReal_apply (measurable_pi_apply 0) MeasurableSet.univ, preimage_univ] at h0
  rw [hlaw.measureReal_eq hmeas0, measureReal_congr hae, measureReal_compl hmeasN, huniv,
    fixation_markovChainLaw_of_ae_le hN hν]

/-- In the neutral Wright–Fisher model, an allele initially present in `i ≤ N` copies among `N ≥ 1`
genes becomes extinct with probability `1 - i / N`. -/
theorem wrightFisher_extinction {Ω : Type*} [MeasurableSpace Ω] {N i : ℕ} (hN : 0 < N)
    (hi : i ≤ N) {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac i) (wrightFisherKernel N)) μ) :
    μ.real {ω | ∃ n, X n ω = 0} = 1 - (i : ℝ) / N := by
  simpa [integral_dirac, probReal_univ] using wrightFisher_extinction_of_ae_le hN
    (by simpa [ae_dirac_iff measurableSet_Iic] using hi) hlaw

/-- For any finite initial law `ν` supported on `{0, …, N}`, expected heterozygosity decays by the
factor `1 - 1 / N` in each generation. -/
theorem wrightFisher_heterozygosity_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ν : Measure ℕ} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν (wrightFisherKernel N)) μ) (n : ℕ) :
    ∫ ω, (X n ω : ℝ) * (N - X n ω) ∂μ =
      (1 - 1 / (N : ℝ)) ^ n * ∫ x : ℕ, (x : ℝ) * (N - x) ∂ν := by
  have heval := HasLaw.eval_markovChainLaw ν (wrightFisherKernel N) hlaw n
  have hle : ∀ᵐ k ∂((wrightFisherKernel N ^ n) ∘ₘ ν), k ≤ N := by
    rw [← heval.map_eq, ae_map_iff heval.aemeasurable measurableSet_Iic]
    filter_upwards [wrightFisher_ae_forall_le hν hlaw] with ω hω using hω n
  have hcomp : ∫ ω, (X n ω : ℝ) * (N - X n ω) ∂μ =
      ∫ k : ℕ, (k : ℝ) * (N - k) ∂((wrightFisherKernel N ^ n) ∘ₘ ν) :=
    heval.integral_comp (f := fun k : ℕ ↦ (k : ℝ) * (N - k))
      Measurable.of_discrete.aestronglyMeasurable
  rw [hcomp, integral_measure_comp (integrable_of_ae_le hle)]
  have hcongr : (fun i : ℕ ↦ ∫ k : ℕ, (k : ℝ) * (N - k) ∂(wrightFisherKernel N ^ n) i) =ᵐ[ν]
      fun i : ℕ ↦ (1 - 1 / (N : ℝ)) ^ n * (i * (N - i)) := by
    filter_upwards [hν] with i hi
    exact integral_heterozygosity_wrightFisherKernel_pow_apply hi n
  rw [integral_congr_ae hcongr, integral_const_mul]

/-- The expected heterozygosity of the neutral Wright–Fisher model started at `i ≤ N` decays by
the factor `1 - 1 / N` in each generation. -/
theorem wrightFisher_heterozygosity {Ω : Type*} [MeasurableSpace Ω] {N i : ℕ} (hi : i ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac i) (wrightFisherKernel N)) μ)
    (n : ℕ) :
    ∫ ω, (X n ω : ℝ) * (N - X n ω) ∂μ = (1 - 1 / (N : ℝ)) ^ n * (i * (N - i)) := by
  simpa [integral_dirac] using wrightFisher_heterozygosity_of_ae_le
    (by simpa [ae_dirac_iff measurableSet_Iic] using hi) hlaw n

/-- The expected probability `2 * X n * (N - X n) / N ^ 2` that two genes drawn with replacement
at generation `n` carry different alleles decays by `1 - 1 / N` per generation. -/
theorem wrightFisher_heterozygosity_prob {Ω : Type*} [MeasurableSpace Ω] {N i : ℕ} (hi : i ≤ N)
    {X : ℕ → Ω → ℕ} {μ : Measure Ω}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac i) (wrightFisherKernel N)) μ)
    (n : ℕ) :
    ∫ ω, 2 * (X n ω : ℝ) * (N - X n ω) / (N : ℝ) ^ 2 ∂μ =
      (1 - 1 / (N : ℝ)) ^ n * (2 * (i : ℝ) * (N - i) / (N : ℝ) ^ 2) := by
  have hrewrite : (fun ω ↦ 2 * (X n ω : ℝ) * (N - X n ω) / (N : ℝ) ^ 2) =
      fun ω ↦ (2 / (N : ℝ) ^ 2) * ((X n ω : ℝ) * (N - X n ω)) := by
    funext ω
    ring
  rw [hrewrite, integral_const_mul, wrightFisher_heterozygosity hi hlaw n]
  ring

/-! ### Worked check and sharpness examples -/

/-- For `N = 2` and `i = 1`, the one-step transition probabilities are `1/4, 1/2, 1/4`, the
fixation probability is `1/2`, and the one-step expected heterozygosity is `1/2`. -/
example :
    (wrightFisherKernel 2 1).real {0} = 1 / 4 ∧
      (wrightFisherKernel 2 1).real {1} = 1 / 2 ∧
      (wrightFisherKernel 2 1).real {2} = 1 / 4 ∧
      (markovChainLaw (Measure.dirac 1) (wrightFisherKernel 2)).real {w | ∃ n, w n = 2} = 1 / 2 ∧
      ∫ w, (w 1 : ℝ) * (2 - w 1) ∂markovChainLaw (Measure.dirac 1) (wrightFisherKernel 2) =
        1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wrightFisherKernel_apply_real_singleton (by omega)]; norm_num
  · rw [wrightFisherKernel_apply_real_singleton (by omega)]; norm_num
  · rw [wrightFisherKernel_apply_real_singleton (by omega)]; norm_num
  · simpa using wrightFisher_fixation (N := 2) (i := 1) (by omega) (by omega)
      (X := fun n (w : ℕ → ℕ) ↦ w n) HasLaw.id
  · have h := wrightFisher_heterozygosity (N := 2) (i := 1) (by omega)
      (X := fun n (w : ℕ → ℕ) ↦ w n) HasLaw.id 1
    norm_num at h
    exact h

/-- Sharpness of `0 < N` in `wrightFisher_fixation`: for `N = 0` and `i = 0`, the chain starts at
`0 = N`, so fixation has probability `1`, whereas `0 / 0 = 0`. -/
example :
    (markovChainLaw (Measure.dirac 0) (wrightFisherKernel 0)).real {w | ∃ n, w n = 0} ≠
      (0 : ℝ) / (0 : ℕ) := by
  have h1 : (markovChainLaw (Measure.dirac 0) (wrightFisherKernel 0)).real {w | ∃ n, w n = 0} =
      1 := by
    have hmem : (fun _ : ℕ ↦ (0 : ℕ)) ∈ {w : ℕ → ℕ | ∃ n, w n = 0} := ⟨0, rfl⟩
    rw [markovChainLaw_dirac_of_apply_eq_dirac (wrightFisherKernel_zero 0), measureReal_def,
      Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]
  rw [h1]
  norm_num

/-- Sharpness of `i ≤ N` in `wrightFisher_martingale` and `wrightFisher_fixation`: for `N = 1`
and `i = 2`, the clipped success probability is `1`, so `X 0 = 2` and `X 1 = 1` almost surely;
the process is not a martingale and fixation has probability `1 ≠ 2 / 1`. -/
example :
    ¬ Martingale (fun n (w : ℕ → ℕ) ↦ (w n : ℝ))
        (Filtration.natural (fun n (w : ℕ → ℕ) ↦ w n)
          fun n ↦ (measurable_pi_apply n).stronglyMeasurable)
        (markovChainLaw (Measure.dirac 2) (wrightFisherKernel 1)) ∧
      (markovChainLaw (Measure.dirac 2) (wrightFisherKernel 1)).real {w | ∃ n, w n = 1} ≠
        (2 : ℝ) / (1 : ℕ) := by
  set P := markovChainLaw (Measure.dirac 2) (wrightFisherKernel 1)
  have h0 : P.map (fun w : ℕ → ℕ ↦ w 0) = Measure.dirac 2 := markovChainLaw_map_eval_zero _ _
  have h1 : P.map (fun w : ℕ → ℕ ↦ w 1) = Measure.dirac 1 := by
    rw [markovChainLaw_dirac_map_eval_one, wrightFisherKernel_apply_of_ge (by omega) (by omega)]
  constructor
  · intro hM
    have heq := hM.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
    simp only [Measure.restrict_univ] at heq
    have hi0 : ∫ w, (w 0 : ℝ) ∂P = 2 := by
      rw [← integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, h0, integral_dirac]
      norm_num
    have hi1 : ∫ w, (w 1 : ℝ) ∂P = 1 := by
      rw [← integral_map (measurable_pi_apply 1).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, h1, integral_dirac]
      norm_num
    linarith
  · have hfix : P.real {w | ∃ n, w n = 1} = 1 := by
      have hae : ∀ᵐ w ∂P, w 1 = 1 :=
        HasLaw.ae_eq_of_dirac ⟨(measurable_pi_apply 1).aemeasurable, h1⟩
      have hsub : {w : ℕ → ℕ | w 1 = 1} ⊆ {w : ℕ → ℕ | ∃ n, w n = 1} := fun w hw ↦ ⟨1, hw⟩
      refine le_antisymm measureReal_le_one ?_
      calc (1 : ℝ) = P.real {w | w 1 = 1} := by
            rw [measureReal_congr (ae_eq_univ.mpr hae), probReal_univ]
        _ ≤ P.real {w | ∃ n, w n = 1} := measureReal_mono hsub
    rw [hfix]
    norm_num

/-- Sharpness of `i ≤ N` in `wrightFisher_heterozygosity`: for `N = 2` and `i = 3`, the chain
jumps deterministically to `2` at time `1`, where heterozygosity vanishes, whereas the formula
yields `-3 / 2`. -/
example :
    ∫ w, (w 1 : ℝ) * (2 - w 1) ∂markovChainLaw (Measure.dirac 3) (wrightFisherKernel 2) ≠
      (1 - 1 / (2 : ℝ)) ^ 1 * (3 * (2 - 3)) := by
  have h1 : (markovChainLaw (Measure.dirac 3) (wrightFisherKernel 2)).map
      (fun w : ℕ → ℕ ↦ w 1) = Measure.dirac 2 := by
    rw [markovChainLaw_dirac_map_eval_one, wrightFisherKernel_apply_of_ge (by omega) (by omega)]
  have hint : ∫ w, (w 1 : ℝ) * (2 - w 1)
      ∂markovChainLaw (Measure.dirac 3) (wrightFisherKernel 2) = 0 := by
    have hcomp := integral_map (μ := markovChainLaw (Measure.dirac 3) (wrightFisherKernel 2))
      (f := fun k : ℕ ↦ (k : ℝ) * (2 - k)) (measurable_pi_apply 1).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable
    rw [h1, integral_dirac] at hcomp
    simpa using hcomp.symm
  rw [hint]
  norm_num

end TauCeti.Probability
