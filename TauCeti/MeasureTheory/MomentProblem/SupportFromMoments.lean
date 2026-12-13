/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Supports of measures from their moments

For a measure `μ` on `ℝ^ι` with every polynomial integrable, this file reads off sets carrying `μ`
from its moments.

## Main statements

* `TauCeti.measure_lt_abs_eq_zero_of_integral_pow_le`: if `∫ f^{2n} dμ ≤ M c^{2n}` for all `n`,
  then `|f| ≤ c` almost everywhere (Markov's inequality for the even moments).
* `TauCeti.measure_compl_eq_zero_iff_integral_pow_le`: **supports from moment growth**. The
  measure `μ` is carried by `{x | |gⱼ(x)| ≤ cⱼ for all j}` exactly when
  `∫ gⱼ^{2n} dμ ≤ Mⱼ cⱼ^{2n}` for all `n` and some `Mⱼ`.
* `TauCeti.Measure.ext_of_forall_integral_eval_eq_of_support`: a finite measure carried by a
  compact set is determined by its moments among all measures with finite moments.
* `TauCeti.integral_eq_zero_and_measure_compl_zeroLocus`: **support in a zero set**. If
  `∫ p dμ ≥ 0` for every `p` in an ideal `I`, then `∫ p dμ = 0` on `I` and `μ` is carried by
  the zero set of `I`.

## Implementation notes

For moment growth, Markov's inequality gives `μ{|g| ≥ γ} ≤ M (c/γ)^{2n} → 0` for `γ > c`, and
`{|g| > c}` is the countable union of the sets `{|g| ≥ c + 1/(k + 1)}`. For the zero set,
`±p ∈ I` gives `∫ p dμ = 0`, `p² ∈ I` gives `p = 0` almost everywhere, and by Hilbert's basis
theorem the zero set of `I` is that of finitely many generators.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Propositions 12.15, 12.17 and 12.19, pp. 291–292.
-/

public section

open MeasureTheory MvPolynomial Set Filter Topology

namespace TauCeti

variable {ι : Type*} {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Markov's inequality for even moments.** If `∫ f^{2n} dμ ≤ M c^{2n}` for all `n`, with
`f^{2n}` integrable, then `|f| ≤ c` almost everywhere. -/
theorem measure_lt_abs_eq_zero_of_integral_pow_le [IsFiniteMeasure μ] {f : X → ℝ} {c M : ℝ}
    (hc : 0 ≤ c) (hf : ∀ n : ℕ, Integrable (fun x ↦ f x ^ (2 * n)) μ)
    (hM : ∀ n : ℕ, ∫ x, f x ^ (2 * n) ∂μ ≤ M * c ^ (2 * n)) :
    μ {x | c < |f x|} = 0 := by
  -- the sets `{γ ≤ |f|}` with `γ > c` are null
  have hγ (γ : ℝ) (hcγ : c < γ) : μ {x | γ ≤ |f x|} = 0 := by
    have hγ0 : 0 < γ := hc.trans_lt hcγ
    have hle (n : ℕ) : μ.real {x | γ ≤ |f x|} ≤ M * (c / γ) ^ (2 * n) := by
      have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x ↦
        (even_two_mul n).pow_nonneg (f x)) (hf n) (γ ^ (2 * n))
      have hsub : {x | γ ≤ |f x|} ⊆ {x | γ ^ (2 * n) ≤ f x ^ (2 * n)} := fun x hx ↦ by
        rw [mem_ofPred_eq, ← (even_two_mul n).pow_abs (f x)]
        exact pow_le_pow_left₀ hγ0.le hx _
      have hpos : 0 < γ ^ (2 * n) := pow_pos hγ0 _
      rw [div_pow, mul_div_assoc', le_div_iff₀ hpos, mul_comm]
      exact ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans h).trans (hM n)
    have hlim : Tendsto (fun n : ℕ ↦ M * (c / γ) ^ (2 * n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ ((c / γ) ^ 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (pow_lt_one₀ (by positivity) ((div_lt_one hγ0).2 hcγ) two_ne_zero)
      simpa [← pow_mul] using this.const_mul M
    have h0 : μ.real {x | γ ≤ |f x|} ≤ 0 := ge_of_tendsto' hlim hle
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)
  -- `{c < |f|}` is the union of `{c + 1/(k+1) ≤ |f|}`
  have : {x | c < |f x|} = ⋃ k : ℕ, {x | c + 1 / (k + 1) ≤ |f x|} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (lt_add_of_pos_right c (by positivity)) hk⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨k, by linarith⟩
  rw [this, measure_iUnion_null_iff]
  exact fun k ↦ hγ _ (lt_add_of_pos_right c (by positivity))

/-- **Supports from moment growth.** A measure on `ℝ^ι` with every polynomial integrable is carried
by `{x | |gⱼ(x)| ≤ cⱼ for all j}` exactly when `∫ gⱼ^{2n} dμ ≤ Mⱼ cⱼ^{2n}` for all `n` and some
`Mⱼ`. -/
theorem measure_compl_eq_zero_iff_integral_pow_le {μ : Measure (ι → ℝ)} {m : ℕ}
    (g : Fin m → MvPolynomial ι ℝ) (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hμ : ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ) :
    μ {x | ∀ j, |eval x (g j)| ≤ c j}ᶜ = 0 ↔
      ∃ M : Fin m → ℝ, ∀ j (n : ℕ), ∫ x, eval x (g j) ^ (2 * n) ∂μ ≤ M j * c j ^ (2 * n) := by
  have : IsFiniteMeasure μ := by
    have := hμ 1
    simp only [map_one] at this
    exact (integrable_const_iff.1 this).resolve_left one_ne_zero
  have hpow (j : Fin m) (n : ℕ) : Integrable (fun x ↦ eval x (g j) ^ (2 * n)) μ := by
    simpa using hμ (g j ^ (2 * n))
  have hcompl : {x | ∀ j, |eval x (g j)| ≤ c j}ᶜ = ⋃ j, {x | c j < |eval x (g j)|} := by
    ext x
    simp
  refine ⟨fun h ↦ ⟨fun _ ↦ μ.real univ, fun j n ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · have hae : ∀ᵐ x ∂μ, eval x (g j) ^ (2 * n) ≤ c j ^ (2 * n) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
      simp only [mem_compl_iff, not_not, mem_ofPred_eq] at hx
      rw [← (even_two_mul n).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _
    calc ∫ x, eval x (g j) ^ (2 * n) ∂μ ≤ ∫ _, c j ^ (2 * n) ∂μ :=
          integral_mono_ae (hpow j n) (integrable_const _) hae
      _ = μ.real univ * c j ^ (2 * n) := by simp
  · rw [hcompl, measure_iUnion_null_iff]
    exact fun j ↦ measure_lt_abs_eq_zero_of_integral_pow_le (hc j) (hpow j) (hM j)

/-- **Support in a zero set.** If every polynomial is integrable and `∫ p dμ ≥ 0` for `p` in an
ideal `I`, then `∫ p dμ = 0` on `I` and `μ` is carried by the zero set of `I`. -/
theorem integral_eq_zero_and_measure_compl_zeroLocus [Finite ι] {μ : Measure (ι → ℝ)}
    (hμ : ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ)
    (I : Ideal (MvPolynomial ι ℝ)) (hI : ∀ p ∈ I, 0 ≤ ∫ x, eval x p ∂μ) :
    (∀ p ∈ I, ∫ x, eval x p ∂μ = 0) ∧ μ {x | ∀ p ∈ I, eval x p = 0}ᶜ = 0 := by
  have h0 (p : MvPolynomial ι ℝ) (hp : p ∈ I) : ∫ x, eval x p ∂μ = 0 := by
    have := hI (-p) (I.neg_mem hp)
    simp only [map_neg, integral_neg, neg_nonneg] at this
    exact le_antisymm this (hI p hp)
  refine ⟨h0, ?_⟩
  -- each `p ∈ I` vanishes almost everywhere, since `∫ p² dμ = 0`
  have hae (p : MvPolynomial ι ℝ) (hp : p ∈ I) : μ {x | eval x p ≠ 0} = 0 := by
    have h := h0 (p * p) (I.mul_mem_left p hp)
    simp only [map_mul] at h
    have := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (eval x p))
      (by simpa using hμ (p * p))).1 h
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [this] with x hx
    simpa using hx
  -- by Hilbert's basis theorem, `I` is spanned by finitely many polynomials
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsub : {x | ∀ p ∈ I, eval x p = 0}ᶜ ⊆ ⋃ p ∈ s, {x | eval x p ≠ 0} := by
    intro x hx
    by_contra hx'
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hx'
    refine hx fun p hp ↦ ?_
    have : I ≤ RingHom.ker (eval x) := hs ▸ Ideal.span_le.2 fun q hq ↦ hx' q hq
    exact this hp
  refine measure_mono_null hsub ((measure_biUnion_null_iff s.countable_toSet).2 fun p hp ↦ ?_)
  exact hae p (hs ▸ Ideal.subset_span hp)

/-- **Determinacy of compactly carried measures.** A finite measure `μ` carried by a compact set
is determined by its moments among all measures with every polynomial integrable. -/
theorem Measure.ext_of_forall_integral_eval_eq_of_support [Finite ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] (hμ : μ Kᶜ = 0)
    (hν : ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) ν)
    (hmom : ∀ p : MvPolynomial ι ℝ, ∫ x, eval x p ∂μ = ∫ x, eval x p ∂ν) : μ = ν := by
  have := Fintype.ofFinite ι
  have : IsFiniteMeasure ν := by
    have := hν 1
    simp only [map_one] at this
    exact (integrable_const_iff.1 this).resolve_left one_ne_zero
  -- `K` lies in the cube `B = {‖x‖ ≤ R}`, which carries `μ`
  obtain ⟨R, hR0, hKR⟩ : ∃ R, 0 ≤ R ∧ K ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, hR.trans (Metric.closedBall_subset_closedBall
      (le_max_left _ _))⟩
  have hμB : μ (Metric.closedBall 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hKR) hμ
  -- the even moments of each coordinate under `ν` grow at most like `R^{2n}`, so `ν` is carried
  -- by `B` as well
  have hνB : ν (Metric.closedBall 0 R)ᶜ = 0 := by
    have hsub : (Metric.closedBall (0 : ι → ℝ) R)ᶜ ⊆ ⋃ i, {x | R < |x i|} := by
      intro x hx
      simp only [mem_compl_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0,
        Real.norm_eq_abs, not_forall, not_le] at hx
      simpa using hx
    refine measure_mono_null hsub ((measure_iUnion_null_iff).2 fun i ↦ ?_)
    refine measure_lt_abs_eq_zero_of_integral_pow_le (M := μ.real univ) hR0
      (fun n ↦ by simpa using hν (X i ^ (2 * n))) fun n ↦ ?_
    have hae : ∀ᵐ x ∂μ, |x i| ≤ R := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμB] with x hx
      rw [notMem_compl_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0] at hx
      exact hx i
    have hint : Integrable (fun x : ι → ℝ ↦ x i ^ (2 * n)) μ :=
      .of_bound (((continuous_apply i).pow _).aestronglyMeasurable) (R ^ (2 * n))
        (hae.mono fun x hx ↦ by
          rw [norm_pow, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hx _)
    calc ∫ x, x i ^ (2 * n) ∂ν = ∫ x, x i ^ (2 * n) ∂μ := by simpa using (hmom (X i ^ (2 * n))).symm
      _ ≤ ∫ _, R ^ (2 * n) ∂μ := integral_mono_ae hint (integrable_const _) (hae.mono fun x hx ↦ by
          dsimp only
          rw [← (even_two_mul n).pow_abs (x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hx _)
      _ = μ.real univ * R ^ (2 * n) := by simp
  exact Measure.ext_of_forall_integral_monomial_eq_of_support (isCompact_closedBall 0 R) hμB hνB
    fun n ↦ by simpa using hmom (∏ i, X i ^ n i)

end TauCeti
