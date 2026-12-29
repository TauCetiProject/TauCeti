/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Asymptotics.DifferenceEquation.PoincarePerron

/-!
# Minimal solutions of recurrences with characteristic roots of distinct moduli

Consider the three-term recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`) over a normed
field, with `aₙ ≠ 0`, `bₙ → ρ₁ + ρ₂` and `aₙ → -ρ₁ ρ₂`, where `‖ρ₁‖ < ‖ρ₂‖`. By the Poincaré–Perron
theorem the ratio `y(n + 1)/y(n)` of every solution `y ≠ 0` tends to `ρ₁` or to `ρ₂`. The minimal
solutions, in the sense of `TauCeti.IsMinimalSolution`, are exactly those with the limit `ρ₁`, and
over a complete field one exists. The case `ρ₁ = 0` is included.

## Main results

* `TauCeti.IsRecurrenceSolution.eventually_ne_zero`,
  `TauCeti.IsRecurrenceSolution.tendsto_succ_div`: the Poincaré–Perron theorem for
  `TauCeti.IsRecurrenceSolution`.
* `TauCeti.IsRecurrenceSolution.isMinimalSolution_iff_tendsto_succ_div`: a solution `f ≠ 0` is
  minimal if and only if `f(n + 1)/f(n) → ρ₁`.
* `TauCeti.exists_isMinimalSolution_of_tendsto`: over a complete field there is a minimal solution.

## References

* O. Perron, *Über einen Satz des Herrn Poincaré*, J. Reine Angew. Math. 136 (1909), 17–37.
* W. Gautschi, *Computational aspects of three-term recurrence relations*, SIAM Rev. 9 (1967),
  24–82, §§1–2.
-/

public section

open Filter Topology

namespace TauCeti

variable {K : Type*} [NormedField K] {a b f u : ℕ → K} {ρ₁ ρ₂ : K}

/-- The step of the recurrence with the indices `n`, `n + 1`, `n + 2`. -/
private theorem IsRecurrenceSolution.add_two (hf : IsRecurrenceSolution a b f) (n : ℕ) :
    f (n + 2) = b (n + 1) * f (n + 1) + a (n + 1) * f n :=
  hf.eq (Nat.le_add_left 1 n)

/-- The step of the recurrence in the form of the Poincaré–Perron theorem. -/
private theorem IsRecurrenceSolution.add_two_eq_zero (hf : IsRecurrenceSolution a b f) (n : ℕ) :
    f (n + 2) + -b (n + 1) * f (n + 1) + -a (n + 1) * f n = 0 := by
  rw [hf.add_two]
  ring

/-- **No zeros of large index.** Let `aₙ ≠ 0` for `n ≥ 1`, `bₙ → ρ₁ + ρ₂` and `aₙ → -ρ₁ ρ₂` with
`‖ρ₁‖ ≠ ‖ρ₂‖`. Then a solution `f ≠ 0` of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` is eventually
nonzero. -/
theorem IsRecurrenceSolution.eventually_ne_zero (hf : IsRecurrenceSolution a b f)
    (ha0 : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0) (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ * ρ₂)))) (hf0 : f ≠ 0) : ∀ᶠ n in atTop, f n ≠ 0 :=
  eventually_ne_zero_of_recurrence hρ (hb.comp (tendsto_add_atTop_nat 1)).neg
    (by simpa using (ha.comp (tendsto_add_atTop_nat 1)).neg) (.of_forall hf.add_two_eq_zero)
    (hf.frequently_ne_zero ha0 hf0)

/-- **The Poincaré–Perron theorem** for `y(n + 1) = bₙ y(n) + aₙ y(n - 1)`. Let `aₙ ≠ 0` for
`n ≥ 1`, `bₙ → ρ₁ + ρ₂` and `aₙ → -ρ₁ ρ₂` with `‖ρ₁‖ ≠ ‖ρ₂‖`. Then `f(n + 1)/f(n)` tends to `ρ₁` or
to `ρ₂` for every solution `f ≠ 0`. -/
theorem IsRecurrenceSolution.tendsto_succ_div (hf : IsRecurrenceSolution a b f)
    (ha0 : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0) (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ * ρ₂)))) (hf0 : f ≠ 0) :
    Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₁) ∨
      Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₂) :=
  tendsto_succ_div_of_recurrence hρ (hb.comp (tendsto_add_atTop_nat 1)).neg
    (by simpa using (ha.comp (tendsto_add_atTop_nat 1)).neg) (.of_forall hf.add_two_eq_zero)
    (hf.frequently_ne_zero ha0 hf0)

/-- If the ratios of a solution `u` tend to the root `ρ₂` of larger modulus, then `f(n)/u(n)` is a
Cauchy sequence for every solution `f`: its increments decrease geometrically. -/
private theorem cauchySeq_div (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u)
    (hρ : ‖ρ₁‖ < ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (hr : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 ρ₂)) :
    CauchySeq fun n => f n / u n := by
  have hρ₂ : ρ₂ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hρ)
  have hu0 : ∀ᶠ n in atTop, u n ≠ 0 :=
    (hr.eventually_ne hρ₂).mono fun n hn h => hn (by rw [h, div_zero])
  have hr' := hr.comp (tendsto_add_atTop_nat 1)
  -- the quotient of successive increments
  have hq : Tendsto (fun n => (b (n + 1) - u (n + 2) / u (n + 1)) / (u (n + 2) / u (n + 1)))
      atTop (𝓝 (ρ₁ / ρ₂)) := by
    simpa [Pi.div_def, Function.comp_def] using
      ((hb.comp (tendsto_add_atTop_nat 1)).sub hr').div hr' hρ₂
  obtain ⟨θ, hθ, hθ1⟩ := exists_between (norm_div ρ₁ ρ₂ ▸ (div_lt_one (norm_pos_iff.2 hρ₂)).2 hρ)
  refine cauchySeq_of_summable_dist (summable_of_ratio_norm_eventually_le hθ1 ?_)
  filter_upwards [hq.norm.eventually_le_const hθ, hu0, (tendsto_add_atTop_nat 1).eventually hu0,
    (tendsto_add_atTop_nat 2).eventually hu0] with n hn h0 h1 h2
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm,
    dist_comm, dist_eq_norm]
  have hstep : f (n + 2) / u (n + 2) - f (n + 1) / u (n + 1) =
      (b (n + 1) - u (n + 2) / u (n + 1)) / (u (n + 2) / u (n + 1)) *
        (f (n + 1) / u (n + 1) - f n / u n) := by
    field_simp
    rw [hf.add_two, hu.add_two]
    ring
  exact (congrArg norm hstep).trans_le ((norm_mul_le _ _).trans (by gcongr))

/-- If the ratios of a solution `f` tend to `ρ₁` and `bₙ → ρ₁ + ρ₂` with `ρ₂ ≠ 0`, a zero of `f` of
large index is followed by another one: otherwise the next ratio would be `bₙ₊₁`. -/
private theorem eventually_eq_zero_imp (hf : IsRecurrenceSolution a b f) (hρ₂ : ρ₂ ≠ 0)
    (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (hr : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₁)) :
    ∀ᶠ n in atTop, f n = 0 → f (n + 1) = 0 := by
  have hlim := (hb.comp (tendsto_add_atTop_nat 1)).sub (hr.comp (tendsto_add_atTop_nat 1))
  rw [add_sub_cancel_left] at hlim
  filter_upwards [hlim.eventually_ne hρ₂] with n hn h0
  by_contra h1
  refine hn ?_
  rw [Function.comp_apply, Function.comp_apply, hf.add_two, h0, mul_zero, add_zero,
    mul_div_cancel_right₀ _ h1, sub_self]

/-- If the ratios of two solutions both tend to the root `ρ₁` of smaller modulus, their Casoratian
vanishes at some index. Otherwise the difference of the ratios would tend to `0`, while its norm
eventually does not decrease. -/
private theorem exists_casoratian_eq_zero (hf : IsRecurrenceSolution a b f)
    (hu : IsRecurrenceSolution a b u) (hρ : ‖ρ₁‖ < ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (hrf : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₁))
    (hru : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 ρ₁)) :
    ∃ n, f n * u (n + 1) - f (n + 1) * u n = 0 := by
  have hρ₂ : ρ₂ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hρ)
  by_cases hfne : ∃ᶠ n in atTop, f n = 0
  · obtain ⟨n, h0, h⟩ := (hfne.and_eventually (eventually_eq_zero_imp hf hρ₂ hb hrf)).exists
    exact ⟨n, by rw [h0, h h0, zero_mul, zero_mul, sub_zero]⟩
  by_cases hune : ∃ᶠ n in atTop, u n = 0
  · obtain ⟨n, h0, h⟩ := (hune.and_eventually (eventually_eq_zero_imp hu hρ₂ hb hru)).exists
    exact ⟨n, by rw [h0, h h0, mul_zero, mul_zero, sub_zero]⟩
  rw [not_frequently] at hfne hune
  have hlim : Tendsto (fun n => b (n + 1) - u (n + 2) / u (n + 1)) atTop (𝓝 ρ₂) := by
    simpa using (hb.comp (tendsto_add_atTop_nat 1)).sub (hru.comp (tendsto_add_atTop_nat 1))
  set d : ℕ → K := fun n => u (n + 1) / u n - f (n + 1) / f n with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by simpa using hru.sub hrf
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hfne.and hune).and (hrf.norm.eventually_lt hlim.norm hρ))
  have hmono (n : ℕ) (hn : N ≤ n) : ‖d n‖ ≤ ‖d (n + 1)‖ := by
    obtain ⟨⟨hfn, hun⟩, hlt⟩ := hN n hn
    obtain ⟨⟨hfn', hun'⟩, -⟩ := hN (n + 1) (hn.trans n.le_succ)
    have hstep : f (n + 1) / f n * d (n + 1) = (b (n + 1) - u (n + 2) / u (n + 1)) * d n := by
      simp only [hd]
      field_simp
      rw [hf.add_two, hu.add_two]
      ring
    have hnorm := congrArg norm hstep
    rw [norm_mul, norm_mul] at hnorm
    by_contra! h
    exact absurd hnorm (mul_lt_mul'' hlt h (norm_nonneg _) (norm_nonneg _)).ne
  have hle (n : ℕ) (hn : N ≤ n) : ‖d N‖ ≤ ‖d n‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hmono n hn)
  have hdN : d N = 0 := norm_le_zero_iff.1
    (by simpa using ge_of_tendsto hd0.norm (eventually_atTop.2 ⟨N, hle⟩))
  obtain ⟨⟨hfN, huN⟩, -⟩ := hN N le_rfl
  exact ⟨N, by linear_combination (div_eq_div_iff huN hfN).1 (sub_eq_zero.1 hdN)⟩

/-- **Minimal solutions by their ratio limit.** Let `aₙ ≠ 0` for `n ≥ 1`, `bₙ → ρ₁ + ρ₂` and
`aₙ → -ρ₁ ρ₂` with `‖ρ₁‖ < ‖ρ₂‖`. A solution `f ≠ 0` of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` is
minimal if and only if `f(n + 1)/f(n)` tends to the root `ρ₁` of smaller modulus. -/
theorem IsRecurrenceSolution.isMinimalSolution_iff_tendsto_succ_div
    (hf : IsRecurrenceSolution a b f) (ha0 : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0) (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂))) (ha : Tendsto a atTop (𝓝 (-(ρ₁ * ρ₂)))) (hf0 : f ≠ 0) :
    IsMinimalSolution a b f ↔ Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₁) := by
  have hfne := hf.eventually_ne_zero ha0 hρ.ne hb ha hf0
  constructor
  · intro hmin
    refine (hf.tendsto_succ_div ha0 hρ.ne hb ha hf0).resolve_right fun hr => ?_
    -- otherwise `u/f` is bounded for every solution `u`, although `f/u → 0` for some `u`
    obtain ⟨u, hu, hW⟩ := hf.exists_casoratian_ne_zero hf0
    have hnot := not_exists_eq_smul_of_casoratian_ne_zero hW
    obtain ⟨C, -, hC⟩ := cauchySeq_bdd (cauchySeq_div hu hf hρ hb hr)
    have hinf : Tendsto (fun n => u n / f n) atTop (Bornology.cobounded K) :=
      (tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hmin.tendsto_div hu hnot, by
        filter_upwards [hmin.eventually_ne hu hnot, hfne] with n hn hn'
        exact div_ne_zero hn' hn⟩)).congr fun n => by simp
    obtain ⟨n, hn⟩ := ((Metric.tendsto_dist_right_cobounded_atTop (u 0 / f 0)).comp hinf
      |>.eventually_ge_atTop C).exists
    exact (hC n 0).not_ge hn
  · intro hr
    refine .intro hf hf0 fun u hu hnot => ?_
    have hu0 : u ≠ 0 := fun h => hnot ⟨0, by rw [h, zero_smul]⟩
    have hune := hu.eventually_ne_zero ha0 hρ.ne hb ha hu0
    refine ⟨hune, ?_⟩
    rcases hu.tendsto_succ_div ha0 hρ.ne hb ha hu0 with hru | hru
    · obtain ⟨n, hn⟩ := exists_casoratian_eq_zero hf hu hρ hb hr hru
      rw [casoratian_of_recurrence hf hu n] at hn
      refine absurd (hf.exists_eq_smul_of_casoratian_eq_zero hf0 hu
        ((mul_eq_zero.1 hn).resolve_left (mul_ne_zero ?_ ?_))) hnot
      · exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
      · exact Finset.prod_ne_zero_iff.2 fun j hj => ha0 (Finset.mem_Icc.1 hj).1
    -- the ratios of `f/u` tend to `ρ₁/ρ₂`, of norm less than `1`
    have hρ₂ : ρ₂ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hρ)
    have hlt : ‖ρ₁ / ρ₂‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.2 hρ₂)]
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (summable_of_ratio_test_tendsto_lt_one hlt ?_ ?_).tendsto_atTop_zero
    · filter_upwards [hfne, hune] with n h h'
      exact norm_ne_zero_iff.2 (div_ne_zero h h')
    · refine (hr.div hru hρ₂).norm.congr fun n => ?_
      rw [Pi.div_apply, div_div_div_comm, norm_norm, norm_norm, norm_div]

/-- **Existence of a minimal solution.** Over a complete normed field, let `aₙ ≠ 0` for `n ≥ 1`,
`bₙ → ρ₁ + ρ₂` and `aₙ → -ρ₁ ρ₂` with `‖ρ₁‖ ≠ ‖ρ₂‖`. Then the recurrence
`y(n + 1) = bₙ y(n) + aₙ y(n - 1)` has a minimal solution. -/
theorem exists_isMinimalSolution_of_tendsto [CompleteSpace K]
    (ha0 : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0) (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ * ρ₂)))) : ∃ f, IsMinimalSolution a b f := by
  wlog hlt : ‖ρ₁‖ < ‖ρ₂‖ generalizing ρ₁ ρ₂
  · exact this hρ.symm (add_comm ρ₁ ρ₂ ▸ hb) (mul_comm ρ₁ ρ₂ ▸ ha)
      (hρ.lt_or_gt.resolve_left hlt)
  have hB := contFrac_contsAux_b_recurrence a b
  have hB0 : (fun n => ((contFrac a b).contsAux n).b) ≠ 0 := fun h => by
    simpa using congrFun h 1
  rcases hB.tendsto_succ_div ha0 hρ hb ha hB0 with hr | hr
  · exact ⟨_, (hB.isMinimalSolution_iff_tendsto_succ_div ha0 hlt hb ha hB0).2 hr⟩
  -- otherwise the convergents form a Cauchy sequence, and Pincherle's theorem applies
  have hne := hB.eventually_ne_zero ha0 hρ hb ha hB0
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_div (contFrac_contsAux_a_recurrence a b) hB hlt hb hr)
  obtain ⟨f, hf, -⟩ := pincherle.1 ⟨v,
    ((tendsto_add_atTop_nat 1).eventually hne).mono fun n hn => by rwa [contFrac_dens_eq],
    (hv.comp (tendsto_add_atTop_nat 1)).congr fun n => (contFrac_convs_eq a b n).symm⟩
  exact ⟨f, hf⟩

end TauCeti
