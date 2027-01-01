/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Asymptotics.DifferenceEquation.PoincarePerron

/-!
# Minimal solutions of recurrences with characteristic roots of distinct moduli

Consider the three-term recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`) over a normed
field, with `aₙ ≠ 0`, `bₙ → ρ₁ + ρ₂` and `aₙ → -ρ₁ ρ₂`, where `‖ρ₁‖ < ‖ρ₂‖`. By the Poincaré–Perron
theorem the ratio `y(n + 1)/y(n)` of every solution `y ≠ 0` tends to `ρ₁` or to `ρ₂`. The minimal
solutions, in the sense of `TauCeti.IsMinimalSolution`, are exactly those with the limit `ρ₁`, and
over a complete field one exists. The case `ρ₁ = 0` is included.

## Main results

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

variable {K : Type*} [NormedField K] {a b f : ℕ → K} {ρ₁ ρ₂ : K}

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
    obtain ⟨C, -, hC⟩ := cauchySeq_bdd (hu.cauchySeq_div hf hρ hb hr)
    have hinf := hmin.tendsto_div_cobounded hfne hu hnot
    obtain ⟨n, hn⟩ := ((Metric.tendsto_dist_right_cobounded_atTop (u 0 / f 0)).comp hinf
      |>.eventually_ge_atTop C).exists
    exact (hC n 0).not_ge hn
  · intro hr
    refine .intro hf hf0 fun u hu hnot => ?_
    have hu0 : u ≠ 0 := fun h => hnot ⟨0, by rw [h, zero_smul]⟩
    have hune := hu.eventually_ne_zero ha0 hρ.ne hb ha hu0
    refine ⟨hune, ?_⟩
    rcases hu.tendsto_succ_div ha0 hρ.ne hb ha hu0 with hru | hru
    · obtain ⟨n, hn⟩ := hf.exists_casoratian_eq_zero hu hρ hb hr hru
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
    ((contFrac_contsAux_a_recurrence a b).cauchySeq_div hB hlt hb hr)
  obtain ⟨f, hf, -⟩ := pincherle.1 ⟨v,
    ((tendsto_add_atTop_nat 1).eventually hne).mono fun n hn => by rwa [contFrac_dens_eq],
    (hv.comp (tendsto_add_atTop_nat 1)).congr fun n => (contFrac_convs_eq a b n).symm⟩
  exact ⟨f, hf⟩

end TauCeti
