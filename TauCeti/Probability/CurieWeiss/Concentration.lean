/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CurieWeiss.Law

import TauCeti.Probability.CurieWeiss.MeanFieldEquation
import TauCeti.Probability.CurieWeiss.ThermodynamicLimit

/-!
# Concentration of the magnetisation of the Curie-Weiss model

At zero field the law of the magnetisation `m_N` of the Curie-Weiss model concentrates
exponentially fast near the two points `±m*(β)`, where `m*(β)` is the spontaneous magnetisation.
For `β ≤ 1` these two points are both `0`.

The proof applies the exponential upper bound
`TauCeti.CurieWeiss.eventually_measureReal_magnetization_mem_le_exp` to the complement of a set
`U` that contains a neighbourhood in `[-1, 1]` of each zero of the rate function in `[-1, 1]`.
The closure of `Uᶜ ∩ [-1, 1]` is compact and contains no zero, so the continuous rate function
has a strictly positive lower bound on `Uᶜ ∩ [-1, 1]`. This holds also when `Uᶜ ∩ [-1, 1]` is
empty. At zero field the only zeros in `[-1, 1]` are `±m*(β)`
(`TauCeti.CurieWeiss.rateFunction_zero_middle_eq_zero_iff`).

## Main statements

* `TauCeti.CurieWeiss.exists_pos_eventually_one_sub_exp_le_measureReal_magnetization_mem`: if
  `U` is a neighbourhood in `[-1, 1]` of each zero of `I_{β,h}` in `[-1, 1]`, then there is
  `c > 0` with `P(m_N ∈ U) ≥ 1 - exp (-c N)` for all large `N`.
* `exists_pos_eventually_one_sub_two_mul_exp_le_measureReal_abs_abs_magnetization_sub_lt`:
  at zero field `h = 0`, for every real `β` and `ε > 0` there is `b > 0` with
  `P(| |m_N| - m*(β) | < ε) ≥ 1 - 2 exp (-b N)` for all large `N`.
* `exists_pos_eventually_one_sub_two_mul_exp_le_measureReal_abs_magnetization_lt`:
  at zero field `h = 0`, for `β ≤ 1` and `ε > 0` there is `c > 0` with
  `P(|m_N| < ε) ≥ 1 - 2 exp (-c N)` for all large `N`.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Theorem 2.2, items 1 and 2, p. 59, with the
  proofs on pp. 63-64.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace TauCeti.CurieWeiss

/-- **Exponential concentration of the magnetisation**: if `U` is a neighbourhood in `[-1, 1]` of
each zero of the rate function `I_{β,h}` in `[-1, 1]`, then there is `c > 0` such that for all
large `N` the magnetisation lies in `U` with probability at least `1 - exp (-c N)`. -/
theorem exists_pos_eventually_one_sub_exp_le_measureReal_magnetization_mem {β h : ℝ}
    {U : Set ℝ} (hU : ∀ m ∈ Icc (-1) 1, rateFunction β h m = 0 → U ∈ 𝓝[Icc (-1) 1] m) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      1 - exp (-(c * N)) ≤ (curieWeiss N β h).real {x | magnetization x ∈ U} := by
  have hcl : closure (Uᶜ ∩ Icc (-1) 1) ⊆ Icc (-1) 1 :=
    closure_minimal inter_subset_right isClosed_Icc
  -- the rate function is continuous and positive on the compact set `closure (Uᶜ ∩ [-1, 1])`
  obtain ⟨s, hs, hsU⟩ := (isCompact_Icc.of_isClosed_subset isClosed_closure hcl).exists_forall_le'
    (continuous_rateFunction β h).continuousOn fun m hm ↦
      (rateFunction_nonneg β h (hcl hm)).lt_of_ne' fun h₀ ↦ by
        obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hU m (hcl hm) h₀)
        obtain ⟨y, hyV, hyU, hy⟩ := mem_closure_iff_nhds.1 hm V hV
        exact hyU (hVU ⟨hyV, hy⟩)
  refine ⟨s / 2, half_pos hs, ?_⟩
  filter_upwards [eventually_measureReal_magnetization_mem_le_exp (half_lt_self hs)
    fun m hm ↦ hsU m (subset_closure hm)] with N hN
  have hcompl := probReal_compl_eq_one_sub (μ := curieWeiss N β h)
    (s := {x | magnetization x ∈ U}) .of_discrete
  rw [compl_ofPred] at hcompl
  simp only [mem_compl_iff] at hN
  linarith

/-- **Concentration of the magnetisation at `±m*(β)`**: at zero field, for every real `β` and
every `ε > 0` there is `b > 0` such that for all large `N` the absolute magnetisation is within
`ε` of the spontaneous magnetisation `m*(β)` with probability at least `1 - 2 exp (-b N)`. -/
theorem exists_pos_eventually_one_sub_two_mul_exp_le_measureReal_abs_abs_magnetization_sub_lt
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ᶠ N : ℕ in atTop,
      1 - 2 * exp (-(b * N)) ≤
        (curieWeiss N β 0).real {x | |(|magnetization x| - spontaneousMagnetization β)| < ε} := by
  have hm := spontaneousMagnetization_nonneg β
  obtain ⟨b, hb, hev⟩ := exists_pos_eventually_one_sub_exp_le_measureReal_magnetization_mem
    (β := β) (U := {m | |(|m| - spontaneousMagnetization β)| < ε}) fun m hm₁ h₀ ↦
      mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (by fun_prop) continuous_const).mem_nhds <| by
        rcases (rateFunction_zero_middle_eq_zero_iff hm₁).1 h₀ with rfl | rfl <;>
          simp [abs_of_nonneg hm, hε]
  refine ⟨b, hb, hev.mono fun N hN ↦ ?_⟩
  simp only [mem_ofPred_eq] at hN
  linarith [exp_pos (-(b * N))]

/-- **Concentration of the magnetisation at `0` for `β ≤ 1`**: at zero field, for every
`ε > 0` there is `c > 0` such that for all large `N` the magnetisation lies in `(-ε, ε)` with
probability at least `1 - 2 exp (-c N)`. The critical point `β = 1` is included. -/
theorem exists_pos_eventually_one_sub_two_mul_exp_le_measureReal_abs_magnetization_lt {β : ℝ}
    (hβ : β ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      1 - 2 * exp (-(c * N)) ≤ (curieWeiss N β 0).real {x | |magnetization x| < ε} := by
  simpa only [spontaneousMagnetization_eq_zero_of_le_one hβ, sub_zero, abs_abs] using
    exists_pos_eventually_one_sub_two_mul_exp_le_measureReal_abs_abs_magnetization_sub_lt β hε

end TauCeti.CurieWeiss
