/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.SubexponentialMass
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecificLimits.ReciprocalSeries
import TauCeti.Probability.Distributions.Zipf.Basic
import TauCeti.Probability.ProbabilityMassFunction.HasSum

/-!
# Subexponential mass functions: a law and two boundary cases

Examples for `TauCeti.Condensation.SubexponentialMass`.

* The law with masses `1 / ((k + 1) (k + 2))` is subexponential, by the dyadic criterion.
* *Regular variation along the even integers is not enough.* For some `c > 0` there is a law with
  mass `c / j ^ 3` at `2 * j` for `j ≥ 1` and no mass elsewhere. Its masses are neither
  eventually positive nor long-tailed, so they are not subexponential.
* *The ratio condition cannot be dropped.* For the unit mass at `0`, the middle of the convolution
  vanishes for every cutoff, and the comparison in the dyadic criterion holds with `c = 1`. But its
  mass function is not subexponential.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.Condensation
open scoped Asymptotics Topology

/-- The law with masses `1 / ((k + 1) (k + 2))` on `ℕ` exists and is subexponential. -/
example : ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
    (∀ k : ℕ, μ.real {k} = 1 / (((k : ℝ) + 1) * (k + 2))) ∧ SubexponentialMass μ := by
  have hsum : HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (k + 2))) 1 := by
    convert hasSum_inv_add_one_sub_inv_add_two using 2 with k
    field
  obtain ⟨μ, hprob, hμ⟩ := exists_isProbabilityMeasure_measureReal_singleton_eq
    (fun k ↦ by positivity) hsum
  have hlong : LongTailedMass μ := by
    refine ⟨?_⟩
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) 1 3 1 one_ne_zero
    rw [div_one] at h
    refine h.congr fun k ↦ ?_
    rw [hμ, hμ]
    push_cast
    field
  refine ⟨μ, hprob, hμ, hlong.subexponentialMass_of_dyadic (c := 1 / 4) (by norm_num)
    (.of_forall fun k j _ hj ↦ ?_)⟩
  have hj' : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
  rw [hμ, hμ, one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith

/-- For some `c > 0` there is a law with mass `c / j ^ 3` at `2 * j` for `j ≥ 1` and no mass at `0`
and at the odd integers. Its masses are not eventually positive and not long-tailed, so that they
are not subexponential either. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
    (∀ j : ℕ, j ≠ 0 → μ.real {2 * j} = c / (j : ℝ) ^ 3) ∧ μ.real {0} = 0 ∧
      (∀ j : ℕ, μ.real {2 * j + 1} = 0) ∧ (¬ ∀ᶠ k : ℕ in atTop, 0 < μ.real {k}) ∧
        ¬ LongTailedMass μ ∧ ¬ SubexponentialMass μ := by
  -- The masses `c / j ^ 3` are those of the Zipf law with exponent `3`.
  let c := (riemannZeta (3 : ℝ)).re⁻¹
  have hc0 : 0 < c := inv_pos.2 (riemannZeta_re_pos_of_one_lt (by norm_num))
  have hsum : HasSum (fun j : ℕ ↦ c / (j : ℝ) ^ 3) 1 := by
    refine (Probability.hasSum_zipfWeightReal (s := 3) (by norm_num)).congr_fun fun j ↦ ?_
    rw [Probability.zipfWeightReal_def, Real.rpow_neg j.cast_nonneg, Real.rpow_ofNat,
      div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  -- Put the mass `c / j ^ 3` at `2 * j`, and no mass outside the range of `j ↦ 2 * j`.
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j := mul_right_injective₀ two_ne_zero
  obtain ⟨μ, hprob, hμ⟩ := exists_isProbabilityMeasure_measureReal_singleton_eq
    (fun k ↦ Function.extend_nonneg (fun j ↦ by positivity) le_rfl k)
    ((hasSum_extend_zero hinj).2 hsum)
  have heven (j : ℕ) : μ.real {2 * j} = c / (j : ℝ) ^ 3 := by
    rw [hμ, hinj.extend_apply]
  have hodd (j : ℕ) : μ.real {2 * j + 1} = 0 := by
    rw [hμ, Function.extend_apply' _ _ _ (by grind), Pi.zero_apply]
  have hnot : ¬ ∀ᶠ k : ℕ in atTop, 0 < μ.real {k} := by
    intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact (hN (2 * N + 1) (by omega)).ne' (hodd N)
  exact ⟨c, hc0, μ, hprob, fun j _ ↦ heven j, by simpa using heven 0, hodd, hnot,
    fun h ↦ hnot h.eventually_pos, fun h ↦ hnot h.eventually_pos⟩

/-- For the unit mass at `0`, the middle of the convolution is negligible for every cutoff. -/
example (h : ℕ → ℕ) :
    (fun k ↦ ∑ j ∈ Finset.Ioo (h k) (k - h k),
      (Measure.dirac 0 : Measure ℕ).real {j} * (Measure.dirac 0 : Measure ℕ).real {k - j}) =o[atTop]
        fun k ↦ (Measure.dirac 0 : Measure ℕ).real {k} := by
  refine (Asymptotics.isLittleO_zero _ _).congr_left fun k ↦ (Finset.sum_eq_zero fun j hj ↦ ?_).symm
  have hj0 : 0 ≠ j := by grind
  simp [hj0]

/-- The unit mass at `0` satisfies the comparison in the dyadic criterion with `c = 1`, for every
`k ≥ 1`. -/
example (k j : ℕ) (hk : 1 ≤ k) :
    1 * (Measure.dirac 0 : Measure ℕ).real {k} ≤ (Measure.dirac 0 : Measure ℕ).real {j} := by
  have hk0 : 0 ≠ k := by omega
  have hmass : (Measure.dirac 0 : Measure ℕ).real {k} = 0 := by simp [hk0]
  rw [hmass, mul_zero]
  exact measureReal_nonneg

/-- The mass function of the unit mass at `0` is not subexponential. -/
example : ¬ SubexponentialMass (Measure.dirac 0 : Measure ℕ) := by
  intro h
  obtain ⟨k, hk, hk1⟩ := (h.eventually_pos.and (eventually_ge_atTop 1)).exists
  have hk0 : 0 ≠ k := by omega
  simp [hk0] at hk
