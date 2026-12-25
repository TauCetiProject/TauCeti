/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.PositivelyStable
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Admissible step sizes for averaged stochastic approximation

Stochastic approximation looks for a zero of a vector field through the recursion
`x (t + 1) = x t - γ t • (R (x t) + ξ t)` with deterministic steps `γ t`. When the iterates are
averaged (Polyak–Juditsky, Ruppert), the steps must decay to `0` more slowly than `1 / t`, or be
a constant small enough for the linearised iteration to contract. This file defines both regimes.

A schedule `γ : ℕ → ℝ` is *slowly decaying* (`TauCeti.IsSlowlyDecayingStepSize γ`) when its terms
are positive, tend to `0`, and their relative decrements are small against the steps themselves:
`(γ t - γ (t + 1)) / γ t = o(γ t)`. The steps need not be monotone. Such a schedule satisfies

* `γ (t + 1) / γ t → 1` (`TauCeti.IsSlowlyDecayingStepSize.tendsto_succ_div`);
* `1 / γ (t + 1) - 1 / γ t → 0`, hence `1 / γ t = o(t)` by Cesàro averaging
  (`TauCeti.IsSlowlyDecayingStepSize.isLittleO_inv`);
* `t γ t → ∞` (`TauCeti.IsSlowlyDecayingStepSize.tendsto_natCast_mul_atTop`), so `∑ γ t = ∞`
  (`TauCeti.IsSlowlyDecayingStepSize.not_summable`).

The power schedule `γ t = c (t + 1) ^ (-α)` with `c > 0` is slowly decaying exactly when
`0 < α < 1` (`TauCeti.isSlowlyDecayingStepSize_mul_rpow_iff`). In particular the harmonic
schedule `c / (t + 1)` is not: its relative decrement `1 / (t + 2)` is of the
same order as the step.

For a real square matrix `A`, a schedule is *admissible* (`Matrix.IsAdmissibleStepSize A γ`) when
it is either a constant `η > 0` with `‖1 - η μ‖ < 1` for every complex eigenvalue `μ` of `A`, or
slowly decaying. The constant condition says that every eigenvalue `1 - η μ` of the step matrix
`1 - η A` lies in the open unit disc; it reads `η ‖μ‖ ^ 2 < 2 Re μ`. For
`A = !![1, 4; -4, 1]`, with eigenvalues `1 ± 4 i`, it asks `η < 2 / 17`, although
`2 / Re μ = 2`. The bound `η < 2 / min Re μ` does not suffice either: for `A = diag(1, 10)` and
`η = 1` the step matrix has the eigenvalue `-9`. A constant schedule is
admissible exactly when it satisfies the constant condition
(`Matrix.isAdmissibleStepSize_const_iff`), so a constant schedule is admissible only for a
positively stable `A` (`Matrix.IsAdmissibleStepSize.isPositivelyStable_of_const`), and then every
small enough positive constant is admissible
(`Matrix.IsPositivelyStable.eventually_isAdmissibleStepSize_const`). For `α ≠ 0` the power schedule
is not constant, so it is admissible for a matrix exactly when `0 < α < 1`, whatever the matrix
(`Matrix.isAdmissibleStepSize_mul_rpow_iff`), and the harmonic schedule `c / (t + 1)` is
admissible for no matrix (`Matrix.not_isAdmissibleStepSize_div_add_one`). For a real diagonal
matrix `diagonal d` the constant step `η` is admissible exactly when `η > 0` and `0 < η d i < 2`
for every `i` (`Matrix.isAdmissibleStepSize_const_diagonal_iff`); for the `1 × 1` matrix `[a]`
this reads `η > 0` and `0 < η a < 2` (`Matrix.isAdmissibleStepSize_const_fin_one_iff`).

## Main definitions

* `TauCeti.IsSlowlyDecayingStepSize`: positive steps `γ t → 0` with
  `(γ t - γ (t + 1)) / γ t = o(γ t)`.
* `Matrix.IsAdmissibleStepSize`: the constant or slowly decaying regime.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B,
  Assumption B.2 and display (42).
-/

public section

open Filter Topology Asymptotics Finset

namespace TauCeti

/-- A step schedule `γ` is *slowly decaying* when its terms are positive, tend to `0`, and the
relative decrements `(γ t - γ (t + 1)) / γ t` are `o(γ t)`. This is the decreasing-step condition
of Polyak and Juditsky; the steps need not be monotone. -/
structure IsSlowlyDecayingStepSize (γ : ℕ → ℝ) : Prop where
  /-- Every step is positive. -/
  pos : ∀ t, 0 < γ t
  /-- The steps tend to `0`. -/
  tendsto_zero : Tendsto γ atTop (𝓝 0)
  /-- The relative decrements are small against the steps. -/
  isLittleO : (fun t ↦ (γ t - γ (t + 1)) / γ t) =o[atTop] γ

namespace IsSlowlyDecayingStepSize

variable {γ : ℕ → ℝ} (hγ : IsSlowlyDecayingStepSize γ)
include hγ

/-- The relative decrements of a slowly decaying schedule tend to `0`. -/
theorem tendsto_sub_div : Tendsto (fun t ↦ (γ t - γ (t + 1)) / γ t) atTop (𝓝 0) := by
  have h := hγ.isLittleO.tendsto_div_nhds_zero.mul hγ.tendsto_zero
  rw [zero_mul] at h
  refine h.congr fun t ↦ ?_
  have := (hγ.pos t).ne'
  field_simp

/-- Consecutive steps of a slowly decaying schedule are asymptotically equal. -/
theorem tendsto_succ_div : Tendsto (fun t ↦ γ (t + 1) / γ t) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hγ.tendsto_sub_div
  rw [sub_zero] at h
  refine h.congr fun t ↦ ?_
  have := (hγ.pos t).ne'
  field_simp
  ring

/-- The reciprocals of a slowly decaying schedule have increments tending to `0`. -/
theorem tendsto_inv_succ_sub_inv :
    Tendsto (fun t ↦ (γ (t + 1))⁻¹ - (γ t)⁻¹) atTop (𝓝 0) := by
  have h := hγ.isLittleO.tendsto_div_nhds_zero.mul (hγ.tendsto_succ_div.inv₀ one_ne_zero)
  rw [zero_mul] at h
  refine h.congr fun t ↦ ?_
  have := (hγ.pos t).ne'
  have := (hγ.pos (t + 1)).ne'
  field_simp

/-- The reciprocals of a slowly decaying schedule grow sublinearly: `1 / γ t = o(t)`. -/
theorem isLittleO_inv : (fun t ↦ (γ t)⁻¹) =o[atTop] (fun t : ℕ ↦ (t : ℝ)) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ne_atTop 0] with t ht h0
    exact absurd (by exact_mod_cast h0) ht)]
  -- `1 / γ t` is `1 / γ 0` plus the sum of its increments, whose Cesàro means tend to `0`.
  have hsum (t : ℕ) : (γ t)⁻¹ = (γ 0)⁻¹ + ∑ i ∈ range t, ((γ (i + 1))⁻¹ - (γ i)⁻¹) := by
    rw [sum_range_sub (fun i ↦ (γ i)⁻¹)]
    ring
  have h := ((tendsto_const_nhds (x := (γ 0)⁻¹)).mul tendsto_inv_atTop_nhds_zero_nat).add
    hγ.tendsto_inv_succ_sub_inv.cesaro
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  rw [hsum t]
  field_simp

/-- For a slowly decaying schedule, `t γ t → ∞`. -/
theorem tendsto_natCast_mul_atTop : Tendsto (fun t : ℕ ↦ t * γ t) atTop atTop := by
  have h : Tendsto (fun t : ℕ ↦ (γ t)⁻¹ / t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hγ.isLittleO_inv.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_pos (inv_pos.mpr (hγ.pos t)) (by exact_mod_cast ht)
  refine (tendsto_inv_nhdsGT_zero.comp h).congr fun t ↦ ?_
  simp

/-- A slowly decaying schedule is not summable: `∑ γ t = ∞`. -/
theorem not_summable : ¬ Summable γ := by
  intro hs
  refine Real.not_summable_natCast_inv (hs.of_norm_bounded_eventually_nat ?_)
  filter_upwards [hγ.tendsto_natCast_mul_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with t ht ht0
  have : (0 : ℝ) < t := by exact_mod_cast ht0
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr this), inv_le_iff_one_le_mul₀ this]
  linarith [mul_comm (t : ℝ) (γ t)]

end IsSlowlyDecayingStepSize

/-- The relative decrement of the power schedule `c (t + 1) ^ (-α)` from `t` to `t + 1` is
`1 - ((t + 1) / (t + 2)) ^ α`. -/
private theorem mul_rpow_neg_sub_div {c : ℝ} (hc : c ≠ 0) (t : ℕ) (α : ℝ) :
    (c * ((t : ℝ) + 1) ^ (-α) - c * (((t + 1 : ℕ) : ℝ) + 1) ^ (-α)) /
        (c * ((t : ℝ) + 1) ^ (-α)) = 1 - (((t : ℝ) + 1) / ((t : ℝ) + 1 + 1)) ^ α := by
  have hs : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs1 : (0 : ℝ) < (t : ℝ) + 1 + 1 := by positivity
  rw [Nat.cast_add_one, Real.div_rpow hs.le hs1.le, Real.rpow_neg hs.le, Real.rpow_neg hs1.le]
  have := Real.rpow_pos_of_pos hs α
  have := Real.rpow_pos_of_pos hs1 α
  field_simp

/-- For `s > 0`, the ratio `s / (s + 1)` lies in `(0, 1]`. -/
private theorem div_add_one_mem_Ioc {s : ℝ} (hs : 0 < s) : s / (s + 1) ∈ Set.Ioc 0 1 :=
  ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- For `s > 0`, `1 - s / (s + 1) = 1 / (s + 1)`. -/
private theorem one_sub_div_add_one {s : ℝ} (hs : 0 < s) : 1 - s / (s + 1) = (s + 1)⁻¹ := by
  have : s + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For `s > 0` and `0 ≤ α ≤ 1`, `0 ≤ 1 - (s / (s + 1)) ^ α ≤ 1 / (s + 1)`, since
`s / (s + 1) ≤ (s / (s + 1)) ^ α ≤ 1`. -/
private theorem one_sub_div_rpow_mem_Icc {s α : ℝ} (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ 1 - (s / (s + 1)) ^ α ∧ 1 - (s / (s + 1)) ^ α ≤ (s + 1)⁻¹ := by
  obtain ⟨hq0, hq1⟩ := div_add_one_mem_Ioc hs
  exact ⟨by linarith [Real.rpow_le_one hq0.le hq1 hα0], by
    linarith [Real.self_le_rpow_of_le_one hq0.le hq1 hα1, one_sub_div_add_one hs]⟩

/-- For `s > 0` and `α ≥ 1`, `1 / (s + 1) ≤ 1 - (s / (s + 1)) ^ α`, since
`(s / (s + 1)) ^ α ≤ s / (s + 1)`. -/
private theorem inv_le_one_sub_div_rpow {s α : ℝ} (hs : 0 < s) (hα : 1 ≤ α) :
    (s + 1)⁻¹ ≤ 1 - (s / (s + 1)) ^ α := by
  obtain ⟨hq0, hq1⟩ := div_add_one_mem_Ioc hs
  linarith [Real.rpow_le_self_of_le_one hq0.le hq1 hα, one_sub_div_add_one hs]

/-- The power schedule `γ t = c (t + 1) ^ (-α)` with `c > 0` and `0 < α < 1` is slowly
decaying: its relative decrement is at most `1 / (t + 2)`, which is `o((t + 1) ^ (-α))`. -/
theorem isSlowlyDecayingStepSize_mul_rpow {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    IsSlowlyDecayingStepSize (fun t : ℕ ↦ c * ((t : ℝ) + 1) ^ (-α)) := by
  have hs (t : ℕ) : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hpos (t : ℕ) : 0 < c * ((t : ℝ) + 1) ^ (-α) := by
    have := hs t
    positivity
  have htend : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ⟨hpos, by simpa using ((tendsto_rpow_neg_atTop hα0).comp htend).const_mul c, ?_⟩
  rw [isLittleO_iff_tendsto fun t ht ↦ absurd ht (hpos t).ne']
  have hup : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (α - 1) / c) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp htend).div_const c
  -- squeeze the decrement divided by the step between `0` and `(t + 1) ^ (α - 1) / c`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun t ↦ ?_)
    (fun t ↦ ?_) <;> rw [mul_rpow_neg_sub_div hc.ne'] <;>
    obtain ⟨hlo, hhi⟩ := one_sub_div_rpow_mem_Icc (hs t) hα0.le hα1.le
  · exact div_nonneg hlo (hpos t).le
  · have h1 := hs t
    calc (1 - (((t : ℝ) + 1) / ((t : ℝ) + 1 + 1)) ^ α) / (c * ((t : ℝ) + 1) ^ (-α))
        ≤ ((t : ℝ) + 1)⁻¹ / (c * ((t : ℝ) + 1) ^ (-α)) :=
          div_le_div_of_nonneg_right (hhi.trans (inv_anti₀ h1 (by linarith))) (hpos t).le
      _ = ((t : ℝ) + 1) ^ (α - 1) / c := by
          rw [Real.rpow_neg h1.le, Real.rpow_sub_one h1.ne']
          have := Real.rpow_pos_of_pos h1 α
          field_simp

/-- The power schedule `γ t = c (t + 1) ^ (-α)` with `c > 0` is slowly decaying exactly when
`0 < α < 1`. Its relative decrement `1 - ((t + 1) / (t + 2)) ^ α` is of order `α / (t + 2)`,
which is `o((t + 1) ^ (-α))` exactly when `α < 1`; in particular the harmonic schedule
`c / (t + 1)` is not slowly decaying. -/
theorem isSlowlyDecayingStepSize_mul_rpow_iff {c α : ℝ} (hc : 0 < c) :
    IsSlowlyDecayingStepSize (fun t : ℕ ↦ c * ((t : ℝ) + 1) ^ (-α)) ↔ 0 < α ∧ α < 1 := by
  refine ⟨fun hγ ↦ ⟨?_, ?_⟩, fun h ↦ isSlowlyDecayingStepSize_mul_rpow hc h.1 h.2⟩
  · -- for `α ≤ 0` the steps stay above `c`
    by_contra! hα
    have hle (t : ℕ) : c ≤ c * ((t : ℝ) + 1) ^ (-α) := by
      have : 1 ≤ ((t : ℝ) + 1) ^ (-α) :=
        Real.one_le_rpow (by linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]) (by linarith)
      nlinarith
    exact absurd (ge_of_tendsto' hγ.tendsto_zero hle) (not_le.mpr hc)
  · -- for `α ≥ 1` the decrement divided by the step stays above `1 / (2 c)`
    by_contra! hα
    have hlow (t : ℕ) : (2 * c)⁻¹ ≤ (c * ((t : ℝ) + 1) ^ (-α) -
        c * (((t + 1 : ℕ) : ℝ) + 1) ^ (-α)) / (c * ((t : ℝ) + 1) ^ (-α)) /
          (c * ((t : ℝ) + 1) ^ (-α)) := by
      have h1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hs1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
      have hsα : (t : ℝ) + 1 ≤ ((t : ℝ) + 1) ^ α := Real.self_le_rpow_of_one_le hs1 hα
      have hpos : 0 < c * ((t : ℝ) + 1) ^ (-α) := by positivity
      rw [mul_rpow_neg_sub_div hc.ne']
      calc (2 * c)⁻¹ ≤ ((t : ℝ) + 1 + 1)⁻¹ / (c * ((t : ℝ) + 1) ^ (-α)) := by
            rw [Real.rpow_neg h1.le, le_div_iff₀ (by positivity)]
            have := Real.rpow_pos_of_pos h1 α
            have hhalf : (2 * c)⁻¹ * (c * (((t : ℝ) + 1) ^ α)⁻¹) =
                (2 * ((t : ℝ) + 1) ^ α)⁻¹ := by
              field_simp
            rw [hhalf]
            exact inv_anti₀ (by positivity) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right (inv_le_one_sub_div_rpow h1 hα) hpos.le
    exact absurd (ge_of_tendsto' hγ.isLittleO.tendsto_div_nhds_zero hlow)
      (not_le.mpr (inv_pos.mpr (by linarith)))

end TauCeti

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A step schedule `γ` is *admissible* for a real square matrix `A` when it is either a constant
`η > 0` with `‖1 - η μ‖ < 1` for every complex eigenvalue `μ` of `A` (every eigenvalue of the step
matrix `1 - η A` lies in the open unit disc), or slowly decaying in the sense of
`TauCeti.IsSlowlyDecayingStepSize`. -/
def IsAdmissibleStepSize (A : Matrix n n ℝ) (γ : ℕ → ℝ) : Prop :=
  (∃ η : ℝ, 0 < η ∧ (∀ t, γ t = η) ∧
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖1 - (η : ℂ) * μ‖ < 1) ∨
    TauCeti.IsSlowlyDecayingStepSize γ

variable {A : Matrix n n ℝ} {γ : ℕ → ℝ}

/-- Unfolds `Matrix.IsAdmissibleStepSize` into its constant and slowly decaying regimes. -/
theorem isAdmissibleStepSize_iff :
    A.IsAdmissibleStepSize γ ↔
      (∃ η : ℝ, 0 < η ∧ (∀ t, γ t = η) ∧
          ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖1 - (η : ℂ) * μ‖ < 1) ∨
        TauCeti.IsSlowlyDecayingStepSize γ :=
  Iff.rfl

/-- A slowly decaying schedule is admissible for every matrix. -/
theorem isAdmissibleStepSize_of_isSlowlyDecayingStepSize
    (hγ : TauCeti.IsSlowlyDecayingStepSize γ) : A.IsAdmissibleStepSize γ :=
  Or.inr hγ

/-- The steps of an admissible schedule are positive. -/
theorem IsAdmissibleStepSize.pos (hγ : A.IsAdmissibleStepSize γ) (t : ℕ) : 0 < γ t := by
  rcases hγ with ⟨η, hη, hγη, -⟩ | hγ
  · exact hγη t ▸ hη
  · exact hγ.pos t

/-- A constant schedule `η` is admissible exactly when `η > 0` and `‖1 - η μ‖ < 1` for every
complex eigenvalue `μ` of `A`: a constant schedule never tends to `0` with positive terms. -/
theorem isAdmissibleStepSize_const_iff {η : ℝ} :
    A.IsAdmissibleStepSize (fun _ ↦ η) ↔
      0 < η ∧ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖1 - (η : ℂ) * μ‖ < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hη, h⟩ ↦ Or.inl ⟨η, hη, fun _ ↦ rfl, h⟩⟩
  rcases h with ⟨η', hη', hγη, h⟩ | hγ
  · obtain rfl : η = η' := hγη 0
    exact ⟨hη', h⟩
  · exact absurd (tendsto_nhds_unique tendsto_const_nhds hγ.tendsto_zero) (hγ.pos 0).ne'

/-- A matrix that admits a constant step schedule is positively stable. -/
theorem IsAdmissibleStepSize.isPositivelyStable_of_const {η : ℝ}
    (hγ : A.IsAdmissibleStepSize (fun _ ↦ η)) : A.IsPositivelyStable :=
  isPositivelyStable_of_norm_one_sub_mul_lt_one (isAdmissibleStepSize_const_iff.mp hγ).1
    (isAdmissibleStepSize_const_iff.mp hγ).2

/-- For a positively stable matrix, every small enough positive constant step is admissible. -/
theorem IsPositivelyStable.eventually_isAdmissibleStepSize_const (hA : A.IsPositivelyStable) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, A.IsAdmissibleStepSize (fun _ ↦ η) := by
  filter_upwards [hA.eventually_norm_one_sub_mul_lt_one, self_mem_nhdsWithin] with η h hη
  exact isAdmissibleStepSize_const_iff.mpr ⟨hη, h⟩

/-- For `c > 0` and `α ≠ 0`, the power schedule `c (t + 1) ^ (-α)` is admissible for a matrix `A`
exactly when `0 < α < 1`, whatever `A` is: the schedule is not constant, so only the slowly
decaying regime can apply. In particular the harmonic schedule `c / (t + 1)` is admissible for no
matrix. -/
theorem isAdmissibleStepSize_mul_rpow_iff {c α : ℝ} (hc : 0 < c) (hα : α ≠ 0) :
    A.IsAdmissibleStepSize (fun t : ℕ ↦ c * ((t : ℝ) + 1) ^ (-α)) ↔ 0 < α ∧ α < 1 := by
  rw [isAdmissibleStepSize_iff, TauCeti.isSlowlyDecayingStepSize_mul_rpow_iff hc,
    or_iff_right]
  rintro ⟨η, -, hγη, -⟩
  have h : c * ((0 : ℕ) + 1 : ℝ) ^ (-α) = c * ((1 : ℕ) + 1 : ℝ) ^ (-α) :=
    (hγη 0).trans (hγη 1).symm
  have h2 : (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (0 : ℝ) := by
    simpa [one_add_one_eq_two] using (mul_left_cancel₀ hc.ne' h).symm
  exact hα (neg_eq_zero.mp ((Real.rpow_right_inj two_pos (by norm_num)).mp h2))

/-- The harmonic schedule `c / (t + 1)` is admissible for no matrix, whatever `c` is: for `c ≤ 0`
its steps are not positive, and for `c > 0` it is not constant and its relative decrement
`1 / (t + 2)` is of the same order as the step. -/
theorem not_isAdmissibleStepSize_div_add_one {c : ℝ} :
    ¬ A.IsAdmissibleStepSize (fun t : ℕ ↦ c / ((t : ℝ) + 1)) := by
  intro hγ
  have hc : 0 < c := by simpa using hγ.pos 0
  have h := (isAdmissibleStepSize_mul_rpow_iff (A := A) hc one_ne_zero).not.mpr (by simp)
  exact h (by simpa [Real.rpow_neg_one, div_eq_mul_inv] using hγ)

/-- A constant step `η` is admissible for a real diagonal matrix `diagonal d` exactly when
`η > 0` and `0 < η d i < 2` for every `i`, that is, when `η > 0` and `|1 - η d i| < 1` for every
`i`. -/
@[simp]
theorem isAdmissibleStepSize_const_diagonal_iff {d : n → ℝ} {η : ℝ} :
    (diagonal d).IsAdmissibleStepSize (fun _ ↦ η) ↔ 0 < η ∧ ∀ i, 0 < d i ∧ η * d i < 2 := by
  rw [isAdmissibleStepSize_const_iff, spectrum_map_algebraMap_diagonal, Set.forall_mem_range]
  refine and_congr_right fun hη ↦ forall_congr' fun i ↦ ?_
  rw [Complex.norm_one_sub_ofReal_mul_lt_one_iff hη]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
  constructor
  · intro h
    have hd : 0 < d i := by nlinarith [sq_nonneg (d i)]
    exact ⟨hd, by nlinarith⟩
  · rintro ⟨hd, h⟩
    nlinarith

/-- A constant step `η` is admissible for the `1 × 1` matrix `[a]` exactly when `η > 0` and
`0 < η a < 2`, that is, when `η > 0` and `|1 - η a| < 1`. -/
@[simp]
theorem isAdmissibleStepSize_const_fin_one_iff {a η : ℝ} :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsAdmissibleStepSize (fun _ ↦ η) ↔
      0 < η ∧ 0 < a ∧ η * a < 2 := by
  rw [← diagonal_vec1, isAdmissibleStepSize_const_diagonal_iff, Fin.forall_fin_one]
  simp

end Matrix
