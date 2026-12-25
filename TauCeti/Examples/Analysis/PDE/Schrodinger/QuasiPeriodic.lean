/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.QuasiPeriodic
public import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.MeasureTheory.Function.EssSup.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# A quasi-periodic potential on the line

With the basic frequencies `1` and `√2` and the coefficients `1/2` at `±e₁` and `±e₂`, the
quasi-periodic potential of `TauCeti.quasiPeriodicPotential` is `V(x) = cos x + cos (√2 x)`. Its
essential infimum is `-2`, which is not attained, and the spectrum of `-d²/dx² + V` lies in
`[-2, ∞)`.

Two exponential sums on the line show that both hypotheses of
`TauCeti.conj_linearCombination_innerProbChar` are needed: coefficients `i` at the frequencies `±1`
give `2 i cos x`, and coefficients `1/2` at the indices `±1` with the unrelated frequencies `1` and
`2` give `(e^{ix} + e^{2ix}) / 2`, which is not real.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter MeasureTheory Set
open scoped ComplexConjugate RealInnerProductSpace

namespace TauCeti.Examples.QuasiPeriodic

/-- The coefficients `1/2` at the indices `±e₁` and `±e₂` of `ℤ²`. -/
def coeff : (Fin 2 → ℤ) →₀ ℂ :=
  .single ![1, 0] (1 / 2) + .single ![-1, 0] (1 / 2) + .single ![0, 1] (1 / 2) +
    .single ![0, -1] (1 / 2)

/-- The potential `V(x) = cos x + cos (√2 x)`, with basic frequencies `1` and `√2`. -/
def potential : ℝ → ℝ := quasiPeriodicPotential ![1, √2] coeff

/-- The exponential sum defining the potential is `cos x + cos (√2 x)`. -/
theorem linearCombination_coeff (x : ℝ) :
    Finsupp.linearCombination ℂ
        (fun n ↦ innerProbChar (Fintype.linearCombination ℤ ![(1 : ℝ), √2] n)) coeff x =
      ((Real.cos x + Real.cos (√2 * x) : ℝ) : ℂ) := by
  have h₁ : ⟪x, Fintype.linearCombination ℤ ![(1 : ℝ), √2] ![1, 0]⟫ = x := by
    simp [Fintype.linearCombination_apply]
  have h₂ : ⟪x, Fintype.linearCombination ℤ ![(1 : ℝ), √2] ![-1, 0]⟫ = -x := by
    simp [Fintype.linearCombination_apply]
  have h₃ : ⟪x, Fintype.linearCombination ℤ ![(1 : ℝ), √2] ![0, 1]⟫ = √2 * x := by
    simp [Fintype.linearCombination_apply]
  have h₄ : ⟪x, Fintype.linearCombination ℤ ![(1 : ℝ), √2] ![0, -1]⟫ = -(√2 * x) := by
    simp [Fintype.linearCombination_apply]
  rw [linearCombination_innerProbChar_apply, coeff]
  simp only [Finsupp.sum_add_index', Finsupp.sum_single_index, zero_mul, add_mul, implies_true,
    h₁, h₂, h₃, h₄]
  push_cast
  linear_combination -(1 / 2 : ℂ) * two_cos (x : ℂ) - (1 / 2 : ℂ) * two_cos (√2 * x : ℂ)

theorem potential_apply (x : ℝ) : potential x = Real.cos x + Real.cos (√2 * x) := by
  rw [potential, quasiPeriodicPotential_apply, linearCombination_coeff, ofReal_re]

theorem abs_potential_le (x : ℝ) : |potential x| ≤ 2 := by
  rw [potential_apply]
  exact (abs_add_le _ _).trans
    (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one (√2 * x)])

theorem neg_two_le_potential (x : ℝ) : -2 ≤ potential x :=
  (abs_le.1 (abs_potential_le x)).1

/-- The value `-2` is not attained: `x` and `√2 x` are not both odd multiples of `π`. -/
theorem potential_ne_neg_two (x : ℝ) : potential x ≠ -2 := by
  intro h
  rw [potential_apply] at h
  have h₁ : Real.cos x = -1 := by
    linarith [Real.neg_one_le_cos x, Real.neg_one_le_cos (√2 * x)]
  have h₂ : Real.cos (√2 * x) = -1 := by linarith
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.1 h₁
  obtain ⟨n, hn⟩ := Real.cos_eq_neg_one_iff.1 h₂
  rw [← hm] at hn
  have hπ := Real.pi_ne_zero
  have h2 : √2 * (1 + 2 * m) = 1 + 2 * n := by
    refine mul_right_cancel₀ hπ ?_
    linear_combination -hn
  have h0 : ((1 + 2 * m : ℤ) : ℚ) ≠ 0 := by
    have : 1 + 2 * m ≠ 0 := by omega
    exact_mod_cast this
  refine irrational_sqrt_two.ne_rat (((1 + 2 * n : ℤ) : ℚ) / ((1 + 2 * m : ℤ) : ℚ)) ?_
  rw [Rat.cast_div, eq_div_iff (by exact_mod_cast h0)]
  push_cast
  exact h2

/-- The potential takes values arbitrarily close to `-2`: among the odd multiples `x` of `π`, the
numbers `√2 x` are dense modulo `2 π`. -/
theorem exists_potential_lt {a : ℝ} (ha : -2 < a) : ∃ x, potential x < a := by
  have hd : Dense (AddSubgroup.closure {√2 * (2 * Real.pi), 2 * Real.pi} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, mul_div_cancel_right₀ _ (by positivity)]
    exact irrational_sqrt_two
  obtain ⟨z, hz, hza⟩ := hd.exists_mem_open
    (isOpen_lt (by fun_prop : Continuous fun z ↦ Real.cos (z + √2 * Real.pi))
      (continuous_const (y := a + 1)))
    ⟨Real.pi - √2 * Real.pi, by simp only [mem_ofPred_eq, sub_add_cancel, Real.cos_pi]; linarith⟩
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz
  refine ⟨Real.pi + m * (2 * Real.pi), ?_⟩
  have h : √2 * (Real.pi + m * (2 * Real.pi)) =
      m • (√2 * (2 * Real.pi)) + n • (2 * Real.pi) + √2 * Real.pi - n * (2 * Real.pi) := by
    simp only [zsmul_eq_mul]
    ring
  rw [potential_apply, Real.cos_add_int_mul_two_pi, Real.cos_pi, h, Real.cos_sub_int_mul_two_pi]
  linarith [show _ < a + 1 from hza]

/-- The essential infimum of the potential is `-2`. -/
theorem essInf_potential : essInf potential volume = -2 := by
  have hV := (memLp_top_quasiPeriodicPotential ![1, √2] coeff volume).isBoundedUnder_ge
  have hV' := (memLp_top_quasiPeriodicPotential ![1, √2] coeff volume).isBoundedUnder_le
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_)
    (le_essInf_of_ae_le _ (.of_forall neg_two_le_potential) hV'.isCoboundedUnder_ge)
  obtain ⟨x, hx⟩ := exists_potential_lt ha
  have ho : IsOpen {x | potential x < a} :=
    isOpen_lt (continuous_quasiPeriodicPotential _ _) continuous_const
  rw [essInf]
  refine liminf_le_of_frequently_le (frequently_ae_iff.2 fun h ↦ ?_) hV
  exact (ho.measure_pos volume ⟨x, hx⟩).ne' (measure_mono_null (fun y (hy : _ < a) ↦ hy.le) h)

/-- The spectrum of `-d²/dx² + cos x + cos (√2 x)` lies in `[-2, ∞)`. -/
theorem realSpectrum_subset_Ici :
    LinearPMap.realSpectrum (schrodingerOperator ℂ potential) ⊆ Ici (-2) := by
  rw [← essInf_potential]
  exact realSpectrum_schrodingerOperator_subset_Ici (memLp_top_quasiPeriodicPotential _ _ _)

/-- Coefficients which are not conjugate symmetric: with the coefficient `i` at the frequencies
`±1`, the exponential sum is `2 i cos x`. -/
theorem linearCombination_of_not_conj_symmetric (x : ℝ) :
    Finsupp.linearCombination ℂ (fun n : ℤ ↦ innerProbChar (n : ℝ))
        (.single 1 I + .single (-1) I) x =
      2 * I * Real.cos x := by
  have h₁ : ⟪x, ((1 : ℤ) : ℝ)⟫ = x := by simp
  have h₂ : ⟪x, ((-1 : ℤ) : ℝ)⟫ = -x := by simp
  rw [linearCombination_innerProbChar_apply, Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _), h₁, h₂]
  push_cast
  linear_combination -I * two_cos (x : ℂ)

/-- The exponential sum with coefficient `i` at the frequencies `±1` is not real. -/
theorem conj_linearCombination_ne_of_not_conj_symmetric :
    conj (Finsupp.linearCombination ℂ (fun n : ℤ ↦ innerProbChar (n : ℝ))
        (.single 1 I + .single (-1) I) 0) ≠
      Finsupp.linearCombination ℂ (fun n : ℤ ↦ innerProbChar (n : ℝ))
        (.single 1 I + .single (-1) I) 0 := by
  rw [linearCombination_of_not_conj_symmetric]
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- Frequencies without `θ₋ₙ = -θₙ`: with the coefficients `1/2` at the indices `1` and `-1` and
the frequencies `1` and `2`, the exponential sum `(e^{ix} + e^{2ix}) / 2` is not real. -/
theorem conj_linearCombination_ne_of_not_neg :
    conj (Finsupp.linearCombination ℂ (fun n : ℤ ↦ innerProbChar (if n = 1 then (1 : ℝ) else 2))
        (.single 1 (1 / 2) + .single (-1) (1 / 2)) (Real.pi / 2)) ≠
      Finsupp.linearCombination ℂ (fun n : ℤ ↦ innerProbChar (if n = 1 then (1 : ℝ) else 2))
        (.single 1 (1 / 2) + .single (-1) (1 / 2)) (Real.pi / 2) := by
  have h : Finsupp.linearCombination ℂ (fun n : ℤ ↦ innerProbChar (if n = 1 then (1 : ℝ) else 2))
      (.single 1 (1 / 2) + .single (-1) (1 / 2)) (Real.pi / 2) = (I - 1) / 2 := by
    have h1 : ((Real.pi / 2 : ℝ) : ℂ) * I = Real.pi / 2 * I := by push_cast; ring
    have h2 : ((2 * (Real.pi / 2) : ℝ) : ℂ) * I = Real.pi * I := by push_cast; ring
    rw [linearCombination_innerProbChar_apply,
      Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _)]
    simp only [RCLike.inner_apply, conj_trivial, ite_true, show ¬ (-1 : ℤ) = 1 by norm_num,
      ite_false, one_mul, h1, h2, exp_pi_mul_I, exp_pi_div_two_mul_I]
    ring
  rw [h, Ne, conj_eq_iff_im]
  norm_num

end TauCeti.Examples.QuasiPeriodic
