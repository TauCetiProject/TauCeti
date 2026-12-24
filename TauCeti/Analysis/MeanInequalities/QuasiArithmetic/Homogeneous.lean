/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MeanInequalities.PowerMean
public import TauCeti.Analysis.MeanInequalities.QuasiArithmetic.Basic
import TauCeti.MeasureTheory.Function.MeasurableLogarithm

/-!
# Homogeneous quasi-arithmetic means are power means

The weighted power mean with exponent `r ≠ 0` is the quasi-arithmetic mean on `(0, ∞)` with
generator `t ↦ t ^ r`, and the geometric mean, the power mean with exponent `0`, is the one with
generator `Real.log`. These means are positively homogeneous in the data
(`TauCeti.powerMean_smul`). Conversely, a quasi-arithmetic mean on `(0, ∞)` with a continuous
strictly increasing generator that is positively homogeneous for all finite weighted data is a
power mean.

For `r < 0` the generator `t ↦ t ^ r` is decreasing; the increasing generator `t ↦ -t ^ r` has the
same mean by `TauCeti.quasiArithMean_neg`.

## Main results

* `TauCeti.quasiArithMean_rpow`, `TauCeti.quasiArithMean_log`: power means are quasi-arithmetic
  means.
* `TauCeti.exists_eq_mul_log_or_rpow_of_homogeneous`: the generator of a homogeneous
  quasi-arithmetic mean is an increasing affine function of `Real.log t` or of a power `t ^ r`.
* `TauCeti.exists_powerMean_eq_of_homogeneous`: a homogeneous quasi-arithmetic mean is a power
  mean.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 84, p. 68.
* P. S. Bullen, *Handbook of Means and Their Inequalities*, Kluwer, 2003, Ch. IV, Theorem 6,
  p. 272.
-/

public section

open Finset Function Set

namespace TauCeti

variable {ι : Type*} [Fintype ι] {w x : ι → ℝ}

/-- The quasi-arithmetic mean on `(0, ∞)` with generator `t ↦ t ^ r`, `r ≠ 0`, is the power mean
with exponent `r`. -/
theorem quasiArithMean_rpow {r : ℝ} (hr : r ≠ 0) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, 0 < x i) :
    quasiArithMean (fun t ↦ t ^ r) (Ioi 0) w x = powerMean w x r :=
  quasiArithMean_eq_of_apply_eq
    ((Real.rpow_left_injOn hr).mono Ioi_subset_Ici_self)
    (powerMean_pos hw (hw1 ▸ one_pos) (fun i _ ↦ hx i) r)
    (powerMean_rpow hw (fun i _ ↦ (hx i).le) hr)

/-- The quasi-arithmetic mean on `(0, ∞)` with generator `Real.log` is the geometric mean, the
power mean with exponent `0`. -/
theorem quasiArithMean_log (w : ι → ℝ) (hx : ∀ i, 0 < x i) :
    quasiArithMean Real.log (Ioi 0) w x = powerMean w x 0 := by
  rw [powerMean_zero_eq_exp w fun i _ ↦ hx i]
  exact quasiArithMean_eq_of_apply_eq Real.log_injOn_pos (Real.exp_pos _) (Real.log_exp _)

variable {φ : ℝ → ℝ}

/-- If the quasi-arithmetic mean on `(0, ∞)` with generator `φ` is positively homogeneous, then
`t ↦ φ (k * t)` generates the same mean for every `k > 0`, so it is an increasing affine function
of `φ`. -/
private theorem exists_apply_mul_eq_of_homogeneous (hφc : ContinuousOn φ (Ioi 0))
    (hφm : StrictMonoOn φ (Ioi 0))
    (hhom : ∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, 0 < x i) →
      ∀ k : ℝ, 0 < k → quasiArithMean φ (Ioi 0) w (k • x) = k * quasiArithMean φ (Ioi 0) w x)
    {k : ℝ} (hk : 0 < k) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Ioi (0 : ℝ), φ (k * t) = a * φ t + b := by
  have hmaps : MapsTo (fun t ↦ k * t) (Ioi 0) (Ioi 0) := fun t ht ↦ mul_pos hk ht
  have hkm : StrictMonoOn (fun t ↦ φ (k * t)) (Ioi 0) := fun s hs t ht hst ↦
    hφm (hmaps hs) (hmaps ht) (mul_lt_mul_of_pos_left hst hk)
  refine (quasiArithMean_eq_iff ordConnected_Ioi hφc hφm
    (hφc.comp (continuous_const_mul k).continuousOn hmaps) hkm).1 fun n w x hw hw1 hx ↦ ?_
  refine (quasiArithMean_eq_of_apply_eq hkm.injOn
    (quasiArithMean_mem ordConnected_Ioi hφc hw hw1 hx) ?_).symm
  rw [← hhom n w x hw hw1 hx k hk,
    apply_quasiArithMean ordConnected_Ioi hφc hw hw1 (x := k • x) fun i ↦ hmaps (hx i)]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- If `ψ` is continuous on `(0, ∞)`, `ψ 1 = 0`, `ψ 2 ≠ 0` and `ψ (k * t) = A k * ψ t + ψ k`, then
the factor `A` is a real power, since it is continuous and multiplicative. -/
private theorem exists_eq_rpow_of_apply_mul_eq {ψ A : ℝ → ℝ} (hψc : ContinuousOn ψ (Ioi 0))
    (hψ1 : ψ 1 = 0) (hψ2 : ψ 2 ≠ 0)
    (hA : ∀ k ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), ψ (k * t) = A k * ψ t + ψ k) :
    ∃ r : ℝ, ∀ k ∈ Ioi (0 : ℝ), A k = k ^ r := by
  have h2 : (2 : ℝ) ∈ Ioi (0 : ℝ) := two_pos
  have hAeq : EqOn A (fun k ↦ (ψ (k * 2) - ψ k) / ψ 2) (Ioi 0) := fun k hk ↦ by
    rw [eq_div_iff hψ2, hA k hk 2 h2, add_sub_cancel_right]
  have hAc : ContinuousOn A (Ioi 0) :=
    (((hψc.comp (continuous_mul_const 2).continuousOn fun k hk ↦ mul_pos hk h2).sub
      hψc).div_const _).congr hAeq
  refine exists_eq_rpow_of_map_mul_Ioi hAc.domRestrict.measurable (fun k hk l hl ↦ ?_) ?_
  · have e := hA (k * l) (mul_pos hk hl) 2 h2
    rw [mul_assoc, hA k hk (l * 2) (mul_pos hl h2), hA l hl 2 h2, hA k hk l hl] at e
    exact mul_right_cancel₀ hψ2 (by linarith)
  · rw [hAeq (mem_Ioi.2 one_pos)]
    simp [hψ1, hψ2]

/-- The solutions `ψ` of `ψ (k * t) = A k * ψ t + ψ k` that are continuous on `(0, ∞)` with
`ψ 1 = 0 < ψ 2` are the multiples `a * Real.log t`, `0 < a`, and `a * (t ^ r - 1)`, `0 < a * r`. -/
private theorem eq_mul_log_or_rpow_of_apply_mul_eq {ψ A : ℝ → ℝ} (hψc : ContinuousOn ψ (Ioi 0))
    (hψ1 : ψ 1 = 0) (hψ2 : 0 < ψ 2)
    (hA : ∀ k ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), ψ (k * t) = A k * ψ t + ψ k) :
    (∃ a : ℝ, 0 < a ∧ ∀ t ∈ Ioi (0 : ℝ), ψ t = a * Real.log t) ∨
      ∃ r a : ℝ, 0 < a * r ∧ ∀ t ∈ Ioi (0 : ℝ), ψ t = a * (t ^ r - 1) := by
  have h2 : (2 : ℝ) ∈ Ioi (0 : ℝ) := two_pos
  obtain ⟨r, hr⟩ := exists_eq_rpow_of_apply_mul_eq hψc hψ1 hψ2.ne' hA
  rcases eq_or_ne r 0 with rfl | hr0
  · -- For exponent `0` the function `ψ` turns products into sums, so it is a logarithm.
    left
    obtain ⟨a, ha⟩ := exists_eq_log_smul_of_map_mul_Ioi hψc.domRestrict.measurable
      fun k hk t ht ↦ by rw [hA k hk t ht, hr k hk, Real.rpow_zero, one_mul, add_comm]
    refine ⟨a, ?_, fun t ht ↦ by rw [ha t ht, smul_eq_mul, mul_comm]⟩
    rw [ha 2 h2, smul_eq_mul] at hψ2
    exact pos_of_mul_pos_right hψ2 (Real.log_nonneg one_le_two)
  · -- Otherwise the symmetry of `ψ (t * 2)` in the factors gives `ψ` in terms of `t ^ r`.
    right
    have hq : 0 < r / (2 ^ r - 1) := by
      rcases hr0.lt_or_gt with h | h
      · exact div_pos_of_neg_of_neg h (sub_neg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h))
      · exact div_pos h (sub_pos.2 (Real.one_lt_rpow one_lt_two h))
    refine ⟨r, ψ 2 / (2 ^ r - 1), ?_, fun t ht ↦ ?_⟩
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_pos hψ2 hq
    · have e := hA t ht 2 h2
      rw [mul_comm t 2, hA 2 h2 t ht, hr t ht, hr 2 h2] at e
      rw [div_mul_eq_mul_div, eq_div_iff (div_ne_zero_iff.1 hq.ne').2]
      linarith

/-- **Generators of homogeneous means.** If the quasi-arithmetic mean on `(0, ∞)` with a
continuous strictly increasing generator `φ` is positively homogeneous for all finite weighted
data, then `φ` is an increasing affine function of `Real.log t` or of a power `t ^ r`, `r ≠ 0`;
the coefficient of `t ^ r` has the sign of `r`. -/
theorem exists_eq_mul_log_or_rpow_of_homogeneous (hφc : ContinuousOn φ (Ioi 0))
    (hφm : StrictMonoOn φ (Ioi 0))
    (hhom : ∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, 0 < x i) →
      ∀ k : ℝ, 0 < k → quasiArithMean φ (Ioi 0) w (k • x) = k * quasiArithMean φ (Ioi 0) w x) :
    (∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Ioi (0 : ℝ), φ t = a * Real.log t + b) ∨
      ∃ r a b : ℝ, 0 < a * r ∧ ∀ t ∈ Ioi (0 : ℝ), φ t = a * t ^ r + b := by
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := one_pos
  choose! A B _ hAB using fun k (hk : k ∈ Ioi (0 : ℝ)) ↦
    exists_apply_mul_eq_of_homogeneous hφc hφm hhom hk
  -- Normalize the generator to vanish at `1`.
  have key := eq_mul_log_or_rpow_of_apply_mul_eq (ψ := fun t ↦ φ t - φ 1) (A := A)
    (hφc.sub continuousOn_const) (sub_self _)
    (sub_pos.2 (hφm h1 (mem_Ioi.2 two_pos) one_lt_two)) fun k hk t ht ↦ by
      have := hAB k hk 1 h1
      rw [mul_one] at this
      rw [hAB k hk t ht, this]
      ring
  refine key.imp (fun ⟨a, ha, h⟩ ↦ ⟨a, φ 1, ha, fun t ht ↦ ?_⟩)
    fun ⟨r, a, ha, h⟩ ↦ ⟨r, a, φ 1 - a, ha, fun t ht ↦ ?_⟩ <;>
  linarith [h t ht]

/-- **Homogeneous quasi-arithmetic means are power means.** If the quasi-arithmetic mean on
`(0, ∞)` with a continuous strictly increasing generator is positively homogeneous for all finite
weighted data, then it is the power mean with one exponent `r`. -/
theorem exists_powerMean_eq_of_homogeneous (hφc : ContinuousOn φ (Ioi 0))
    (hφm : StrictMonoOn φ (Ioi 0))
    (hhom : ∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, 0 < x i) →
      ∀ k : ℝ, 0 < k → quasiArithMean φ (Ioi 0) w (k • x) = k * quasiArithMean φ (Ioi 0) w x) :
    ∃ r : ℝ, ∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, 0 < x i) →
      quasiArithMean φ (Ioi 0) w x = powerMean w x r := by
  obtain ⟨a, b, ha, h⟩ | ⟨r, a, b, ha, h⟩ :=
    exists_eq_mul_log_or_rpow_of_homogeneous hφc hφm hhom
  · refine ⟨0, fun n w x _ hw1 hx ↦ ?_⟩
    rw [quasiArithMean_congr h hx, quasiArithMean_add_const hw1, quasiArithMean_const_mul ha.ne',
      quasiArithMean_log w hx]
  · refine ⟨r, fun n w x hw hw1 hx ↦ ?_⟩
    rw [quasiArithMean_congr h hx, quasiArithMean_add_const hw1,
      quasiArithMean_const_mul (left_ne_zero_of_mul ha.ne'),
      quasiArithMean_rpow (right_ne_zero_of_mul ha.ne') hw hw1 hx]

end TauCeti
