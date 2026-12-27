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
  quasi-arithmetic mean is `a * Real.log t + b` with `0 < a`, or `a * t ^ r + b` with `r ≠ 0` and
  `a` of the same sign as `r`.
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
with exponent `r`, for nonnegative weights of positive total mass. Only the entries at nonzero
weights need to be positive. -/
theorem quasiArithMean_rpow {r : ℝ} (hr : r ≠ 0) (hw : ∀ i, 0 ≤ w i) (hwpos : 0 < ∑ i, w i)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) :
    quasiArithMean (fun t ↦ t ^ r) (Ioi 0) w x = powerMean w x r :=
  quasiArithMean_eq_of_apply_eq
    ((Real.rpow_left_injOn hr).mono Ioi_subset_Ici_self)
    (powerMean_pos hw hwpos (fun i hi ↦ hx i hi.ne') r)
    (powerMean_rpow hw (fun i hi ↦ (hx i hi).le) hr)

/-- The quasi-arithmetic mean on `(0, ∞)` with generator `Real.log` is the geometric mean, the
power mean with exponent `0`. Only the entries at nonzero weights need to be positive. -/
theorem quasiArithMean_log (w : ι → ℝ) (hx : ∀ i, w i ≠ 0 → 0 < x i) :
    quasiArithMean Real.log (Ioi 0) w x = powerMean w x 0 := by
  rw [powerMean_zero_eq_exp w hx]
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

/-- **Generators of homogeneous means.** If the quasi-arithmetic mean on `(0, ∞)` with a
continuous strictly increasing generator `φ` is positively homogeneous for all finite weighted
data, then on `(0, ∞)` either `φ t = a * Real.log t + b` with `0 < a`, or `φ t = a * t ^ r + b` with
`r ≠ 0` and `a` of the same sign as `r`. -/
theorem exists_eq_mul_log_or_rpow_of_homogeneous (hφc : ContinuousOn φ (Ioi 0))
    (hφm : StrictMonoOn φ (Ioi 0))
    (hhom : ∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, 0 < x i) →
      ∀ k : ℝ, 0 < k → quasiArithMean φ (Ioi 0) w (k • x) = k * quasiArithMean φ (Ioi 0) w x) :
    (∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Ioi (0 : ℝ), φ t = a * Real.log t + b) ∨
      ∃ r a b : ℝ, 0 < a * r ∧ ∀ t ∈ Ioi (0 : ℝ), φ t = a * t ^ r + b := by
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := one_pos
  choose! A B _ hAB using fun k (hk : k ∈ Ioi (0 : ℝ)) ↦
    exists_apply_mul_eq_of_homogeneous hφc hφm hhom hk
  have h2 : φ 1 < φ 2 := hφm h1 (mem_Ioi.2 two_pos) one_lt_two
  -- Normalize the generator to vanish at `1`; the signs come from its value at `2`.
  obtain ⟨a, h⟩ | ⟨r, a, h⟩ := exists_eq_mul_log_or_rpow_of_map_mul_Ioi
    (ψ := fun t ↦ φ t - φ 1) (A := A) (hφc.sub continuousOn_const).domRestrict.measurable
    (sub_self _) fun k hk t ht ↦ by
      have := hAB k hk 1 h1
      rw [mul_one] at this
      rw [hAB k hk t ht, this]
      ring
  · refine .inl ⟨a, φ 1, ?_, fun t ht ↦ by linarith [h t ht]⟩
    exact pos_of_mul_pos_left (h 2 two_pos ▸ sub_pos.2 h2) (Real.log_nonneg one_le_two)
  · refine .inr ⟨r, a, φ 1 - a, ?_, fun t ht ↦ by linarith [h t ht]⟩
    have ha : 0 < a * (2 ^ r - 1) := h 2 two_pos ▸ sub_pos.2 h2
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left ha
        (sub_neg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr)).le) hr
    · simp at ha
    · exact mul_pos (pos_of_mul_pos_left ha
        (sub_pos.2 (Real.one_lt_rpow one_lt_two hr)).le) hr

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
      quasiArithMean_log w fun i _ ↦ hx i]
  · refine ⟨r, fun n w x hw hw1 hx ↦ ?_⟩
    rw [quasiArithMean_congr h hx, quasiArithMean_add_const hw1,
      quasiArithMean_const_mul (left_ne_zero_of_mul ha.ne'),
      quasiArithMean_rpow (right_ne_zero_of_mul ha.ne') hw (hw1 ▸ one_pos) fun i _ ↦ hx i]

end TauCeti
