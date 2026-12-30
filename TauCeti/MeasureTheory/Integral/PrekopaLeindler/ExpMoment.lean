/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.UniformConvex

/-!
# Exponential moments of Lipschitz functions under strongly log-concave measures

Let `ν` be a reference measure with the Prékopa–Leindler property at the weight `1 / 2`, and let `V`
be strongly convex. Under the measure with density proportional to `exp (-V)`, a Lipschitz function
`g` has finite exponential moments of every real order
(`StrongConvexOn.integrable_exp_mul_tilted_of_lipschitzWith`).

The Prékopa–Leindler inequality for uniformly convex potentials, applied to `min (t g) n` and
`min (-t g) 0`, bounds `∫ exp (min (t g) n)` independently of `n`, and Fatou's lemma concludes.

## References

* S. G. Bobkov and M. Ledoux, *From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev
  inequalities*, Geometric and Functional Analysis **10** (2000), 1028–1052, for the
  Prékopa–Leindler inequality for uniformly convex potentials.
-/

public section

open Filter MeasureTheory TauCeti
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **Exponential integrability of Lipschitz functions.** Let the measure `ν` with the
Prékopa–Leindler property at the weight `1 / 2` be carried by `s`, and let `V` be `κ`-strongly
convex on `s` with `κ > 0`. Every real exponential moment of a Lipschitz function is finite under
the tilted measure with density proportional to `exp (-V)` against `ν`. The space may be
infinite-dimensional. -/
theorem StrongConvexOn.integrable_exp_mul_tilted_of_lipschitzWith {ν : Measure E} {s : Set E}
    {κ : ℝ} {V : E → ℝ} (hV : StrongConvexOn s κ V) (hκ : 0 < κ) (hν : ν.HasPrekopaLeindler 2⁻¹)
    (hs : ∀ᵐ x ∂ν, x ∈ s) {g : E → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * g x)) (ν.tilted fun x ↦ -V x) := by
  rcases eq_zero_or_isProbabilityMeasure (ν.tilted fun x ↦ -V x) with h0 | _
  · simp [h0]
  have hgc := hg.continuous
  -- Exponentials of continuous functions that are bounded above are integrable.
  have hint {u : E → ℝ} (hu : Continuous u) {b : ℝ} (hb : ∀ x, u x ≤ b) :
      Integrable (fun x ↦ Real.exp (u x)) (ν.tilted fun x ↦ -V x) := by
    simpa only [one_mul] using
      ProbabilityTheory.integrable_exp_mul_of_le 1 b zero_le_one hu.aemeasurable (.of_forall hb)
  -- Prékopa–Leindler for `t g` cut off at `n`, `-t g` cut off at `0`, and a constant.
  have hPL (n : ℕ) := hV.integral_exp_rpow_mul_integral_exp_rpow_le hν (by norm_num) (by norm_num)
    hs (u := fun x ↦ min (t * g x) n) (v := fun x ↦ min (-(t * g x)) 0)
    (w := fun _ ↦ (|t| * K) ^ 2 / (2 * κ)) (integrable_const _) fun x _ y _ ↦ by
      have hinc : t * g x - t * g y ≤ |t| * K * ‖x - y‖ := by
        rw [← mul_sub, mul_assoc]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hg.dist_le_mul x y
      have hsq : |t| * K * ‖x - y‖ / 2 ≤
          (|t| * K) ^ 2 / (2 * κ) + κ / 8 * ‖x - y‖ ^ 2 := by
        have h : 0 ≤ (2 * (|t| * K) - κ * ‖x - y‖) ^ 2 / (8 * κ) := by positivity
        field_simp at h ⊢
        linarith
      have h₁ := min_le_left (t * g x) (n : ℝ)
      have h₂ := min_le_left (-(t * g y)) 0
      norm_num
      linarith
  have hpos := integral_exp_pos (hint (u := fun x ↦ min (-(t * g x)) 0) (by fun_prop)
    fun x ↦ min_le_right _ _)
  -- The bound does not depend on `n`, so Fatou's lemma applies.
  refine integrable_of_tendsto_of_integral_le (l := atTop)
    (F := fun (n : ℕ) x ↦ Real.exp (min (t * g x) n))
    (.of_forall fun n ↦ hint (by fun_prop) fun x ↦ min_le_right _ _)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ (Real.exp_pos _).le)
    (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_) (.of_forall fun n ↦ ?_)
    (D := (Real.exp ((|t| * K) ^ 2 / (2 * κ)) / (∫ x, Real.exp (min (-(t * g x)) 0)
      ∂ν.tilted fun x ↦ -V x) ^ (2⁻¹ : ℝ)) ^ (2 : ℝ))
  · filter_upwards [eventually_ge_atTop ⌈t * g x⌉₊] with n hn
    rw [min_eq_left (Nat.ceil_le.1 hn)]
  · have h := hPL n
    rw [integral_const, probReal_univ, one_smul, ← le_div_iff₀ (by positivity),
      show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] at h
    rwa [Real.rpow_inv_le_iff_of_pos (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (by positivity) two_pos] at h
