/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.Data.ENNReal.Holder
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.Independence.Process.Supremum
import TauCeti.Probability.Moments.Variance.Array

/-!
# Arrays of independent Brownian motions

Let the `n`th row of an array consist of independent real Brownian motions `B n i`, for `i` in a
finite type `ι n`, where the reciprocals of the row lengths are summable. Nothing is assumed about
the joint law of different rows. The squared running maximum of a Brownian motion up to time `t` has
mean `t`, and the row averages of the squared running maxima minus `t` tend to zero almost surely.
It follows that, almost surely, the row averages of the squares `B n i s ^ 2` are eventually bounded
by any constant `c > 2 t`, for all `s ≤ t` at once.

This controls the fluctuations of random matrices with Brownian coordinates over a time interval,
in the normalized Frobenius norm, as the size of the matrix tends to infinity.

## Main results

* `TauCeti.Probability.ae_tendsto_inv_card_mul_sum_iSup_Iic_sq_sub`: the row averages of the
  squared running maxima minus `t` tend to zero.
* `TauCeti.Probability.ae_eventually_forall_le_inv_card_mul_sum_sq_le`: the uniform bound on the row
  averages of the squares.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  {B : ∀ n, ι n → ℝ≥0 → Ω → ℝ}

/-- For an array with rows of independent real Brownian motions, coupled arbitrarily, and with
summable reciprocals of the row lengths, the row averages of `(sup_{s ≤ t} B s) ^ 2 - t` tend to
zero almost surely. -/
theorem ae_tendsto_inv_card_mul_sum_iSup_Iic_sq_sub (hB : ∀ n i, IsBrownianReal (B n i) P)
    (hindep : ∀ n, iIndepFun (fun i ω t ↦ B n i t ω) P)
    (hcard : Summable fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i, ((⨆ s : Set.Iic t, B n i s ω) ^ 2 - t)) atTop (𝓝 0) := by
  have := (hindep 0).isProbabilityMeasure
  have hmem (n : ℕ) (i : ι n) : MemLp (fun ω ↦ (⨆ s : Set.Iic t, B n i s ω) ^ 2) 2 P := by
    have h := (hB n i).memLp_iSup_Iic t (p := 4) (by finiteness)
    simpa only [sq] using h.fun_mul h
  have hind (n : ℕ) : iIndepFun (fun i ω ↦ ⨆ s : Set.Iic t, B n i s ω) P :=
    iIndepFun.iSup_of_ae_continuous
      ((hindep n).comp (fun _ f (s : Set.Iic t) ↦ f s) fun _ ↦ by fun_prop) fun i ↦
        (hB n i).cont.mono fun _ h ↦ h.comp continuous_subtypeVal
  -- all squared maxima have the same variance, since they have the same law
  have hvar (n : ℕ) (i : ι n) : Var[fun ω ↦ (⨆ s : Set.Iic t, B n i s ω) ^ 2; P] =
      Var[fun x ↦ x ^ 2; (gaussianReal 0 t).map (|·|)] := by
    have h := (hB n i).hasLaw_iSup_Iic_map_abs t
    rw [← h.map_eq, variance_map (by fun_prop) h.aemeasurable, Function.comp_def]
  simpa only [(hB _ _).integral_iSup_Iic_sq] using
    ae_tendsto_inv_card_mul_sum_sub_integral hmem (fun n i j hij ↦
      (((hind n).indepFun hij).comp (φ := (· ^ 2)) (ψ := (· ^ 2)) (by fun_prop)
        (by fun_prop)).covariance_eq_zero (hmem n i) (hmem n j)) (fun n i ↦ (hvar n i).le) hcard

/-- For an array with rows of independent real Brownian motions, coupled arbitrarily, and with
summable reciprocals of the row lengths, almost surely, for every `c > 2 t`, the row averages of the
squares at the times `s ≤ t` are eventually all at most `c`. The factor `2` is not optimal. -/
theorem ae_eventually_forall_le_inv_card_mul_sum_sq_le (hB : ∀ n i, IsBrownianReal (B n i) P)
    (hindep : ∀ n, iIndepFun (fun i ω t ↦ B n i t ω) P)
    (hcard : Summable fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 2 * t < c → ∀ᶠ n in atTop, ∀ s ≤ t,
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, B n i s ω ^ 2 ≤ c := by
  have hneg := ae_tendsto_inv_card_mul_sum_iSup_Iic_sq_sub (B := fun n i ↦ -B n i)
    (fun n i ↦ (hB n i).neg) (fun n ↦ (hindep n).comp (fun _ f t ↦ -f t) fun _ ↦ by fun_prop)
    hcard t
  filter_upwards [ae_tendsto_inv_card_mul_sum_iSup_Iic_sq_sub hB hindep hcard t, hneg,
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun i ↦ (hB n i).cont] with ω h₁ h₂ hcont c hc
  have : CompactSpace (Set.Iic t) :=
    isCompact_iff_compactSpace.1 (Set.Icc_bot (a := t) ▸ isCompact_Icc)
  have hle {g : ℝ≥0 → ℝ} (hg : Continuous g) {s : ℝ≥0} (hs : s ≤ t) :
      g s ≤ ⨆ r : Set.Iic t, g r :=
    le_ciSup (f := fun r : Set.Iic t ↦ g r)
      (isCompact_range (hg.comp continuous_subtypeVal)).bddAbove ⟨s, hs⟩
  have h₃ : (0 : ℝ) + 0 < c - 2 * t := by linarith
  filter_upwards [(h₁.add h₂).eventually_le_const h₃] with n hn s hs
  have hcard : (Fintype.card (ι n) : ℝ)⁻¹ * (Fintype.card (ι n) * (2 * t)) ≤ 2 * t := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) inv_mul_le_one
  have hsum : (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, B n i s ω ^ 2 ≤ (Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i, ((⨆ r : Set.Iic t, B n i r ω) ^ 2 + (⨆ r : Set.Iic t, (-B n i) r ω) ^ 2) := by
    gcongr with i
    rcases le_total 0 (B n i s ω) with h | h
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ h (hle (hcont n i) hs) 2) (sq_nonneg _)
    · exact le_add_of_nonneg_of_le (sq_nonneg _)
        (neg_sq (B n i s ω) ▸ pow_le_pow_left₀ (neg_nonneg.2 h) (hle (hcont n i).neg hs) 2)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_add_distrib, mul_add, mul_sub] at hn hsum hcard ⊢
  linarith

end TauCeti.Probability
