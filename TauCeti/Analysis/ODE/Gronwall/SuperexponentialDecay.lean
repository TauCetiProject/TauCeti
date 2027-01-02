/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.Gronwall.Segment

/-!
# Solutions of bounded linear systems do not decay superexponentially

Let `f₁, …, fₙ` solve a linear system `f i' = ∑ j, a i j • f j` on `[t₀, ∞)` whose coefficients
`a i j` are bounded. By Grönwall's inequality, read backwards in time, `‖f t‖` is at least
`‖f t₀‖ exp (-K (t - t₀))` for some `K`. So if every `f i` is `O(exp (-c t))` at infinity for every
real `c`, then all `f i` vanish on `[t₀, ∞)`.

## Main results

* `TauCeti.norm_mul_exp_neg_le_norm_of_norm_deriv_le`: the lower bound given by Grönwall's
  inequality.
* `TauCeti.eqOn_zero_of_hasDerivAt_sum_smul_of_isBigO_exp`: a solution of a linear system with
  bounded coefficients that decays faster than every exponential is zero.
-/

public section

open Asymptotics Filter Set

namespace TauCeti

/-- **Grönwall's inequality as a lower bound.** If `‖f'‖ ≤ K ‖f‖` on `[t₀, t]`, then `‖f‖` decreases
from `t₀` to `t` by at most the factor `exp (-K (t - t₀))`. -/
theorem norm_mul_exp_neg_le_norm_of_norm_deriv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : ℝ → F} {K t₀ t : ℝ} (ht : t₀ ≤ t)
    (hf : ∀ s ∈ Icc t₀ t, HasDerivAt f (f' s) s) (hK : ∀ s ∈ Icc t₀ t, ‖f' s‖ ≤ K * ‖f s‖) :
    ‖f t₀‖ * Real.exp (-(K * (t - t₀))) ≤ ‖f t‖ := by
  have hseg : segment ℝ t t₀ = Icc t₀ t := by rw [segment_symm, segment_eq_Icc ht]
  have h := norm_le_norm_mul_exp_of_norm_deriv_le (𝕜 := ℝ) (f := f) (a := t) (b := t₀) (K := K)
    (fun z hz ↦ (hf z (hseg ▸ hz)).differentiableAt)
    (fun z hz ↦ (hf z (hseg ▸ hz)).deriv ▸ hK z (hseg ▸ hz))
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht)] at h
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]

/-- **A solution of a linear system with bounded coefficients that decays faster than every
exponential is zero.** The functions `f i` are only constrained on `[t₀, ∞)`; the decay holds in
particular for functions satisfying `TauCeti.SuperexponentialDecay`. -/
theorem eqOn_zero_of_hasDerivAt_sum_smul_of_isBigO_exp {𝕜 F ι : Type*} [NormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [Fintype ι] {f : ι → ℝ → F}
    {a : ι → ι → ℝ → 𝕜} {t₀ : ℝ}
    (hf : ∀ i, ∀ t ∈ Ici t₀, HasDerivAt (f i) (∑ j, a i j t • f j t) t)
    (ha : ∀ i j, ∃ C, ∀ t ∈ Ici t₀, ‖a i j t‖ ≤ C)
    (hdecay : ∀ i, ∀ c : ℝ, f i =O[atTop] fun t ↦ Real.exp (-(c * t))) (i : ι) :
    EqOn (f i) 0 (Ici t₀) := by
  choose C hC using ha
  let K := ∑ i, ∑ j, |C i j|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let v : ℝ → ι → F := fun t i ↦ f i t
  have hv : ∀ t ∈ Ici t₀, HasDerivAt v (fun i ↦ ∑ j, a i j t • f j t) t := fun t ht ↦
    hasDerivAt_pi.2 fun i ↦ hf i t ht
  have hK : ∀ t ∈ Ici t₀, ‖fun i ↦ ∑ j, a i j t • f j t‖ ≤ K * ‖v t‖ := fun t ht ↦ by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))).2 fun i ↦ ?_
    calc ‖∑ j, a i j t • f j t‖ ≤ ∑ j, |C i j| * ‖v t‖ := norm_sum_le_of_le _ fun j _ ↦ by
          rw [norm_smul]
          exact mul_le_mul ((hC i j t ht).trans (le_abs_self _)) (norm_le_pi_norm (v t) j)
            (norm_nonneg _) (abs_nonneg _)
      _ = (∑ j, |C i j|) * ‖v t‖ := (Finset.sum_mul ..).symm
      _ ≤ K * ‖v t‖ := by
          gcongr
          exact Finset.single_le_sum (f := fun i ↦ ∑ j, |C i j|)
            (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  intro s hs
  obtain ⟨D, hD⟩ := (isBigO_pi.2 fun i ↦ hdecay i (K + 1) :
    v =O[atTop] fun t ↦ Real.exp (-((K + 1) * t))).bound
  have hlow : ∀ᶠ t in atTop, ‖v s‖ ≤ D * Real.exp (-(K * s)) * Real.exp (-t) := by
    filter_upwards [hD, eventually_ge_atTop s] with t ht hst
    have h := (norm_mul_exp_neg_le_norm_of_norm_deriv_le hst
      (fun u hu ↦ hv u (hs.trans hu.1)) (fun u hu ↦ hK u (hs.trans hu.1))).trans ht
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add] at h
    refine h.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hlim : Tendsto (fun t ↦ D * Real.exp (-(K * s)) * Real.exp (-t)) atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (D * Real.exp (-(K * s)))
  exact congr_fun (norm_le_zero_iff.1 (ge_of_tendsto hlim hlow)) i

end TauCeti
