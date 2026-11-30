/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Lebesgue integrals of cut-off functions

Multiplying a function `u` by a scalar cutoff `χ` with `‖χ‖ ≤ 1` and support in a set `s` does
not increase the Lebesgue integral of its extended norm beyond that of `u` over `s`.

Neither the cutoffs nor `u` need be measurable. For a nonmeasurable function the Lebesgue integral
`∫⁻` of its extended norm is the lower integral (the supremum over measurable minorants), so the
statements are about these lower integrals. For an a.e.-strongly measurable `f`, `∫⁻ ‖f‖ₑ` is the
`L¹` seminorm `eLpNorm f 1 μ`.

## Main statements

* `TauCeti.lintegral_enorm_smul_le_setLIntegral_of_support_subset`: `∫⁻ ‖χ • u‖ₑ ≤ ∫⁻_s ‖u‖ₑ`.
* `TauCeti.tendsto_lintegral_enorm_smul_sub_of_eventually_eq_one`: if cutoffs are eventually
  bounded and almost every point is eventually fixed by them, then `∫⁻ ‖χ n • u - u‖ₑ → 0` for
  every `u` of finite integral.
-/

public section

namespace TauCeti

open Filter MeasureTheory Function Set
open scoped Topology

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- Multiplying by a cutoff `χ` with `‖χ‖ ≤ 1` almost everywhere and `support χ ⊆ s` does not
increase the Lebesgue integral of the extended norm beyond that over `s`:
`∫⁻ ‖χ • u‖ₑ ≤ ∫⁻_s ‖u‖ₑ`. Neither `s` nor the functions need be measurable; for nonmeasurable
functions both sides are lower integrals. -/
theorem lintegral_enorm_smul_le_setLIntegral_of_support_subset [SeminormedAddGroup 𝕜]
    [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {χ : α → 𝕜}
    (hχ1 : ∀ᵐ x ∂μ, ‖χ x‖ ≤ 1) (hχs : support χ ⊆ s) (u : α → E) :
    ∫⁻ x, ‖χ x • u x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖u x‖ₑ ∂μ := by
  refine (lintegral_mono_ae (hχ1.mono fun x hx => eNorm_smul_le.trans ?_)).trans
    (lintegral_indicator_le _ s)
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    exact mul_le_of_le_one_left' (by simpa [← ofReal_norm] using hx)
  · simp [notMem_support.mp fun hmem => hxs (hχs hmem)]

/-- **Cutoffs recover a function.** If the cutoffs `χ n` are eventually bounded by a constant
almost everywhere and almost every point is eventually fixed by them, then the Lebesgue integral
`∫⁻ ‖χ n • u - u‖ₑ` tends to `0` for every `u` of finite integral, by dominated convergence.
Neither the cutoffs nor `u` need be measurable, in which case these integrals are lower integrals.
If `χ n • u - u` is eventually a.e.-strongly measurable, then `eLpNorm (χ n • u - u) 1 μ → 0`
(by `eLpNorm_one_eq_lintegral_eNorm`). -/
theorem tendsto_lintegral_enorm_smul_sub_of_eventually_eq_one [SeminormedAddGroup 𝕜] [Monoid 𝕜]
    [SeminormedAddGroup E] [MulAction 𝕜 E] [IsBoundedSMul 𝕜 E] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {χ : ι → α → 𝕜} {u : α → E} {C : ℝ}
    (hu : HasFiniteIntegral u μ) (hχ : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖χ n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, ∀ᶠ n in l, χ n x = 1) :
    Tendsto (fun n => ∫⁻ x, ‖χ n x • u x - u x‖ₑ ∂μ) l (𝓝 0) := by
  -- `c • 0` is at distance `‖c - 1‖ * 0 = 0` from `1 • 0 = 0`, which bounds `‖c • y‖`.
  have hsmul (c : 𝕜) (y : E) : ‖c • y‖ₑ ≤ ‖c‖ₑ * ‖y‖ₑ := by
    have h0 : dist (c • (0 : E)) 0 ≤ 0 := by simpa using dist_pair_smul c 1 (0 : E)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖c • y‖ = dist (c • y) 0 := (dist_zero_right _).symm
      _ ≤ dist (c • y) (c • 0) + dist (c • (0 : E)) 0 := dist_triangle _ _ _
      _ ≤ ‖c‖ * ‖y‖ + 0 := add_le_add (by simpa using dist_smul_pair c y 0) h0
      _ = ‖c‖ * ‖y‖ := add_zero _
  -- The integrands need not be measurable: pass to measurable minorants with the same integrals.
  choose g hgm hgle hgeq using fun n =>
    exists_measurable_le_lintegral_eq μ fun x => ‖χ n x • u x - u x‖ₑ
  have hdom : ∀ᶠ n in l, ∀ᵐ x ∂μ, g n x ≤ (ENNReal.ofReal C + 1) * ‖u x‖ₑ :=
    hχ.mono fun n hn => hn.mono fun x hx => calc
      g n x ≤ ‖χ n x • u x‖ₑ + ‖u x‖ₑ := (hgle n x).trans eNorm_sub_le
      _ ≤ ENNReal.ofReal C * ‖u x‖ₑ + ‖u x‖ₑ := by
        grw [hsmul, ← ofReal_norm, ENNReal.ofReal_le_ofReal hx]
      _ = (ENNReal.ofReal C + 1) * ‖u x‖ₑ := by ring
  have hfin : ∫⁻ x, (ENNReal.ofReal C + 1) * ‖u x‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) hu.ne
  -- Where `χ n x = 1`, the integrand and hence its minorant vanish.
  have hzero : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) l (𝓝 0) :=
    hlim.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun n hn =>
      (nonpos_iff_eq_zero.mp ((hgle n x).trans_eq (by simp [hn]))).symm)
  simp_rw [hgeq]
  simpa using tendsto_lintegral_filter_of_dominated_convergence (f := fun _ => 0) _
    (.of_forall hgm) hdom hfin hzero

end TauCeti
