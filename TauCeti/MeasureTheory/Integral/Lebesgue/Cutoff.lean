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

## Main statements

* `TauCeti.lintegral_enorm_smul_le_setLIntegral_of_support_subset`: `∫ ‖χ • u‖ ≤ ∫_s ‖u‖`.
* `TauCeti.tendsto_lintegral_enorm_smul_sub_of_eventually_eq_one`: uniformly bounded cutoffs
  that are eventually `1` at almost every point recover a function of finite integral in `L¹`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Function Set
open scoped Topology

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- Multiplying by a cutoff `χ` with `‖χ‖ ≤ 1` almost everywhere and `support χ ⊆ s` does not
increase the `L¹` norm on `s`: `∫ ‖χ • u‖ ≤ ∫_s ‖u‖`. Neither `s` nor the functions need be
measurable. -/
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

/-- **Cutoffs recover a function in `L¹`.** If the cutoffs `χ n` are eventually bounded by a
constant almost everywhere and almost every point is eventually fixed by them, then
`‖χ n • u - u‖₁ → 0` for every `u` of finite integral, by dominated convergence. Neither the
cutoffs nor `u` need be measurable. -/
theorem tendsto_lintegral_enorm_smul_sub_of_eventually_eq_one [SeminormedRing 𝕜]
    [SeminormedAddGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {χ : ι → α → 𝕜} {u : α → E} {C : ℝ}
    (hu : HasFiniteIntegral u μ) (hχ : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖χ n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, ∀ᶠ n in l, χ n x = 1) :
    Tendsto (fun n => ∫⁻ x, ‖χ n x • u x - u x‖ₑ ∂μ) l (𝓝 0) := by
  -- The integrands need not be measurable: pass to measurable minorants with the same integrals.
  choose g hgm hgle hgeq using fun n =>
    exists_measurable_le_lintegral_eq μ fun x => ‖χ n x • u x - u x‖ₑ
  have hdom : ∀ᶠ n in l, ∀ᵐ x ∂μ, g n x ≤ (ENNReal.ofReal C + 1) * ‖u x‖ₑ :=
    hχ.mono fun n hn => hn.mono fun x hx => calc
      g n x ≤ ‖χ n x • u x‖ₑ + ‖u x‖ₑ := (hgle n x).trans eNorm_sub_le
      _ ≤ ENNReal.ofReal C * ‖u x‖ₑ + ‖u x‖ₑ := by
        grw [eNorm_smul_le, ← ofReal_norm, ENNReal.ofReal_le_ofReal hx]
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
