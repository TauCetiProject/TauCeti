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

Multiplying a function `u` by a scalar cutoff `χ` with `‖χ‖ ≤ 1` that vanishes almost everywhere
outside a set `s` does not increase the Lebesgue integral of its extended norm beyond that of `u`
over `s`. Scalars `χ n` converging almost everywhere to `χ₀`, with eventually bounded distance,
give `χ n • u → χ₀ • u` for these integrals.

Neither the scalars nor `u` need be measurable. For a nonmeasurable function the Lebesgue integral
`∫⁻` of its extended norm is the lower integral (the supremum over measurable minorants), so the
statements are about these lower integrals. For an a.e.-strongly measurable `f`, `∫⁻ ‖f‖ₑ` is the
`L¹` seminorm `eLpNorm f 1 μ`.

## Main statements

* `TauCeti.lintegral_enorm_smul_le_setLIntegral`: `∫⁻ ‖χ • u‖ₑ ≤ ∫⁻_s ‖u‖ₑ`.
* `TauCeti.tendsto_lintegral_enorm_smul_sub_smul`: if `χ n → χ₀` almost everywhere and
  `dist (χ n) χ₀` is eventually bounded almost everywhere, then `∫⁻ ‖χ n • u - χ₀ • u‖ₑ → 0`
  for every `u` of finite integral.
-/

public section

namespace TauCeti

open Filter MeasureTheory Function Set
open scoped Topology

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- Multiplying by a cutoff `χ` with `‖χ‖ ≤ 1` almost everywhere that vanishes almost everywhere
outside `s` does not increase the Lebesgue integral of the extended norm beyond that over `s`:
`∫⁻ ‖χ • u‖ₑ ≤ ∫⁻_s ‖u‖ₑ`. Neither `s` nor the functions need be measurable; for nonmeasurable
functions both sides are lower integrals. -/
theorem lintegral_enorm_smul_le_setLIntegral [SeminormedAddGroup 𝕜]
    [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {χ : α → 𝕜}
    (hχ1 : ∀ᵐ x ∂μ, ‖χ x‖ ≤ 1) (hχs : ∀ᵐ x ∂μ, x ∉ s → χ x = 0) (u : α → E) :
    ∫⁻ x, ‖χ x • u x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖u x‖ₑ ∂μ := by
  refine (lintegral_mono_ae ((hχ1.and hχs).mono fun x hx => eNorm_smul_le.trans ?_)).trans
    (lintegral_indicator_le _ s)
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    exact mul_le_of_le_one_left' (by simpa [← ofReal_norm] using hx.1)
  · simp [hx.2 hxs]

/-- **Scalar multiples of a fixed function converge.** If the scalars `χ n x` converge to `χ₀ x`
almost everywhere and are eventually within a constant distance `C` of `χ₀ x` almost everywhere,
then the Lebesgue integral `∫⁻ ‖χ n • u - χ₀ • u‖ₑ` tends to `0` for every `u` of finite
integral, by dominated convergence. Neither the scalars nor `u` need be measurable, in which case
these integrals are lower integrals. If `χ n • u - χ₀ • u` is eventually a.e.-strongly
measurable, then `eLpNorm (χ n • u - χ₀ • u) 1 μ → 0` (by `eLpNorm_one_eq_lintegral_eNorm`). -/
theorem tendsto_lintegral_enorm_smul_sub_smul [PseudoMetricSpace 𝕜] [Zero 𝕜]
    [SeminormedAddCommGroup E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {χ : ι → α → 𝕜} {χ₀ : α → 𝕜} {u : α → E} {C : ℝ}
    (hu : HasFiniteIntegral u μ) (hχ : ∀ᶠ n in l, ∀ᵐ x ∂μ, dist (χ n x) (χ₀ x) ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) l (𝓝 (χ₀ x))) :
    Tendsto (fun n => ∫⁻ x, ‖χ n x • u x - χ₀ x • u x‖ₑ ∂μ) l (𝓝 0) := by
  -- `IsBoundedSMul` bounds the error at a point by the distance of the scalars.
  have hsmul (c c' : 𝕜) (y : E) : ‖c • y - c' • y‖ₑ ≤ ENNReal.ofReal (dist c c') * ‖y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul dist_nonneg, ← dist_eq_norm_sub,
      ← dist_zero_right]
    exact ENNReal.ofReal_le_ofReal (dist_pair_smul c c' y)
  -- The integrands need not be measurable: pass to measurable minorants with the same integrals.
  choose g hgm hgle hgeq using fun n =>
    exists_measurable_le_lintegral_eq μ fun x => ‖χ n x • u x - χ₀ x • u x‖ₑ
  have hdom : ∀ᶠ n in l, ∀ᵐ x ∂μ, g n x ≤ ENNReal.ofReal C * ‖u x‖ₑ :=
    hχ.mono fun n hn => hn.mono fun x hx =>
      (hgle n x).trans ((hsmul _ _ _).trans (by gcongr))
  have hfin : ∫⁻ x, ENNReal.ofReal C * ‖u x‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.ne
  -- Where `χ n x → χ₀ x`, the bound and hence the minorant tend to `0`.
  have hzero : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) l (𝓝 0) :=
    hlim.mono fun x hx => by
      have hbd : Tendsto (fun n => ENNReal.ofReal (dist (χ n x) (χ₀ x)) * ‖u x‖ₑ) l (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const
          (ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)) (Or.inr eNorm_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
        (fun _ => zero_le) fun n => (hgle n x).trans (hsmul _ _ _)
  simp_rw [hgeq]
  simpa using tendsto_lintegral_filter_of_dominated_convergence (f := fun _ => 0) _
    (.of_forall hgm) hdom hfin hzero

end TauCeti
