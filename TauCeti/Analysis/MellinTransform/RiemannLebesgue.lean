/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.MellinInversion
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.MellinTransform.StripBounds

/-!
# The Riemann–Lebesgue lemma for the Mellin transform

On every vertical line the Mellin transform tends to `0` at `±i∞`: `𝓜f(σ + iτ) → 0` as
`|τ| → ∞`, since on the line `Re s = σ` the transform is a Fourier transform (Mathlib's
`mellin_eq_fourier`). If `f ∈ X_(a,b)` (written `∀ σ ∈ Ioo a b, MellinConvergent f σ`) and
`[α, β] ⊆ (a, b)`, the convergence is uniform in `σ ∈ [α, β]`: the map
`σ ↦ ∫₀^∞ |x^{σ-1} - x^{σ₀-1}| ‖f(x)‖ dx` is continuous and vanishes at `σ₀`, it bounds
`‖𝓜f(σ + iτ) - 𝓜f(σ₀ + iτ)‖` for every `τ`, and `[α, β]` is covered by finitely many of the
neighbourhoods on which it is small.

Adapted from B. Braams, `lean-SFIT`, `SFIT/Mellin/Analytic.lean`
(<https://github.com/bjbraams/lean-SFIT>), with a proof that needs no compactly supported
approximation. References: C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin
Analysis, Transform Theory, and Applications*, Birkhäuser, 2025, Theorem 6.11, p. 131; R. B. Paris
and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press, 2001,
Lemma 3.1, p. 85.

## Main results

* `TauCeti.tendsto_mellin_vertical`: `𝓜f(σ + iτ) → 0` as `|τ| → ∞`, for every `f` and `σ`.
* `TauCeti.tendstoUniformlyOn_mellin_vertical`: the convergence is uniform on closed substrips of
  the strip of absolute convergence.
-/

public section

open Set MeasureTheory Complex Filter Topology
open scoped FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Riemann–Lebesgue on vertical lines**: `𝓜f(σ + iτ) → 0` as `|τ| → ∞`, for every `f` and
`σ` (for `f ∉ X_σ` the transform is `0` on the whole line). -/
theorem tendsto_mellin_vertical (f : ℝ → E) (σ : ℝ) :
    Tendsto (fun τ : ℝ ↦ mellin f (σ + τ * I)) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun τ : ℝ ↦ (2 * Real.pi)⁻¹ * τ) (cocompact ℝ) (cocompact ℝ) :=
    tendsto_cocompact_mul_left₀ (inv_ne_zero (by positivity))
  refine ((Real.zero_at_infty_fourier
    (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u)))).comp h).congr fun τ ↦ ?_
  simp [mellin_eq_fourier, div_eq_inv_mul]

/-- **Uniform Riemann–Lebesgue on closed substrips.** If `f ∈ X_(a,b)` and `[α, β] ⊆ (a, b)`,
then `𝓜f(σ + iτ) → 0` as `|τ| → ∞`, uniformly in `σ ∈ [α, β]`. -/
theorem tendstoUniformlyOn_mellin_vertical {f : ℝ → E} {a b α β : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hαβ : Icc α β ⊆ Ioo a b) :
    TendstoUniformlyOn (fun (τ σ : ℝ) ↦ mellin f (σ + τ * I)) 0 (cocompact ℝ) (Icc α β) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, -, hcover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun σ₀ : ℝ ↦ {σ : ℝ | ∀ τ : ℝ, ‖mellin f (σ + τ * I) - mellin f (σ₀ + τ * I)‖ < ε / 2})
    fun σ₀ hσ₀ ↦ by
      filter_upwards [Metric.equicontinuousAt_iff_right.mp
        (equicontinuousAt_mellin hf (hαβ hσ₀)) _ (half_pos hε)] with σ hσ τ
      rw [← dist_eq_norm, dist_comm]
      exact hσ τ
  have hsmall : ∀ᶠ τ : ℝ in cocompact ℝ, ∀ σ₀ ∈ t, ‖mellin f (σ₀ + τ * I)‖ < ε / 2 :=
    (eventually_all_finset t).2 fun σ₀ _ ↦ by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (tendsto_mellin_vertical f σ₀).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
  filter_upwards [hsmall] with τ hτ σ hσ
  obtain ⟨σ₀, hσ₀t, hσ₀⟩ := mem_iUnion₂.1 (hcover hσ)
  rw [Pi.zero_apply, dist_zero_left]
  calc ‖mellin f (σ + τ * I)‖
      ≤ ‖mellin f (σ + τ * I) - mellin f (σ₀ + τ * I)‖ + ‖mellin f (σ₀ + τ * I)‖ :=
        norm_le_norm_sub_add _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hσ₀ τ) (hτ σ₀ hσ₀t)
    _ = ε := add_halves ε

end TauCeti
