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
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.MellinTransform.WeightedNorm
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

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
Analysis and Its Basic Associated Metric*, Theorem 6.11, p. 131; R. B. Paris and D. Kaminski,
*Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press, 2001, Lemma 3.1, p. 85.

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

/-- On a vertical line, the Mellin integrands at two abscissae differ in norm by
`|x^{σ-1} - x^{σ'-1}| ‖y‖`. -/
private theorem norm_cpow_smul_sub_cpow_smul {x : ℝ} (hx : 0 < x) (σ σ' τ : ℝ) (y : E) :
    ‖(x : ℂ) ^ ((σ : ℂ) + τ * I - 1) • y - (x : ℂ) ^ ((σ' : ℂ) + τ * I - 1) • y‖ =
      |x ^ (σ - 1) - x ^ (σ' - 1)| * ‖y‖ := by
  have h (c : ℝ) :
      (x : ℂ) ^ ((c : ℂ) + τ * I - 1) = (x : ℂ) ^ ((τ : ℂ) * I) * (x ^ (c - 1) : ℝ) := by
    rw [ofReal_cpow hx.le, ← cpow_add _ _ (ofReal_ne_zero.2 hx.ne')]
    congr 1
    push_cast
    ring
  have h₁ : ‖(x : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
    simp [norm_cpow_eq_rpow_re_of_pos hx]
  rw [h, h, ← sub_smul, ← mul_sub, norm_smul, norm_mul, h₁, one_mul, ← ofReal_sub, norm_real,
    Real.norm_eq_abs]

/-- For `f ∈ X_σ ∩ X_{σ'}`, the Mellin transforms at `σ + iτ` and `σ' + iτ` differ by at most
`∫₀^∞ |x^{σ-1} - x^{σ'-1}| ‖f(x)‖ dx`, uniformly in `τ`. -/
private theorem norm_mellin_sub_le {f : ℝ → E} {σ σ' : ℝ} (hσ : MellinConvergent f σ)
    (hσ' : MellinConvergent f σ') (τ : ℝ) :
    ‖mellin f (σ + τ * I) - mellin f (σ' + τ * I)‖ ≤
      ∫ x in Ioi 0, |x ^ (σ - 1) - x ^ (σ' - 1)| * ‖f x‖ := by
  rw [mellin, mellin, ← integral_sub (hσ.of_re_mem_Icc hσ (by simp))
    (hσ'.of_re_mem_Icc hσ' (by simp))]
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
  exact norm_cpow_smul_sub_cpow_smul hx σ σ' τ (f x)

/-- If `f ∈ X_(a,b)` and `a < σ₀ < b`, then `𝓜f(σ + iτ)` is close to `𝓜f(σ₀ + iτ)` for `σ` near
`σ₀`, uniformly in `τ`: the bound `∫₀^∞ |x^{σ-1} - x^{σ₀-1}| ‖f(x)‖ dx` is continuous in `σ` and
vanishes at `σ₀`. -/
private theorem eventually_forall_norm_mellin_sub_lt {f : ℝ → E} {a b σ₀ ε : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hσ₀ : σ₀ ∈ Ioo a b) (hε : 0 < ε) :
    ∀ᶠ σ : ℝ in 𝓝 σ₀, ∀ τ : ℝ, ‖mellin f (σ + τ * I) - mellin f (σ₀ + τ * I)‖ < ε := by
  obtain ⟨a', ha', ha'σ⟩ := exists_between hσ₀.1
  obtain ⟨b', hσb', hb'⟩ := exists_between hσ₀.2
  have hX (σ : ℝ) (hσ : σ ∈ Icc a' b') : MellinConvergent f σ :=
    hf σ ⟨ha'.trans_le hσ.1, hσ.2.trans_lt hb'⟩
  have hmeas := (hf σ₀ hσ₀).aestronglyMeasurable
  have hI (σ : ℝ) (hσ : σ ∈ Icc a' b') :
      IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1) * ‖f x‖) (Ioi 0) := by
    have := (mellin_convergent_iff_norm subset_rfl measurableSet_Ioi hmeas).1 (hX σ hσ)
    rwa [ofReal_re] at this
  have hD : ContinuousAt (fun σ ↦ ∫ x in Ioi 0, |x ^ (σ - 1) - x ^ (σ₀ - 1)| * ‖f x‖) σ₀ := by
    refine continuousAt_of_dominated (bound := fun x ↦ 2 * (x ^ (a' - 1) * ‖f x‖ +
        x ^ (b' - 1) * ‖f x‖)) (Eventually.of_forall fun σ ↦ ?_) ?_
      (((hI a' (left_mem_Icc.2 (ha'σ.trans hσb').le)).add
        (hI b' (right_mem_Icc.2 (ha'σ.trans hσb').le))).const_mul 2) ?_
    · exact (by fun_prop : Measurable fun x : ℝ ↦
        |x ^ (σ - 1) - x ^ (σ₀ - 1)|).aestronglyMeasurable.mul hmeas.norm
    · filter_upwards [Ioo_mem_nhds ha'σ hσb'] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hle (c : ℝ) (hc : c ∈ Ioo a' b') : x ^ (c - 1) ≤ x ^ (a' - 1) + x ^ (b' - 1) :=
        Real.rpow_le_rpow_add_rpow_of_mem_Icc hx ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [Real.norm_of_nonneg (by positivity)]
      calc |x ^ (σ - 1) - x ^ (σ₀ - 1)| * ‖f x‖
          ≤ (x ^ (σ - 1) + x ^ (σ₀ - 1)) * ‖f x‖ := by
            gcongr
            exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (Real.rpow_pos_of_pos hx _),
              abs_of_pos (Real.rpow_pos_of_pos hx _)])
        _ ≤ (2 * (x ^ (a' - 1) + x ^ (b' - 1))) * ‖f x‖ := by
            gcongr
            linarith [hle σ hσ, hle σ₀ ⟨ha'σ, hσb'⟩]
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (((Real.continuousAt_const_rpow hx.ne').comp
        (continuousAt_id.sub continuousAt_const)).sub continuousAt_const).abs.mul
          continuousAt_const
  filter_upwards [hD.eventually (gt_mem_nhds (by simpa using hε)), Ioo_mem_nhds ha'σ hσb']
    with σ hσ hσ' τ
  exact (norm_mellin_sub_le (hX σ (Ioo_subset_Icc_self hσ')) (hX σ₀ ⟨ha'σ.le, hσb'.le⟩)
    τ).trans_lt hσ

/-- **Uniform Riemann–Lebesgue on closed substrips.** If `f ∈ X_(a,b)` and `[α, β] ⊆ (a, b)`,
then `𝓜f(σ + iτ) → 0` as `|τ| → ∞`, uniformly in `σ ∈ [α, β]`. -/
theorem tendstoUniformlyOn_mellin_vertical {f : ℝ → E} {a b α β : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hαβ : Icc α β ⊆ Ioo a b) :
    TendstoUniformlyOn (fun (τ σ : ℝ) ↦ mellin f (σ + τ * I)) 0 (cocompact ℝ) (Icc α β) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, -, hcover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun σ₀ : ℝ ↦ {σ : ℝ | ∀ τ : ℝ, ‖mellin f (σ + τ * I) - mellin f (σ₀ + τ * I)‖ < ε / 2})
    fun σ₀ hσ₀ ↦ eventually_forall_norm_mellin_sub_lt hf (hαβ hσ₀) (half_pos hε)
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
