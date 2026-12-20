/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Besov

/-!
# Derivatives on the Bessel-potential scale of the line

On the real line, with values in any complex Banach space `G` and for every exponent
`1 ≤ p ≤ ∞`, a directional derivative and a second derivative both map Mathlib's
Bessel-potential space `H^{s,p}(ℝ, G)` to `H^{s-2,p}(ℝ, G)`. Consequently `n ≤ 2ℓ` derivatives
map `H^{s+2ℓ,p}(ℝ, G)` to `H^{s,p}(ℝ, G)`, and at `s = 0` every derivative of order at most `2ℓ`
of an element of `H^{2ℓ,p}(ℝ, G)` is an `Lᵖ` function, with norm bounded by a constant times the
`H^{2ℓ,p}` norm. This is the analytic content of the inclusion of the Bessel-potential space
`H^{2ℓ,p}` in the Sobolev space `W^{2ℓ,p}` on the line; the derivatives here are derivatives of
tempered distributions, and this file does not restate the result for `TauCeti.MemWkp`. No
geometric assumption on `G` (such as UMD) and no restriction `1 < p < ∞` is needed, in contrast
with the first-order statement `TemperedDistribution.MemSobolev.lineDerivOp_of_one_lt`, which
needs a complex Hilbert space target and `1 < p < ∞`. In higher dimensions the second-order step
is not available for general `G`: there it is the boundedness of products of two Riesz
transforms.

## The argument

Write `J^s` for the Bessel potential of order `s`, the Fourier multiplier with symbol
`(1 + ξ²)^{s/2}` in Mathlib's normalization `𝓕 f(ξ) = ∫ e^{-2πixξ} f(x) dx`.

* **One derivative.** The resolvent `J^{-2}` is convolution with the Bessel kernel
  `G₂(x) = π e^{-2π|x|}` (`TauCeti.besselKernel_two_eq_pi_mul_exp`). Its derivative
  `∂_m J^{-2}`, the multiplier with symbol `2πi m ξ / (1 + ξ²)`, is convolution with the
  integrable kernel `TauCeti.lineDerivBesselKernelTwo m`, `x ↦ -2π² m sign(x) e^{-2π|x|}`, whose
  Fourier transform is computed by `TauCeti.fourier_sign_mul_exp_neg_mul_abs`. Its `L¹` norm, at
  most `2π |m|`, bounds the operator on every Bochner `Lᵖ` by Young's inequality
  (`TemperedDistribution.exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le`). The
  construction follows the one for `J^{-δ}` itself,
  `TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`.
* **Two derivatives.** On the line `∂_m ∂_w = 4π² m w (1 - J²)`, since the symbol of `J²` is
  `1 + ξ²`. Both `1` and `J²` map `H^{s,p}` to `H^{s-2,p}` contractively, so no kernel is needed
  (`TemperedDistribution.lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two`).
* **Iteration.** Write `n ≤ 2ℓ` derivatives as `ℓ` blocks of at most two derivatives and apply
  the two previous steps block by block.

## Main declarations

* `TemperedDistribution.exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le`: for
  `f ∈ Lᵖ(ℝ, G)`, `∂_m J^{-2} f` is the `Lᵖ` function `K_m ⋆ f`, of norm at most
  `2π |m| ‖f‖_p`.
* `TemperedDistribution.MemSobolev.lineDerivOp_sub_two`,
  `TemperedDistribution.MemSobolev.lineDerivOp_lineDerivOp_sub_two`: one or two derivatives map
  `H^{s,p}(ℝ, G)` to `H^{s-2,p}(ℝ, G)`.
* `TemperedDistribution.MemSobolev.iteratedLineDerivOp_sub_two_mul`: `n ≤ 2ℓ` derivatives map
  `H^{s,p}(ℝ, G)` to `H^{s-2ℓ,p}(ℝ, G)`.
* `BesselPotentialSpace.norm_le_of_toDistr_eq_lineDerivOp`,
  `BesselPotentialSpace.norm_le_of_toDistr_eq_lineDerivOp_lineDerivOp`: the explicit bounds
  `‖∂_m u‖_{H^{s-2,p}} ≤ 2π |m| ‖u‖_{H^{s,p}}` and
  `‖∂_m ∂_w u‖_{H^{s-2,p}} ≤ 8π² |m w| ‖u‖_{H^{s,p}}`.
* `BesselPotentialSpace.iteratedLineDerivCLM`: `∂^v` for `v : Fin n → ℝ` with `n ≤ 2ℓ`, as a
  bounded operator `H^{s+2ℓ,p}(ℝ, G) →L[ℂ] H^{s,p}(ℝ, G)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 5.6, pp. 452–457.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace Convolution LineDeriv Real

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TemperedDistribution

open TauCeti

omit [CompleteSpace G] in
/-- Young's inequality for the kernel of `∂_m J^{-2}`: convolution with it has norm at most
`2π |m|` on every `Lᵖ`. -/
private theorem eLpNorm_lineDerivBesselKernelTwo_convolution_le (m : ℝ)
    (f : Lp G p (volume : Measure ℝ)) :
    eLpNorm (lineDerivBesselKernelTwo m ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : ℝ → G)) p volume ≤
      ENNReal.ofReal (2 * π * |m|) * eLpNorm f p volume := by
  calc _ ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := G)‖ₑ * eLpNorm _ 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le _ (integrable_lineDerivBesselKernelTwo m).aestronglyMeasurable
          (Lp.aestronglyMeasurable f) Fact.out
    _ ≤ 1 * ENNReal.ofReal (2 * π * |m|) * eLpNorm f p volume :=
        mul_le_mul_left (mul_le_mul' ContinuousLinearMap.opENorm_lsmul_le
          (eLpNorm_lineDerivBesselKernelTwo_one_le m)) _
    _ = ENNReal.ofReal (2 * π * |m|) * eLpNorm f p volume := by rw [one_mul]

/-- **The derivative of the resolvent on the line is convolution with an integrable kernel.**
For `f ∈ Lᵖ(ℝ, G)`, `1 ≤ p ≤ ∞`, and a direction `m : ℝ`, the tempered distribution
`∂_m J^{-2} f` is the `Lᵖ` function `K_m ⋆ f` with `K_m(y) = -2π² m sign(y) e^{-2π|y|}`
(`TauCeti.lineDerivBesselKernelTwo`), the derivative of the Bessel kernel `G₂(y) = π e^{-2π|y|}`
of `J^{-2}` (`TauCeti.besselKernel_two_eq_pi_mul_exp`); its norm is at most `2π |m| ‖f‖_p`. The
construction follows `TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`, with
the kernel of `∂_m J^{-2}` in place of the Bessel kernel. -/
theorem exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le (m : ℝ)
    (f : Lp G p (volume : Measure ℝ)) :
    ∃ g : Lp G p (volume : Measure ℝ),
      ∂_{m} (besselPotential ℝ G (-2) (f : 𝓢'(ℝ, G))) = g ∧
      g =ᵐ[volume] lineDerivBesselKernelTwo m ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : ℝ → G) ∧
      ‖g‖ ≤ 2 * π * |m| * ‖f‖ := by
  have hb : (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ _)
  have hi : (fun x : ℝ ↦ ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hσ : ((2 * π * Complex.I) • ((fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)) *
      fun x : ℝ ↦ ((inner ℝ x m : ℝ) : ℂ))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * π * Complex.I)).smul (hb.mul hi)
  obtain ⟨g, hg, hgK, hgf⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
    (integrable_lineDerivBesselKernelTwo m) hσ (fourier_lineDerivBesselKernelTwo m) f
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top f).ne)
    (eLpNorm_lineDerivBesselKernelTwo_convolution_le m f)
  refine ⟨g, ?_, hgK, ?_⟩
  · rw [← hg, lineDeriv_eq_fourierMultiplierCLM, besselPotential,
      fourierMultiplierCLM_fourierMultiplierCLM_apply hb hi, fourierMultiplierCLM_smul (hb.mul hi),
      smul_apply]
  · rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def] at hgf

/-- **One derivative costs two orders on the line.** For every complex Banach space `G` and
`1 ≤ p ≤ ∞`, a directional derivative maps `H^{s,p}(ℝ, G)` to `H^{s-2,p}(ℝ, G)`: the operator
`∂_m J^{-2}` is convolution with an integrable kernel
(`TemperedDistribution.exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le`). -/
theorem MemSobolev.lineDerivOp_sub_two {s : ℝ} {f : 𝓢'(ℝ, G)} (hf : MemSobolev s p f) {m : ℝ} :
    MemSobolev (s - 2) p (∂_{m} f) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨g, hg, -, -⟩ := exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le m F
  refine ⟨g, ?_⟩
  rw [← lineDerivOp_besselPotential, ← hg, ← hF, besselPotential_besselPotential_apply,
    sub_eq_add_neg]

/-- **Two derivatives cost two orders on the line.** For every complex Banach space `G` and
`1 ≤ p ≤ ∞`, `∂_m ∂_w` maps `H^{s,p}(ℝ, G)` to `H^{s-2,p}(ℝ, G)`: it is `4π² m w (1 - J²)`
(`TemperedDistribution.lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two`). -/
theorem MemSobolev.lineDerivOp_lineDerivOp_sub_two {s : ℝ} {f : 𝓢'(ℝ, G)}
    (hf : MemSobolev s p f) {m w : ℝ} : MemSobolev (s - 2) p (∂_{m} (∂_{w} f)) := by
  rw [lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two]
  refine ((hf.of_le (by linarith)).sub ?_).smul _
  rwa [memSobolev_besselPotential_iff, add_sub_cancel]

/-- **`2ℓ` derivatives cost `2ℓ` orders on the line.** For every complex Banach space `G`,
`1 ≤ p ≤ ∞` and directions `v : Fin n → ℝ` with `n ≤ 2ℓ`, the iterated derivative `∂^v` maps
`H^{s,p}(ℝ, G)` to `H^{s-2ℓ,p}(ℝ, G)`. At `s = 2ℓ` every derivative of order at most `2ℓ` of an
element of `H^{2ℓ,p}(ℝ, G)` lies in `H^{0,p} = Lᵖ`. -/
theorem MemSobolev.iteratedLineDerivOp_sub_two_mul {s : ℝ} {f : 𝓢'(ℝ, G)}
    (hf : MemSobolev s p f) {n ℓ : ℕ} (hn : n ≤ 2 * ℓ) (v : Fin n → ℝ) :
    MemSobolev (s - 2 * ℓ) p (∂^{v} f) := by
  induction ℓ generalizing n s f with
  | zero =>
    obtain rfl : n = 0 := by omega
    simpa using hf
  | succ ℓ ih =>
    match n, hn, v with
    | 0, _, v => simpa using hf.of_le (by linarith)
    | 1, _, v =>
      rw [LineDeriv.iteratedLineDerivOp_one]
      exact (hf.lineDerivOp_sub_two (m := v 0)).of_le (by push_cast; linarith)
    | n + 2, hn, v =>
      rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left]
      have h := (ih hf (n := n) (by omega) (Fin.tail (Fin.tail v))).lineDerivOp_lineDerivOp_sub_two
        (m := v 0) (w := Fin.tail v 0)
      convert h using 1
      push_cast
      ring

end TemperedDistribution

namespace BesselPotentialSpace

variable {s : ℝ}

/-- **The bound for one derivative on the line.** If `v ∈ H^{s-2,p}(ℝ, G)` is the derivative
`∂_m u` of `u ∈ H^{s,p}(ℝ, G)`, then `‖v‖ ≤ 2π |m| ‖u‖`, for every `1 ≤ p ≤ ∞`. -/
theorem norm_le_of_toDistr_eq_lineDerivOp {m : ℝ} {u : H^{s, p}(ℝ, G)}
    {v : H^{s - 2, p}(ℝ, G)} (huv : v.toDistr = ∂_{m} u.toDistr) :
    ‖v‖ ≤ 2 * π * |m| * ‖u‖ := by
  obtain ⟨g, hg, -, hgu⟩ :=
    exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le m u.toLp
  have hv : v.toLp = g := Lp.toTemperedDistribution_injective <| by
    -- `simp only` beta-reduces the injectivity goal to an equation of tempered distributions.
    simp only
    rw [← v.bessel_toDistr_eq_toLp, huv, ← lineDerivOp_besselPotential, ← hg,
      ← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, sub_eq_add_neg]
  rw [← norm_toLp_eq v, hv, ← norm_toLp_eq u]
  exact hgu

/-- **The bound for two derivatives on the line.** If `v ∈ H^{s-2,p}(ℝ, G)` is the derivative
`∂_m ∂_w u` of `u ∈ H^{s,p}(ℝ, G)`, then `‖v‖ ≤ 8π² |m w| ‖u‖`, for every `1 ≤ p ≤ ∞`. -/
theorem norm_le_of_toDistr_eq_lineDerivOp_lineDerivOp {m w : ℝ} {u : H^{s, p}(ℝ, G)}
    {v : H^{s - 2, p}(ℝ, G)} (huv : v.toDistr = ∂_{m} (∂_{w} u.toDistr)) :
    ‖v‖ ≤ 8 * π ^ 2 * |m * w| * ‖u‖ := by
  -- `v = 4π² m w (ι u - J² u)`, with `ι` the inclusion `H^{s,p} ⊆ H^{s-2,p}` and `J² u` the
  -- element of `H^{s-2,p}` with the same `Lᵖ` function as `u`.
  set Ju : H^{s - 2, p}(ℝ, G) := ofLp (s - 2) u.toLp
  have hJu : Ju.toDistr = besselPotential ℝ G 2 u.toDistr := by
    have hs : -(s - 2) = -s + 2 := by ring
    rw [toDistr_ofLp, ← u.besselPotential_neg_toLp_eq, besselPotential_besselPotential_apply, hs]
  have hv : v = ((4 * π ^ 2 * m * w : ℝ) : ℂ) • (inclusion (by linarith) u - Ju) := ext <| by
    rw [toDistr_smul, toDistr_sub, toDistr_inclusion, hJu, huv,
      lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two]
  have hJu_norm : ‖Ju‖ = ‖u‖ := by rw [← norm_toLp_eq Ju, ← norm_toLp_eq u, toLp_ofLp]
  rw [hv, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc (4 * π ^ 2) m w, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)]
  calc 4 * π ^ 2 * |m * w| * ‖inclusion _ u - Ju‖
      ≤ 4 * π ^ 2 * |m * w| * (‖u‖ + ‖u‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (norm_inclusion_apply_le _ u) hJu_norm.le)
    _ = 8 * π ^ 2 * |m * w| * ‖u‖ := by ring

/-- **Derivatives on the Bessel-potential scale of the line.** For directions `v : Fin n → ℝ`
with `n ≤ 2ℓ`, the iterated derivative `∂^v` as a bounded operator
`H^{s+2ℓ,p}(ℝ, G) →L[ℂ] H^{s,p}(ℝ, G)`, for every complex Banach space `G` and `1 ≤ p ≤ ∞`
(`TemperedDistribution.MemSobolev.iteratedLineDerivOp_sub_two_mul`). At `s = 0` its values are
`Lᵖ` functions through `BesselPotentialSpace.inclusionLp`: every derivative of order at most `2ℓ`
of an element of `H^{2ℓ,p}(ℝ, G)` lies in `Lᵖ(ℝ, G)`, with norm bounded by a constant times the
`H^{2ℓ,p}` norm. -/
def iteratedLineDerivCLM {n ℓ : ℕ} (hn : n ≤ 2 * ℓ) (v : Fin n → ℝ) :
    H^{s + 2 * ℓ, p}(ℝ, G) →L[ℂ] H^{s, p}(ℝ, G) :=
  mapCLM (LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢'(ℝ, G) v) fun u ↦ by
    simpa using u.memSobolev_toDistr.iteratedLineDerivOp_sub_two_mul hn v

/-- `iteratedLineDerivCLM hn v` acts on the underlying tempered distributions by `∂^v`. -/
@[simp]
theorem toDistr_iteratedLineDerivCLM {n ℓ : ℕ} (hn : n ≤ 2 * ℓ) (v : Fin n → ℝ)
    (u : H^{s + 2 * ℓ, p}(ℝ, G)) :
    (iteratedLineDerivCLM hn v u).toDistr = ∂^{v} u.toDistr := by
  simp [iteratedLineDerivCLM]

end BesselPotentialSpace
