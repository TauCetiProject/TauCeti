/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Consequences of dominated convergence for Lebesgue integrals

This file records a squeeze principle: if `f n ≤ g n + h n` and the integrals of `g n` and `h n`
tend to `0`, so does the integral of `f n`; dominated convergence to `0`, which needs no
measurability; and the reverse Fatou lemma for almost everywhere measurable functions and countably
generated filters. The latter and Fatou's lemma are also stated for the positive parts of
extended-real functions. The reverse Fatou lemma has a form for integrals over sets: the integrals
of a function of finite integral over measurable sets `s n` have limit superior at most its integral
over `limsup s n`, the set of points lying in infinitely many `s n`. Another form of the reverse
Fatou lemma bounds the integrals of products `w j * d j ^ m`, for a convergent weight `w j` and
factors `d j` which are eventually below every number above `ρ`. Reverse Fatou applied to measurable
minorants gives continuity from above of the lower integral, with no measurability assumed.

Bounded scalar coefficients, or bounded continuous linear maps composed on the left, converging
almost everywhere preserve `L¹` convergence of vector-valued sequences. This lets products pass
to the limit when the coefficient convergence is pointwise and the vector-valued factor converges
only in `L¹`. Scalars converging almost everywhere with eventually bounded distance to their
limit `χ₀` give `∫⁻ edist (χ n • u) (χ₀ • u) → 0` for a fixed `u` with `∫⁻ edist u 0 < ∞`,
for any bounded scalar action on a pseudometric space, with no measurability assumed.
Functions tending to `0` almost everywhere and dominated by a square integrable function have
squared norms with integrals tending to `0`. For example, if `‖h‖²` has finite integral and the
levels `u i` converge to a level `u₀` that `t` almost never takes, then `h` cut off outside
`{t ≤ u i}` converges in mean square to `h` cut off outside `{t ≤ u₀}`. Neither statement needs
measurability. Postcomposition with a Lipschitz map preserves `L¹` convergence as well.

## Main statements

* `TauCeti.tendsto_lintegral_zero_of_le_add`: the integral of a function bounded by the sum of
  two functions with integrals tending to `0` tends to `0`.
* `TauCeti.tendsto_lintegral_zero_of_dominated_convergence`: dominated convergence to `0`, for
  functions that need not be measurable.
* `TauCeti.tendsto_setLIntegral_enorm_add_sub`: `L¹` convergence on a set is preserved by sums.
* `TauCeti.tendsto_lintegral_zero_of_le_enorm_sub_mul_add`: errors bounded by
  `‖c i - c₀‖ₑ ‖g₀‖ₑ + M ‖g i - g₀‖ₑ`, for bounded almost everywhere convergent `c i` and
  `g i → g₀` in `L¹`, have integrals tending to `0`.
* `TauCeti.tendsto_lintegral_enorm_smul_sub`: bounded, almost everywhere convergent scalar
  coefficients preserve `L¹` convergence in any seminormed module.
* `TauCeti.tendsto_lintegral_edist_smul_smul`: if `χ n → χ₀` almost everywhere and
  `dist (χ n) χ₀` is eventually bounded almost everywhere, then
  `∫⁻ edist (χ n • u) (χ₀ • u) → 0` for every `u` with `∫⁻ edist u 0 < ∞`; neither the scalars
  nor `u` need be measurable.
* `TauCeti.tendsto_lintegral_enorm_clm_comp_sub`: the same for compositions with bounded,
  almost everywhere convergent continuous linear maps. For `Lᵖ`, `p < ∞`, with measurable
  factors, see `TauCeti.tendsto_eLpNorm_clm_comp_sub_clm_comp_of_ae_tendsto`.
* `LipschitzWith.tendsto_lintegral_enorm_comp_sub`: postcomposition with a Lipschitz map
  preserves `L¹` convergence.
* `TauCeti.limsup_lintegral_le'`: the reverse Fatou lemma for almost everywhere measurable
  functions and a countably generated filter.
* `MeasureTheory.lintegral_iInf_of_antitone`: the integral commutes with the infimum of a decreasing
  sequence with finite initial integral, for functions that need not be measurable.
* `TauCeti.limsup_lintegral_toENNReal_le`, `TauCeti.lintegral_toENNReal_liminf_le`: the reverse
  Fatou lemma and Fatou's lemma for the positive parts of extended-real functions.
* `TauCeti.limsup_setLIntegral_le`: `limsup ∫⁻_{s n} f ≤ ∫⁻_{limsup s n} f` when the `s n` lie
  in a set over which `f` has finite integral.
* `TauCeti.limsup_lintegral_mul_pow_le`: `limsup ∫⁻ w j * d j ^ m ≤ ∫⁻ w₀ * ρ ^ m` for dominated
  products, if `w j → w₀` and `d j x ≤ L` eventually for every `L > ρ x`, almost everywhere.
* `TauCeti.tendsto_lintegral_filter_limsup_of_dominated_convergence`: dominated convergence of
  `∫⁻ x, F j x ∂μ` to `∫⁻ x, limsup (fun j ↦ F j x) l ∂μ` under almost-everywhere convergence to
  some limit, without requiring a globally named limit function.
* `TauCeti.tendsto_lintegral_eNorm_sq_of_dominated_convergence`: `∫⁻ ‖u k‖² → 0` if `u k → 0`
  almost everywhere and the norms `‖u k‖` are dominated by `φ` with `∫⁻ ‖φ‖² < ∞`.
* `TauCeti.tendsto_lintegral_eNorm_sq_ite_le_sub`: mean square continuity in the level `u` of the
  cutoff of `h` outside `{t ≤ u}`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If eventually `f i ≤ g i + h i` almost everywhere and `g i` is almost everywhere measurable,
and the Lebesgue integrals of `g i` and `h i` tend to `0`, then so do those of `f i`. -/
theorem tendsto_lintegral_zero_of_le_add {ι : Type*} {l : Filter ι} {f g h : ι → α → ℝ≥0∞}
    (hfgh : ∀ᶠ i in l, f i ≤ᵐ[μ] g i + h i) (hg : ∀ᶠ i in l, AEMeasurable (g i) μ)
    (hgt : Tendsto (fun i ↦ ∫⁻ x, g i x ∂μ) l (𝓝 0))
    (hht : Tendsto (fun i ↦ ∫⁻ x, h i x ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, f i x ∂μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hgt.add hht) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hfgh, hg] with i hi hgi
  rw [← lintegral_add_left' hgi]
  exact lintegral_mono_ae hi

/-- **Dominated convergence to zero without measurability.** If the functions `F i` tend to `0`
almost everywhere and are eventually bounded, almost everywhere, by a function with finite
integral, then their integrals tend to `0`. Neither `F i` nor the bound need be measurable, in
which case these integrals are lower integrals. -/
theorem tendsto_lintegral_zero_of_dominated_convergence {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℝ≥0∞} (bound : α → ℝ≥0∞)
    (h_bound : ∀ᶠ i in l, ∀ᵐ x ∂μ, F i x ≤ bound x) (h_fin : ∫⁻ x, bound x ∂μ ≠ ∞)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, F i x ∂μ) l (𝓝 0) := by
  -- Pass to measurable minorants `G i ≤ F i` with the same integrals.
  choose G hGm hGF hFG using fun i ↦ exists_measurable_le_lintegral_eq μ (F i)
  simp_rw [hFG]
  simpa using tendsto_lintegral_filter_of_dominated_convergence (f := fun _ ↦ 0) bound
    (.of_forall hGm) (h_bound.mono fun i hi ↦ hi.mono fun x hx ↦ (hGF i x).trans hx) h_fin
    (h_lim.mono fun x hx ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
      (fun _ ↦ zero_le) fun i ↦ hGF i x)

/-- If two families converge in `L¹` on `W`, so does their sum. Only the errors of the first
family need to be almost everywhere strongly measurable. -/
theorem tendsto_setLIntegral_enorm_add_sub {H ι : Type*} [NormedAddCommGroup H] {W : Set α}
    {l : Filter ι} {a b : ι → α → H} {a₀ b₀ : α → H}
    (ha : ∀ n, AEStronglyMeasurable (fun x => a n x - a₀ x) (μ.restrict W))
    (h₁ : Tendsto (fun n => ∫⁻ x in W, ‖a n x - a₀ x‖ₑ ∂μ) l (𝓝 0))
    (h₂ : Tendsto (fun n => ∫⁻ x in W, ‖b n x - b₀ x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in W, ‖a n x + b n x - (a₀ x + b₀ x)‖ₑ ∂μ) l (𝓝 0) :=
  tendsto_lintegral_zero_of_le_add (μ := μ.restrict W)
    (.of_forall fun n ↦ .of_forall fun x ↦ by
      simpa only [Pi.add_apply, add_sub_add_comm] using eNorm_add_le _ _)
    (.of_forall fun n ↦ (ha n).eNorm) h₁ h₂

/-- **Errors of products with bounded, almost everywhere convergent coefficients.** Let the
coefficients `c i` be bounded by `M` and converge almost everywhere to `c₀`, and let `g i → g₀` in
`L¹`. If the errors `F i` are bounded by `‖c i - c₀‖ₑ ‖g₀‖ₑ + M ‖g i - g₀‖ₑ`, then their integrals
tend to `0`. This is the common estimate behind products such as `c i • g i` and compositions of
linear maps. -/
theorem tendsto_lintegral_zero_of_le_enorm_sub_mul_add {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {ν : Measure α} {M : ℝ≥0} {c : ℕ → α → X} {c₀ : α → X}
    {g : ℕ → α → Y} {g₀ : α → Y} {F : ℕ → α → ℝ≥0∞}
    (hc : ∀ i, AEStronglyMeasurable (c i) ν)
    (hg₀ : AEStronglyMeasurable g₀ ν) (hcM : ∀ i, ∀ᵐ x ∂ν, ‖c i x‖₊ ≤ M)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i => c i x) atTop (𝓝 (c₀ x)))
    (hg₀int : ∫⁻ x, ‖g₀ x‖ₑ ∂ν ≠ ∞)
    (hgg : Tendsto (fun i => ∫⁻ x, ‖g i x - g₀ x‖ₑ ∂ν) atTop (𝓝 0))
    (hF : ∀ i, ∀ᵐ x ∂ν, F i x ≤ ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ + M * ‖g i x - g₀ x‖ₑ) :
    Tendsto (fun i => ∫⁻ x, F i x ∂ν) atTop (𝓝 0) := by
  have hc₀ : AEStronglyMeasurable c₀ ν := aestronglyMeasurable_of_tendsto_ae atTop hc hlim
  -- the bound passes to the almost everywhere limit
  have hc₀M : ∀ᵐ x ∂ν, ‖c₀ x‖₊ ≤ M := (ae_all_iff.2 hcM).and hlim |>.mono fun x ⟨hx, hx'⟩ =>
    le_of_tendsto' ((continuous_nnNorm.tendsto _).comp hx') hx
  have hmeas (i : ℕ) : AEMeasurable (fun x => ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ) ν :=
    ((hc i).sub hc₀).eNorm.mul hg₀.eNorm
  refine tendsto_lintegral_zero_of_le_add (.of_forall hF) (.of_forall hmeas) ?_
    (by simpa only [lintegral_const_mul' _ _ ENNReal.coe_ne_top, mul_zero] using
      ENNReal.Tendsto.const_mul (a := M) hgg (Or.inr ENNReal.coe_ne_top))
  · simpa using tendsto_lintegral_of_dominated_convergence' (fun x => (M + M) * ‖g₀ x‖ₑ)
      (F := fun i x => ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ) (f := 0) hmeas
      (fun i => (hcM i).and hc₀M |>.mono fun x ⟨hx, hx'⟩ => by
        dsimp only
        gcongr
        exact eNorm_sub_le.trans (add_le_add (eNorm_le_coe.2 hx) (eNorm_le_coe.2 hx')))
      (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_ne_top (by simp) hg₀int)
      (hlim.mono fun x hx => by
        simpa using ENNReal.Tendsto.mul_const (hx.sub_const (c₀ x)).eNorm (Or.inr eNorm_ne_top))

/-- If bounded coefficients `c i` converge almost everywhere to `c₀` and `g i → g₀` in `L¹`,
then `c i • g i → c₀ • g₀` in `L¹`. The coefficients lie in any seminormed ring `𝕜` and the
functions take values in any seminormed `𝕜`-module with multiplicative norm of scalar
multiplication. -/
theorem tendsto_lintegral_enorm_smul_sub {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {ν : Measure α} {M : ℝ≥0} {c : ℕ → α → 𝕜} {c₀ : α → 𝕜} {g : ℕ → α → E} {g₀ : α → E}
    (hc : ∀ i, AEStronglyMeasurable (c i) ν)
    (hg₀ : AEStronglyMeasurable g₀ ν) (hcM : ∀ i, ∀ᵐ x ∂ν, ‖c i x‖₊ ≤ M)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i => c i x) atTop (𝓝 (c₀ x)))
    (hg₀int : ∫⁻ x, ‖g₀ x‖ₑ ∂ν ≠ ∞)
    (hgg : Tendsto (fun i => ∫⁻ x, ‖g i x - g₀ x‖ₑ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖c i x • g i x - c₀ x • g₀ x‖ₑ ∂ν)
      atTop (𝓝 0) := by
  refine tendsto_lintegral_zero_of_le_enorm_sub_mul_add hc hg₀ hcM hlim hg₀int hgg
    fun i => (hcM i).mono fun x hx => ?_
  calc
    ‖c i x • g i x - c₀ x • g₀ x‖ₑ
      = ‖(c i x - c₀ x) • g₀ x + c i x • (g i x - g₀ x)‖ₑ := by
          congr 1
          rw [smul_sub, sub_smul]
          abel
    _ ≤ ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ + M * ‖g i x - g₀ x‖ₑ := ?_
  refine (eNorm_add_le _ _).trans (add_le_add (eNorm_smul _ _).le ?_)
  rw [eNorm_smul]
  gcongr
  exact eNorm_le_coe.2 hx

/-- **Scalar multiples of a fixed function converge.** If the scalars `χ n x` converge to `χ₀ x`
almost everywhere and are eventually within a constant distance `C` of `χ₀ x` almost everywhere,
then `∫⁻ edist (χ n • u) (χ₀ • u)` tends to `0` for every `u` with `∫⁻ edist u 0 < ∞`, by
dominated convergence. The scalars act boundedly on any pseudometric space with zero. Neither the
scalars nor `u` need be measurable, in which case these integrals are lower integrals. In a
seminormed additive group, `edist a b = ‖a - b‖ₑ` (`eDist_eq_eNorm_sub`), so the integrals are
`∫⁻ ‖χ n • u - χ₀ • u‖ₑ`; if `χ n • u - χ₀ • u` is eventually a.e.-strongly measurable, then
`eLpNorm (χ n • u - χ₀ • u) 1 μ → 0` (by `eLpNorm_one_eq_lintegral_eNorm`). -/
theorem tendsto_lintegral_edist_smul_smul {𝕜 E ι : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜]
    [PseudoMetricSpace E] [Zero E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E]
    {l : Filter ι} [l.IsCountablyGenerated] {χ : ι → α → 𝕜} {χ₀ : α → 𝕜} {u : α → E} {C : ℝ}
    (hu : ∫⁻ x, edist (u x) 0 ∂μ ≠ ∞) (hχ : ∀ᶠ n in l, ∀ᵐ x ∂μ, dist (χ n x) (χ₀ x) ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) l (𝓝 (χ₀ x))) :
    Tendsto (fun n => ∫⁻ x, edist (χ n x • u x) (χ₀ x • u x) ∂μ) l (𝓝 0) := by
  -- `IsBoundedSMul` bounds the error at a point by the distance of the scalars.
  have hsmul (c c' : 𝕜) (y : E) :
      edist (c • y) (c' • y) ≤ ENNReal.ofReal (dist c c') * edist y 0 := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (dist_pair_smul c c' y)
  refine tendsto_lintegral_zero_of_dominated_convergence
    (fun x => ENNReal.ofReal C * edist (u x) 0)
    (hχ.mono fun n hn => hn.mono fun x hx => (hsmul _ _ _).trans (by gcongr)) ?_
    (hlim.mono fun x hx => ?_)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun n => hsmul _ _ _
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)) (Or.inr (edist_ne_top _ _))

/-- If bounded continuous linear maps `c i` converge almost everywhere to `c₀` and `g i → g₀` in
`L¹`, then the compositions `(c i).comp (g i)` converge to `c₀.comp g₀` in `L¹`. -/
theorem tendsto_lintegral_enorm_clm_comp_sub {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {ν : Measure α} {M : ℝ≥0}
    {c : ℕ → α → F →L[𝕜] G} {c₀ : α → F →L[𝕜] G} {g : ℕ → α → E →L[𝕜] F} {g₀ : α → E →L[𝕜] F}
    (hc : ∀ i, AEStronglyMeasurable (c i) ν)
    (hg₀ : AEStronglyMeasurable g₀ ν) (hcM : ∀ i, ∀ᵐ x ∂ν, ‖c i x‖₊ ≤ M)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i => c i x) atTop (𝓝 (c₀ x)))
    (hg₀int : ∫⁻ x, ‖g₀ x‖ₑ ∂ν ≠ ∞)
    (hgg : Tendsto (fun i => ∫⁻ x, ‖g i x - g₀ x‖ₑ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖(c i x).comp (g i x) - (c₀ x).comp (g₀ x)‖ₑ ∂ν) atTop (𝓝 0) := by
  refine tendsto_lintegral_zero_of_le_enorm_sub_mul_add hc hg₀ hcM hlim hg₀int hgg
    fun i => (hcM i).mono fun x hx => ?_
  have hsplit : (c i x).comp (g i x) - (c₀ x).comp (g₀ x) =
      (c i x - c₀ x).comp (g₀ x) + (c i x).comp (g i x - g₀ x) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [hsplit]
  refine (eNorm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opENorm_comp_le _ _) ?_)
  exact (ContinuousLinearMap.opENorm_comp_le _ _).trans
    (mul_le_mul_left (eNorm_le_coe.2 hx) _)

/-- A `K`-Lipschitz map preserves `L¹` convergence: if `f i → f₀` in `L¹`, then
`g ∘ f i → g ∘ f₀` in `L¹`, since `‖g (f i) - g f₀‖ₑ ≤ K ‖f i - f₀‖ₑ` pointwise. -/
theorem _root_.LipschitzWith.tendsto_lintegral_enorm_comp_sub {ι X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] {l : Filter ι} {ν : Measure α}
    {K : ℝ≥0} {g : X → Y} (hg : LipschitzWith K g) {f : ι → α → X} {f₀ : α → X}
    (hf : Tendsto (fun i => ∫⁻ x, ‖f i x - f₀ x‖ₑ ∂ν) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖g (f i x) - g (f₀ x)‖ₑ ∂ν) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.coe_ne_top) (a := K))
    (fun _ => zero_le) fun i => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_mono fun x => by
    simpa only [eDist_eq_eNorm_sub] using hg.edist_le_mul (f i x) (f₀ x)

/-- The reverse Fatou lemma for a sequence of almost everywhere measurable functions, from which
`limsup_lintegral_le'` deduces the case of a countably generated filter. -/
private theorem limsup_lintegral_nat_le' {f : ℕ → α → ℝ≥0∞} (g : α → ℝ≥0∞)
    (hf : ∀ n, AEMeasurable (f n) μ) (h_bound : ∀ n, f n ≤ᵐ[μ] g) (h_fin : ∫⁻ x, g x ∂μ ≠ ∞) :
    limsup (fun n ↦ ∫⁻ x, f n x ∂μ) atTop ≤ ∫⁻ x, limsup (fun n ↦ f n x) atTop ∂μ := by
  have hmk : ∀ᵐ x ∂μ, ∀ n, f n x = (hf n).mk _ x := ae_all_iff.2 fun n ↦ (hf n).ae_eq_mk
  calc limsup (fun n ↦ ∫⁻ x, f n x ∂μ) atTop
    _ = limsup (fun n ↦ ∫⁻ x, (hf n).mk _ x ∂μ) atTop := by
      simp_rw [fun n ↦ lintegral_congr_ae (hf n).ae_eq_mk]
    _ ≤ ∫⁻ x, limsup (fun n ↦ (hf n).mk _ x) atTop ∂μ :=
      limsup_lintegral_le g (fun n ↦ (hf n).measurable_mk)
        (fun n ↦ (hf n).ae_eq_mk.symm.trans_le (h_bound n)) h_fin
    _ = ∫⁻ x, limsup (fun n ↦ f n x) atTop ∂μ :=
      lintegral_congr_ae (hmk.mono fun x hx ↦ by simp only [hx])

/-- **The reverse Fatou lemma** for almost everywhere measurable functions, along a countably
generated filter `u`. The functions `f i` need only be dominated by the function `g` of finite
integral eventually along `u`. Mathlib's `limsup_lintegral_le` is for sequences of measurable
functions. -/
theorem limsup_lintegral_le' {ι : Type*} {u : Filter ι} [u.IsCountablyGenerated]
    {f : ι → α → ℝ≥0∞} (g : α → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ)
    (h_bound : ∀ᶠ i in u, f i ≤ᵐ[μ] g) (h_fin : ∫⁻ x, g x ∂μ ≠ ∞) :
    limsup (fun i ↦ ∫⁻ x, f i x ∂μ) u ≤ ∫⁻ x, limsup (fun i ↦ f i x) u ∂μ := by
  rcases u.eq_or_neBot with rfl | _
  · simp
  -- Choose a sequence along which the integrals converge to their limit superior, and drop its
  -- first `N` terms so that `g` dominates all functions of the sequence.
  obtain ⟨v, hv, hvu⟩ := exists_seq_tendsto_limsup (f := u) (u := fun i ↦ ∫⁻ x, f i x ∂μ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hvu.eventually h_bound)
  have hshift := tendsto_add_atTop_nat N
  calc limsup (fun i ↦ ∫⁻ x, f i x ∂μ) u
    _ = limsup (fun n ↦ ∫⁻ x, f (v (n + N)) x ∂μ) atTop := (hv.comp hshift).limsup_eq.symm
    _ ≤ ∫⁻ x, limsup (fun n ↦ f (v (n + N)) x) atTop ∂μ :=
      limsup_lintegral_nat_le' g (fun n ↦ hf (v (n + N))) (fun n ↦ hN _ (N.le_add_left n)) h_fin
    _ ≤ ∫⁻ x, limsup (fun i ↦ f i x) u ∂μ :=
      lintegral_mono fun x ↦ (hvu.comp hshift).limsup_comp_le_limsup (u := fun i ↦ f i x)

/-- The lower integral commutes with the infimum of a decreasing sequence with finite
initial integral, without measurability assumptions. -/
theorem _root_.MeasureTheory.lintegral_iInf_of_antitone {F : ℕ → α → ℝ≥0∞} (hF : Antitone F)
    (hfin : ∫⁻ x, F 0 x ∂μ ≠ ∞) :
    ∫⁻ x, ⨅ n, F n x ∂μ = ⨅ n, ∫⁻ x, F n x ∂μ := by
  refine le_antisymm (le_iInf_lintegral F) ?_
  choose g hg hle heq using fun n ↦ exists_measurable_le_lintegral_eq μ (F n)
  have hanti : Antitone (fun n ↦ ∫⁻ x, F n x ∂μ) := fun _ _ h ↦ lintegral_mono (hF h)
  rw [← (tendsto_atTop_iInf hanti).limsup_eq]
  simp_rw [heq]
  refine (limsup_lintegral_le (F 0) hg
    (fun n ↦ ae_of_all _ ((hle n).trans (hF (Nat.zero_le n)))) hfin).trans ?_
  refine lintegral_mono fun x ↦ ?_
  have hx : Antitone (fun n ↦ F n x) := fun _ _ h ↦ hF h x
  rw [← (tendsto_atTop_iInf hx).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦ hle n x)

/-- **The reverse Fatou lemma for positive parts.** If the almost everywhere measurable functions
`f i : α → EReal` are, eventually along a countably generated filter, bounded above by one function
whose positive part has finite integral, then the limit superior of the integrals of their positive
parts is at most the integral of the positive part of their limit superior. -/
theorem limsup_lintegral_toENNReal_le {ι : Type*} {u : Filter ι} [u.IsCountablyGenerated]
    {f : ι → α → EReal} {g : α → EReal} (hf : ∀ i, AEMeasurable (f i) μ)
    (hfg : ∀ᶠ i in u, f i ≤ᵐ[μ] g) (hg : ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞) :
    limsup (fun i ↦ ∫⁻ x, (f i x).toENNReal ∂μ) u ≤
      ∫⁻ x, (limsup (fun i ↦ f i x) u).toENNReal ∂μ := by
  rcases u.eq_or_neBot with rfl | _
  · simp
  refine (limsup_lintegral_le' (fun x ↦ (g x).toENNReal) (fun i ↦ (hf i).ereal_toENNReal)
    (hfg.mono fun _ hi ↦ hi.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx) hg).trans_eq
    (lintegral_congr fun x ↦ ?_)
  exact (Monotone.map_limsup_of_continuousAt (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h) _
    EReal.continuous_toENNReal.continuousAt).symm

/-- **Fatou's lemma for positive parts.** For almost everywhere measurable functions
`f i : α → EReal` and a countably generated filter, the integral of the positive part of their limit
inferior is at most the limit inferior of the integrals of their positive parts. -/
theorem lintegral_toENNReal_liminf_le {ι : Type*} {u : Filter ι} [u.IsCountablyGenerated]
    {f : ι → α → EReal} (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ x, (liminf (fun i ↦ f i x) u).toENNReal ∂μ ≤
      liminf (fun i ↦ ∫⁻ x, (f i x).toENNReal ∂μ) u := by
  rcases u.eq_or_neBot with rfl | _
  · simp
  refine (lintegral_congr fun x ↦ ?_).trans_le
    (lintegral_liminf_le' fun i ↦ (hf i).ereal_toENNReal)
  exact Monotone.map_liminf_of_continuousAt (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h) _
    EReal.continuous_toENNReal.continuousAt

/-- **The reverse Fatou lemma for integrals over sets.** Let the sets `s n` be measurable and
contained in a set `t` over which `f` is almost everywhere measurable with finite integral. Then
the limit superior of the integrals of `f` over `s n` is at most the integral of `f` over
`limsup s n`, the set of points that lie in `s n` for infinitely many `n`. -/
theorem limsup_setLIntegral_le {f : α → ℝ≥0∞} {s : ℕ → Set α} {t : Set α}
    (hf : AEMeasurable f (μ.restrict t)) (hs : ∀ n, MeasurableSet (s n)) (hst : ∀ n, s n ⊆ t)
    (ht : ∫⁻ x in t, f x ∂μ ≠ ∞) :
    limsup (fun n ↦ ∫⁻ x in s n, f x ∂μ) atTop ≤ ∫⁻ x in limsup s atTop, f x ∂μ := by
  -- Replace `f` by a measurable function equal to it almost everywhere on `t`.
  have hlim : limsup s atTop ⊆ t := fun x hx ↦
    (mem_limsup_iff_frequently_mem.1 hx).exists.elim fun n hn ↦ hst n hn
  have hmk {u : Set α} (hu : u ⊆ t) : ∫⁻ x in u, f x ∂μ = ∫⁻ x in u, hf.mk f x ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hu hf.ae_eq_mk)
  rw [hmk subset_rfl] at ht
  simp_rw [hmk (hst _), hmk hlim, ← lintegral_indicator (hs _)]
  refine (limsup_lintegral_le (t.indicator (hf.mk f))
    (fun n ↦ hf.measurable_mk.indicator (hs n))
    (fun n ↦ ae_of_all _ (Set.indicator_le_indicator_of_subset (hst n) fun _ ↦ zero_le))
    (ne_top_of_le_ne_top ht (lintegral_indicator_le _ t))).trans
    ((lintegral_mono fun x ↦ ?_).trans (lintegral_indicator_le _ _))
  -- Pointwise, the limit superior of the indicators is at most the indicator of `limsup s n`.
  by_cases hx : ∃ᶠ n in atTop, x ∈ s n
  · rw [Set.indicator_of_mem (mem_limsup_iff_frequently_mem.2 hx)]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
      Set.indicator_le_self (s n) _ x)
  · rw [not_frequently] at hx
    rw [limsup_congr (hx.mono fun n hn ↦ Set.indicator_of_notMem hn _)]
    simp

/-- **The reverse Fatou lemma for a convergent weight and a power**: let the products
`w j * d j ^ m` be measurable and dominated by a function of finite integral. If almost everywhere
the weights `w j x` converge to `w₀ x < ∞`, and `d j x` is eventually at most `L` for every
`L > ρ x`, then the limit superior of `∫⁻ w j * d j ^ m` is at most `∫⁻ w₀ * ρ ^ m`. No
measurability of `ρ` is assumed. -/
theorem limsup_lintegral_mul_pow_le {w d : ℕ → α → ℝ≥0∞} {w₀ g : α → ℝ≥0∞} {ρ : α → ℝ≥0} {m : ℕ}
    (h_meas : ∀ j, Measurable fun x ↦ w j x * d j x ^ m)
    (h_bound : ∀ j, (fun x ↦ w j x * d j x ^ m) ≤ᵐ[μ] g) (h_fin : ∫⁻ x, g x ∂μ ≠ ∞)
    (hw₀ : ∀ᵐ x ∂μ, w₀ x ≠ ∞) (hw : ∀ᵐ x ∂μ, Tendsto (fun j ↦ w j x) atTop (𝓝 (w₀ x)))
    (hd : ∀ᵐ x ∂μ, ∀ L : ℝ≥0, ρ x < L → ∀ᶠ j in atTop, d j x ≤ L) :
    limsup (fun j ↦ ∫⁻ x, w j x * d j x ^ m ∂μ) atTop ≤ ∫⁻ x, w₀ x * (ρ x : ℝ≥0∞) ^ m ∂μ := by
  refine (limsup_lintegral_le g h_meas h_bound h_fin).trans (lintegral_mono_ae ?_)
  filter_upwards [hw₀, hw, hd] with x hx₀ hwx hdx
  -- Bound `d j x` by `L > ρ x`, and let `L → ρ x`.
  have hlim : Tendsto (fun L : ℝ≥0 ↦ w₀ x * (L : ℝ≥0∞) ^ m) (𝓝[>] ρ x)
      (𝓝 (w₀ x * (ρ x : ℝ≥0∞) ^ m)) :=
    (ENNReal.Tendsto.const_mul (((ENNReal.continuous_pow m).comp
      ENNReal.continuous_coe).tendsto (ρ x)) (Or.inr hx₀)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  refine (limsup_le_limsup ?_).trans_eq
    (ENNReal.Tendsto.mul_const hwx (Or.inr (by simp : (L : ℝ≥0∞) ^ m ≠ ∞))).limsup_eq
  filter_upwards [hdx L hL] with j hj
  gcongr

/-- **Dominated convergence to the pointwise `limsup`**, requiring only almost-everywhere
convergence to *some* limit rather than a globally named limit function. -/
theorem tendsto_lintegral_filter_limsup_of_dominated_convergence {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℝ≥0∞} (bound : α → ℝ≥0∞)
    (hF_meas : ∀ᶠ j in l, AEMeasurable (F j) μ)
    (h_bound : ∀ᶠ j in l, ∀ᵐ x ∂μ, F j x ≤ bound x)
    (h_fin : ∫⁻ x, bound x ∂μ ≠ ∞)
    (h_lim : ∀ᵐ x ∂μ, ∃ c, Tendsto (fun j ↦ F j x) l (𝓝 c)) :
    Tendsto (fun j ↦ ∫⁻ x, F j x ∂μ) l (𝓝 (∫⁻ x, limsup (fun j ↦ F j x) l ∂μ)) := by
  rcases eq_or_neBot l with rfl | _
  · exact tendsto_bot
  · refine tendsto_lintegral_filter_of_dominated_convergence' bound hF_meas h_bound h_fin ?_
    exact h_lim.mono fun _ ⟨_, hc⟩ ↦ hc.limsup_eq ▸ hc

/-- **Dominated convergence for squared norms.** Let `∫⁻ ‖φ‖² < ∞`. Suppose that, eventually in
`k`, `‖u k‖ ≤ φ` almost everywhere, and that `u k → 0` almost everywhere. Then `∫⁻ ‖u k‖² → 0`.
Neither `φ` nor the functions `u k` need be measurable. -/
theorem tendsto_lintegral_eNorm_sq_of_dominated_convergence {H κ : Type*}
    [SeminormedAddCommGroup H] {l : Filter κ} [l.IsCountablyGenerated] {u : κ → α → H} {φ : α → ℝ}
    (hφ : ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ ≠ ∞) (h_le : ∀ᶠ k in l, ∀ᵐ x ∂μ, ‖u k x‖ ≤ φ x)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (u · x) l (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x, ‖u k x‖ₑ ^ 2 ∂μ) l (𝓝 0) := by
  refine tendsto_lintegral_zero_of_dominated_convergence (fun x ↦ ‖φ x‖ₑ ^ 2)
    (h_le.mono fun k hk ↦ hk.mono fun x hx ↦ ?_) hφ (h_lim.mono fun x hx ↦ ?_)
  · gcongr
    exact eNorm_le_iff_norm_le.2 (hx.trans (Real.le_norm_self _))
  · simpa [Function.comp_def] using ((ENNReal.continuous_pow 2).tendsto _).comp hx.eNorm

/-- **Mean square continuity of cutoffs in the level.** Let `∫⁻ ‖h‖² < ∞` and let the levels `u i`
converge to `u₀`. If `t` almost never takes the value `u₀`, then the difference of `h` cut off
outside `{t ≤ u i}` and of `h` cut off outside `{t ≤ u₀}` tends to zero in mean square. Neither `h`
nor `t` need be measurable. -/
theorem tendsto_lintegral_eNorm_sq_ite_le_sub {H κ γ : Type*} [SeminormedAddCommGroup H]
    [LinearOrder γ] [TopologicalSpace γ] [OrderClosedTopology γ] {l : Filter κ} {t : α → γ}
    {h : α → H} {u : κ → γ} {u₀ : γ} [(𝓝 u₀).IsCountablyGenerated]
    (hh : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ ≠ ∞) (ht : ∀ᵐ x ∂μ, t x ≠ u₀) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i ↦ ∫⁻ x, ‖(if t x ≤ u i then h x else 0) - if t x ≤ u₀ then h x else 0‖ₑ ^ 2 ∂μ)
      l (𝓝 0) := by
  refine Tendsto.comp (g := fun v ↦ ∫⁻ x, ‖(if t x ≤ v then h x else 0) -
    if t x ≤ u₀ then h x else 0‖ₑ ^ 2 ∂μ) ?_ hu
  refine tendsto_lintegral_eNorm_sq_of_dominated_convergence (φ := fun x ↦ ‖h x‖)
    (by simpa using hh) (.of_forall fun v ↦ .of_forall fun x ↦ ?_)
    (ht.mono fun x hx ↦ tendsto_const_nhds.congr' ?_)
  · split_ifs <;> simp
  -- for a level `v` close to `u₀`, both cutoffs keep `h x` or both remove it
  · rcases hx.lt_or_gt with hx | hx
    · filter_upwards [Ioi_mem_nhds hx] with v hv
      simp [(Set.mem_Ioi.1 hv).le, hx.le]
    · filter_upwards [Iio_mem_nhds hx] with v hv
      simp [(Set.mem_Iio.1 hv).not_ge, hx.not_ge]

end TauCeti
