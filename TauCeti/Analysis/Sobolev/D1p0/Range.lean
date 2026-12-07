/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.W1p
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# The range of the Sobolev embedding of `D^{1,p}_0(E)`

On the whole space `E`, of dimension `n`, take `1 ≤ p` and the Sobolev conjugate
`1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`. The Sobolev embedding `TauCeti.D1p0.sobolevEmbeddingL` sends
`D^{1,p}_0(E)` injectively into `L^{p⋆}(E)`, and each element is the weak gradient of its image.
This file proves the converse: the image is exactly

`{u ∈ L^{p⋆}(E) : ∇u ∈ Lᵖ(E)}`,

the functions in `L^{p⋆}` whose weak gradient is an `Lᵖ` field. Equivalently, `D^{1,p}_0(E)`, the
closure of the gradients of test functions, consists of the `Lᵖ` gradient fields of `L^{p⋆}`
functions. For `n = 4`, `p = 2`, `p⋆ = 4` this identifies the homogeneous Sobolev space
`\dot H^1(ℝ⁴) = {u ∈ L⁴ : ∇u ∈ L²}` with `D^{1,2}_0(ℝ⁴)`, the completion of the test functions
for the norm `‖∇u‖₂`; so `\dot H^1(ℝ⁴)` inherits its Hilbert space structure, and the test
functions are dense in it.

## The argument

Given `u ∈ L^{p⋆}` with `∇u ∈ Lᵖ`, cut it off by `χ_R(x) = χ(x / R)`, with `χ` equal to one on the
unit ball and zero off the ball of radius `2`. The truncation `χ_R u` is compactly supported, so it
lies in `W^{1,p}(E)`, whose elements are already known to come from `D^{1,p}_0(E)`
(`TauCeti.W1p.exists_sobolevEmbeddingL_ae_eq_top`). Its gradient is `χ_R ∇u + u ∇χ_R`. The first
term converges to `∇u` by dominated convergence. The second is the critical one: `∇χ_R` has size
`1 / R` on the shell `R ≤ |x| ≤ 2R`, of measure `≍ Rⁿ`, so Hölder's inequality with
`1/p = 1/p⋆ + 1/n` gives the scale-invariant bound

`‖u ∇χ_R‖_p ≲ ‖u‖_{L^{p⋆}(|x| ≥ R)} → 0`

(`TauCeti.eLpNorm_smul_gradient_le_mul_eLpNorm_restrict_compl_ball`). Hence `∇u` is an `Lᵖ` limit
of elements of the closed space `D^{1,p}_0(E)`. The image of that limit under the Sobolev
embedding has the same weak gradient as `u`, so the two differ by a constant, and the only
constant in `L^{p⋆}` of the infinite measure is zero.

For `1 < p < ∞` and Lebesgue measure, that `Lᵖ` weak gradients lie in `D^{1,p}_0(E)` also follows
from the Leray projection (`TauCeti.HasWeakFDerivOn.lerayProjectionLp_eq_zero` and
`TauCeti.ker_lerayProjectionLp_le_comap_d1p0Submodule`), through the Calderón–Zygmund theorem. The
cutoff argument here is elementary, and covers `p = 1` and every additive Haar measure.

## Main results

* `TauCeti.eLpNorm_smul_gradient_le_mul_eLpNorm_restrict_compl_ball`: the bound
  `‖u ∇χ‖_p ≤ 2K |B₁|^{1/n} ‖u‖_{L^{p⋆}(|x| ≥ r)}` for a function `χ` whose derivative has norm
  at most `K / r` and vanishes off the shell `r ≤ |x| ≤ 2r`.
* `TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_smul`: the truncation `χ u` of such a `u` by a
  smooth compactly supported `χ` is the image of an element of `D^{1,p}_0(E)` recording the
  gradient `χ ∇u + u ∇χ`.
* `TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_hasWeakFDerivOn`: a function in `L^{p⋆}(E)` with
  a weak gradient in `Lᵖ(E)` is the image of an element of `D^{1,p}_0(E)` recording that gradient.
* `TauCeti.D1p0.mem_range_sobolevEmbeddingL_iff`: the range of the Sobolev embedding is the set of
  `L^{p⋆}` functions with an `Lᵖ` weak gradient.
* `TauCeti.mem_d1p0Submodule_top_iff`: an `Lᵖ` field lies in `D^{1,p}_0(E)` exactly when it is the
  weak gradient of an `L^{p⋆}` function.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Sections 8.2 and 8.3, for the space `D¹(ℝⁿ)` of functions vanishing at infinity with
  square-integrable gradient, approximated by cutting off and mollifying.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p pstar : ℝ≥0∞}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise, `f ∇χ` is dominated by `(K / r) f` on the shell `r ≤ ‖x‖ ≤ 2r` and vanishes off it,
when the derivative of `χ` has norm at most `K / r` and vanishes off that shell. -/
private theorem norm_smul_gradient_le_indicator {f χ : E → ℝ} {r K : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hin : ∀ x, ‖x‖ < r → fderiv ℝ χ x = 0) (hout : ∀ x, 2 * r < ‖x‖ → fderiv ℝ χ x = 0)
    (hbound : ∀ x, ‖fderiv ℝ χ x‖ ≤ K / r) (x : E) :
    ‖f x • ∇ χ x‖ ≤ ‖((K / r) • (closedBall 0 (2 * r) \ ball 0 r).indicator f) x‖ := by
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_gradient_eq_norm_fderiv,
    Real.norm_of_nonneg (div_nonneg hK hr.le)]
  by_cases hx : x ∈ closedBall 0 (2 * r) \ ball 0 r
  · rw [indicator_of_mem hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  · have hzero : fderiv ℝ χ x = 0 := by
      simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and, not_lt] at hx
      by_cases h : ‖x‖ < r
      · exact hin x h
      · exact hout x (lt_of_not_ge fun h' => hx h' (not_lt.1 h))
    rw [hzero, norm_zero, mul_zero]
    positivity

/-- **The cutoff error at the critical exponent.** Let `1/p⋆ + 1/n = 1/p`, where
`n` is the dimension of `E`, and let `χ` be a function whose derivative has norm at most `K / r`
and vanishes where `‖x‖ < r` and where `2 r < ‖x‖`. Then for every almost everywhere strongly
measurable `f`, `‖f ∇χ‖_p ≤ 2K |B₁|^{1/n} ‖f‖_{L^{p⋆}(‖x‖ ≥ r)}`, where `|B₁|` is the measure of
the unit ball. The constant does not depend on the scale `r`. -/
theorem eLpNorm_smul_gradient_le_mul_eLpNorm_restrict_compl_ball
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {f : E → ℝ}
    (hf : AEStronglyMeasurable f mu) {χ : E → ℝ} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hin : ∀ x, ‖x‖ < r → fderiv ℝ χ x = 0) (hout : ∀ x, 2 * r < ‖x‖ → fderiv ℝ χ x = 0)
    (hbound : ∀ x, ‖fderiv ℝ χ x‖ ≤ K / r) :
    eLpNorm (fun x => f x • ∇ χ x) p mu ≤
      ENNReal.ofReal (2 * K) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ *
        eLpNorm f pstar (mu.restrict (ball 0 r)ᶜ) := by
  have hm : AEStronglyMeasurable (fun x => f x • ∇ χ x) mu :=
    hf.smul (measurable_gradient χ).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hm]
    exact zero_le
  have hn0 : finrank ℝ E ≠ 0 := ne_zero_of_inv_add_inv_eq_inv hp0 hexp
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hppstar : p ≤ pstar := by
    rw [← ENNReal.inv_le_inv, ← hexp]
    exact le_self_add
  -- The exponent of Hölder's inequality on the shell is `1/p - 1/p⋆ = 1/n`.
  have hexpR : 1 / p.toReal - 1 / pstar.toReal = (finrank ℝ E : ℝ)⁻¹ := by
    rw [one_div, one_div, ← toReal_inv_add_inv_eq_inv hp0 hexp]
    ring
  set S : Set E := closedBall 0 (2 * r) \ ball 0 r
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
  have hshell : mu S ≤ ENNReal.ofReal ((2 * r) ^ finrank ℝ E) * mu (ball 0 1) := by
    rw [← Measure.addHaar_closedBall mu (0 : E) (by positivity)]
    exact measure_mono sdiff_subset
  calc eLpNorm (fun x => f x • ∇ χ x) p mu
      ≤ eLpNorm ((K / r) • S.indicator f) p mu :=
        eLpNorm_mono hm (norm_smul_gradient_le_indicator hK hr hin hout hbound)
    _ = ENNReal.ofReal (K / r) * eLpNorm f p (mu.restrict S) := by
        rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
          Real.eNorm_of_nonneg (by positivity)]
    _ ≤ ENNReal.ofReal (K / r) *
          (eLpNorm f pstar (mu.restrict S) * (mu S) ^ (finrank ℝ E : ℝ)⁻¹) := by
        gcongr
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hppstar (hf.restrict (s := S))
        rwa [hexpR, Measure.restrict_apply_univ] at h
    _ ≤ ENNReal.ofReal (K / r) * (eLpNorm f pstar (mu.restrict (ball 0 r)ᶜ) *
          (ENNReal.ofReal (2 * r) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹)) := by
        gcongr
        · exact sdiff_subset_compl _ _
        · calc mu S ^ (finrank ℝ E : ℝ)⁻¹
              ≤ (ENNReal.ofReal ((2 * r) ^ finrank ℝ E) * mu (ball 0 1)) ^
                  (finrank ℝ E : ℝ)⁻¹ := by gcongr
            _ = ENNReal.ofReal (2 * r) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  mul_inv_cancel₀ hn.ne', Real.rpow_one]
    _ = ENNReal.ofReal (2 * K) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ *
          eLpNorm f pstar (mu.restrict (ball 0 r)ᶜ) := by
        have h2K : ENNReal.ofReal (K / r) * ENNReal.ofReal (2 * r) = ENNReal.ofReal (2 * K) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [← h2K]
        ring

variable [Fact (1 ≤ p)]

/-- **Smooth truncations come from `D^{1,p}_0(E)`.** On the whole space, for `1 ≤ p` and the
Sobolev conjugate `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`, let `f ∈ L^{p⋆}(E)` have weak gradient
`g ∈ Lᵖ(E)`, and let `χ` be smooth with compact support. Then `χ f` is the image under the Sobolev
embedding of an element of `D^{1,p}_0(E)` whose recorded gradient is `χ g + f ∇χ`. -/
theorem D1p0.exists_sobolevEmbeddingL_ae_eq_smul (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {f : E → ℝ} {g : E → E}
    (hf : MemLp f pstar mu) (hg : MemLp g p mu)
    (hfg : HasWeakFDerivOn mu ⊤ f fun x => innerSL ℝ (g x)) {χ : E → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ∃ v : D1p0 mu ⊤ p, (D1p0.sobolevEmbeddingL hexp v : E → ℝ) =ᵐ[mu] (fun x => χ x • f x) ∧
      (v : Lp E p (mu.restrict ⊤)) =ᵐ[mu] fun x => χ x • g x + f x • ∇ χ x := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hrestr : mu.restrict ((⊤ : Opens E) : Set E) = mu := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hp : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hppstar : p ≤ pstar := by
    rw [← ENNReal.inv_le_inv, ← hexp]
    exact le_self_add
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨C', hC'⟩ := (hχ.continuous_gradient (by simp)).bounded_above_of_compact_support
    hχc.gradient
  have hsupp : mu (tsupport χ) ≠ ∞ := hχc.isCompact.measure_lt_top.ne
  -- Both `χ f` and `f ∇χ` are in `L^{p⋆}` and vanish off the compact support of `χ`, so they
  -- are in `Lᵖ`.
  have hF : MemLp (fun x => χ x • f x) pstar mu :=
    hf.of_le_mul (c := C) (hχ.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_smul]; gcongr; exact hC x)
  have hD : MemLp (fun x => f x • ∇ χ x) pstar mu :=
    hf.of_le_mul (c := C')
      (hf.aestronglyMeasurable.smul (measurable_gradient χ).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_smul, mul_comm]; gcongr; exact hC' x)
  have hG : MemLp (fun x => χ x • g x) p mu :=
    hg.of_le_mul (c := C) (hχ.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_smul]; gcongr; exact hC x)
  replace hF := hF.mono_exponent_of_measure_support_ne_top
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hsupp hppstar
  replace hD := hD.mono_exponent_of_measure_support_ne_top
    (fun x hx => by simp [gradient_of_notMem_tsupport hx]) hsupp hppstar
  obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    (hF.restrict _) ((hG.add hD).restrict _) (hfg.contDiff_smul_gradient hχ)
  refine ⟨W1p0.toD1p0L ⟨w, W1p.mem_w1p0Submodule_top hp w⟩, ?_, ?_⟩
  · refine ((W1p0.sobolevEmbeddingL_toD1p0L_ae_eq hpstar hexp _).trans hwv).filter_mono ?_
    exact ae_mono hrestr.ge
  · rw [W1p0.coe_toD1p0L_apply]
    exact hwg.filter_mono (ae_mono hrestr.ge)

/-- The recorded gradients `χₙ g + f ∇χₙ` of the truncations of `f` by cutoffs `χₙ` at the scales
`n + 1` converge to `g` in `Lᵖ`: the term `χₙ g` by dominated convergence, and the critical term
`f ∇χₙ` by `TauCeti.eLpNorm_smul_gradient_le_mul_eLpNorm_restrict_compl_ball`. -/
private theorem tendsto_eLpNorm_smul_add_smul_gradient_sub (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {f : E → ℝ} {g : E → E}
    (hf : MemLp f pstar mu) (hg : MemLp g p mu) {χ : ℕ → E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hχc : ∀ n, Continuous (χ n)) (hχ01 : ∀ n x, χ n x ∈ Icc 0 1)
    (hχ1 : ∀ (n : ℕ) x, ‖x‖ ≤ n + 1 → χ n x = 1)
    (hin : ∀ (n : ℕ) x, ‖x‖ < n + 1 → fderiv ℝ (χ n) x = 0)
    (hout : ∀ (n : ℕ) x, 2 * (n + 1) < ‖x‖ → fderiv ℝ (χ n) x = 0)
    (hd : ∀ (n : ℕ) x, ‖fderiv ℝ (χ n) x‖ ≤ K / (n + 1)) :
    Tendsto (fun n => eLpNorm (fun x => χ n x • g x + f x • ∇ (χ n) x - g x) p mu) atTop
      (𝓝 0) := by
  have hp : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hχabs (n : ℕ) (x : E) : ‖χ n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ01 n x).1]
    exact (hχ01 n x).2
  have hχlim (x : E) : ∀ᶠ n : ℕ in atTop, χ n x = 1 :=
    (eventually_ge_atTop ⌈‖x‖⌉₊).mono fun n hn => hχ1 n x <|
      (Nat.le_ceil _).trans ((Nat.cast_le.2 hn).trans (le_add_of_nonneg_right zero_le_one))
  have hcut : Tendsto (fun n : ℕ => eLpNorm ((fun x => χ n x • g x) - g) p mu) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_of_ae_tendsto hp (Eventually.of_forall fun n =>
        (hχc n).aestronglyMeasurable.smul hg.aestronglyMeasurable) hg (C := 2)
      (Eventually.of_forall fun n => ae_of_all _ fun x => by
        rw [← ofReal_norm, ← ofReal_norm, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        rw [norm_smul]
        nlinarith [hχabs n x, norm_nonneg (g x)])
      (ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((hχlim x).mono fun n hn => by simp only [hn, one_smul]))
  have hconst : ENNReal.ofReal (2 * K) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
  have herr : Tendsto (fun n : ℕ => eLpNorm (fun x => f x • ∇ (χ n) x) p mu) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul ((tendsto_eLpNorm_restrict_compl_ball hpstar hf
      (0 : E)).comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      (Or.inr hconst)
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => eLpNorm_smul_gradient_le_mul_eLpNorm_restrict_compl_ball hexp
        hf.aestronglyMeasurable (by positivity) hK (hin n) (hout n) (hd n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hcut.add herr) (fun _ => zero_le) fun n => ?_
  -- The difference splits as `(χₙ g - g) + f ∇χₙ`.
  have hsplit : (fun x => χ n x • g x + f x • ∇ (χ n) x - g x) =
      ((fun x => χ n x • g x) - g) + fun x => f x • ∇ (χ n) x := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [hsplit]
  exact eLpNorm_add_le Fact.out

/-- **Functions in `L^{p⋆}` with `Lᵖ` weak gradient come from `D^{1,p}_0(E)`.** On the whole space,
for `1 ≤ p` and the Sobolev conjugate `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`, a function `f ∈ L^{p⋆}(E)`
whose weak gradient `g` lies in `Lᵖ(E)` is the image under the Sobolev embedding of an element of
`D^{1,p}_0(E)` whose recorded gradient is `g`. -/
theorem D1p0.exists_sobolevEmbeddingL_ae_eq_of_hasWeakFDerivOn (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {f : E → ℝ} {g : E → E}
    (hf : MemLp f pstar mu) (hg : MemLp g p mu)
    (hfg : HasWeakFDerivOn mu ⊤ f fun x => innerSL ℝ (g x)) :
    ∃ u : D1p0 mu ⊤ p, (D1p0.sobolevEmbeddingL hexp u : E → ℝ) =ᵐ[mu] f ∧
      (u : Lp E p (mu.restrict ⊤)) =ᵐ[mu] g := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hrestr : mu.restrict ((⊤ : Opens E) : Set E) = mu := by
    rw [Opens.coe_top, Measure.restrict_univ]
  -- The cutoffs `χₙ`, equal to one on the ball of radius `n + 1` and to zero off twice that ball,
  -- truncate `f` to the images of elements `vₙ` of `D^{1,p}_0(E)`.
  choose χ hχs hχ01 hχ1 hχ0 hχin hχout hχd using fun n : ℕ =>
    exists_contDiff_cutoff_comp_continuousLinearMap (ContinuousLinearMap.id ℝ E)
      (r := (n : ℝ) + 1) (by positivity)
  simp only [ContinuousLinearMap.id_apply] at hχ1 hχ0 hχin hχout
  have hχc (n : ℕ) : HasCompactSupport (χ n) := HasCompactSupport.intro
    (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) fun x hx =>
      hχ0 n x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)
  choose v _ hvg using fun n => D1p0.exists_sobolevEmbeddingL_ae_eq_smul hpstar hexp hf hg hfg
    (hχs n) (hχc n)
  -- The recorded gradients of the `vₙ` converge to `g`, so `g` lies in the closed space
  -- `D^{1,p}_0(E)`.
  have hg' : MemLp g p (mu.restrict ((⊤ : Opens E) : Set E)) := hg.restrict _
  have hvlim : Tendsto (fun n => (v n : Lp E p (mu.restrict ((⊤ : Opens E) : Set E)))) atTop
      (𝓝 (hg'.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_smul_add_smul_gradient_sub hpstar hexp hf hg (by positivity)
      (fun n => (hχs n).continuous) hχ01 hχ1 hχin hχout hχd).congr fun n => ?_
    have hae : (fun x => χ n x • g x + f x • ∇ (χ n) x - g x)
        =ᵐ[mu.restrict ((⊤ : Opens E) : Set E)]
        ⇑(v n : Lp E p (mu.restrict ((⊤ : Opens E) : Set E))) - ⇑(hg'.toLp g) := by
      filter_upwards [(hvg n).filter_mono (ae_mono Measure.restrict_le_self), hg'.coeFn_toLp]
        with x hx₁ hx₂
      simp only [Pi.sub_apply, hx₁, hx₂]
    rw [← eLpNorm_congr_ae hae, hrestr]
  have hmem : hg'.toLp g ∈ d1p0Submodule mu ⊤ p :=
    (d1p0Submodule mu ⊤ p).isClosed.mem_of_tendsto hvlim
      (Eventually.of_forall fun n => (v n).property)
  set u : D1p0 mu ⊤ p := ⟨hg'.toLp g, hmem⟩
  refine ⟨u, ?_, hg'.coeFn_toLp.filter_mono (ae_mono hrestr.ge)⟩
  -- The image of `u` and `f` have the same weak gradient `g`, so they differ by a constant, which
  -- vanishes since it lies in `L^{p⋆}` for the infinite measure `mu`.
  have hdiff := ((D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u).congr_ae_deriv
    (hg'.coeFn_toLp.mono fun x hx => congrArg (innerSL ℝ) hx)).sub hfg
  rw [sub_self] at hdiff
  obtain ⟨c, hc⟩ := hdiff.exists_ae_eq_const (by simpa using isPreconnected_univ)
  have hcm : MemLp (fun _ : E => c) pstar mu :=
    (((Lp.memLp _).sub (hf.restrict _)).ae_eq hc).mono_measure hrestr.ge
  have _ : Nontrivial E := nontrivial_of_inv_add_inv_eq_inv
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hexp
  obtain rfl : c = 0 := ((memLp_const_iff (zero_lt_one.trans_le
    (one_le_of_inv_add_eq_inv hexp)).ne' hpstar).1 hcm).resolve_right
      (by simp [measure_univ_of_isAddLeftInvariant mu])
  filter_upwards [hc.filter_mono (ae_mono hrestr.ge)] with x hx
  exact sub_eq_zero.1 hx

/-- **The range of the Sobolev embedding of `D^{1,p}_0(E)`.** On the whole space, for `1 ≤ p`
and the Sobolev conjugate `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`, a function in `L^{p⋆}(E)` lies in the
range of the Sobolev embedding exactly when its weak gradient exists and lies in `Lᵖ(E)`. -/
theorem D1p0.mem_range_sobolevEmbeddingL_iff (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (f : Lp ℝ pstar (mu.restrict ((⊤ : Opens E) : Set E))) :
    f ∈ Set.range (D1p0.sobolevEmbeddingL (mu := mu) (Omega := ⊤) hexp) ↔
      ∃ g : E → E, MemLp g p mu ∧ HasWeakFDerivOn mu ⊤ f fun x => innerSL ℝ (g x) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hrestr : mu.restrict ((⊤ : Opens E) : Set E) = mu := by
    rw [Opens.coe_top, Measure.restrict_univ]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_,
      (Lp.memLp (u : Lp E p (mu.restrict ((⊤ : Opens E) : Set E)))).mono_measure hrestr.ge,
      D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u⟩
  · rintro ⟨g, hg, hfg⟩
    obtain ⟨u, hu, -⟩ := D1p0.exists_sobolevEmbeddingL_ae_eq_of_hasWeakFDerivOn hpstar hexp
      ((Lp.memLp f).mono_measure hrestr.ge) hg hfg
    exact ⟨u, Lp.ext (hu.filter_mono (ae_mono Measure.restrict_le_self))⟩

/-- **`D^{1,p}_0(E)` consists of the `Lᵖ` weak gradients of `L^{p⋆}` functions.** On the whole
space, for `1 ≤ p` and the Sobolev conjugate `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`, an `Lᵖ` vector field
lies in the closure of the gradients of test functions exactly when it is the weak gradient of a
function in `L^{p⋆}(E)`. -/
theorem mem_d1p0Submodule_top_iff (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (g : Lp E p (mu.restrict ((⊤ : Opens E) : Set E))) :
    g ∈ d1p0Submodule mu ⊤ p ↔
      ∃ f : E → ℝ, MemLp f pstar mu ∧ HasWeakFDerivOn mu ⊤ f fun x => innerSL ℝ (g x) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hrestr : mu.restrict ((⊤ : Opens E) : Set E) = mu := by
    rw [Opens.coe_top, Measure.restrict_univ]
  constructor
  · intro hg
    exact ⟨_, (Lp.memLp (D1p0.sobolevEmbeddingL hexp ⟨g, hg⟩)).mono_measure hrestr.ge,
      D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp ⟨g, hg⟩⟩
  · rintro ⟨f, hf, hfg⟩
    obtain ⟨u, -, hu⟩ := D1p0.exists_sobolevEmbeddingL_ae_eq_of_hasWeakFDerivOn hpstar hexp hf
      ((Lp.memLp g).mono_measure hrestr.ge) hfg
    have hug : (u : Lp E p (mu.restrict ((⊤ : Opens E) : Set E))) = g :=
      Lp.ext (hu.filter_mono (ae_mono Measure.restrict_le_self))
    exact hug ▸ u.property

end TauCeti
