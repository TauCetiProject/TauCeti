/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Fourier.FourierType.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Prod
import TauCeti.Analysis.Normed.Lp.WithLp
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange

/-!
# Fourier type in different dimensions

Let `X` be a complex Banach space. A *Fourier bound* `A` for `X` on a finite-dimensional real inner
product space `V` at the exponents `(p, q)` (`TauCeti.FourierBound X V p q A`) bounds the
`X`-valued Fourier integral from `Lᵖ(V; X)` to `L^q(V; X)`. This file compares Fourier bounds on
spaces of different dimensions.

* A Fourier bound only depends on `V` up to linear isometry
  (`TauCeti.fourierBound_congr_linearIsometryEquiv`), hence only on the dimension of `V`
  (`TauCeti.fourierBound_congr_of_finrank_eq`): the Fourier integral commutes with isometries.
* **Products.** For `p ≤ q < ∞`, Fourier bounds `A` on `V` and `B` on `W` give the Fourier bound
  `A B` on the Euclidean product `V × W` (`TauCeti.FourierBound.withLp_prod`). On the product the
  Fourier integral is the partial transform in the second variable followed by the partial
  transform in the first. The bound for `W` controls each section `x ↦ ‖𝓕_W f (x, ·)‖_q`, the bound
  for `V` then controls `‖𝓕 f (·, η)‖_q` for almost every frequency `η`, and the two estimates are
  joined by Minkowski's inequality `‖‖·‖_{Lᵖ_x}‖_{L^q_η} ≤ ‖‖·‖_{L^q_η}‖_{Lᵖ_x}` for mixed norms.
* **Factors.** Conversely, a Fourier bound on `W × V` descends to `V`. Tensoring `f : V → X` with a
  scalar test function `g` on `W` multiplies both sides of the Fourier estimate by norms of `g`
  (`TauCeti.FourierBound.eLpNorm_fourier_mul_le_of_withLp_prod`), so the bound on `V` loses the
  factor `‖g‖_p / ‖𝓕 g‖_q` (`TauCeti.FourierBound.of_withLp_prod_of_eLpNorm_le`). The Gaussian
  `exp (-π ‖w‖²)` is its own Fourier transform, and it gives the factor
  `(q ^ (1 / q) / p ^ (1 / p)) ^ (dim W / 2)` (`TauCeti.FourierBound.of_withLp_prod`).

Iterating these, with `F_d` the best Fourier bound in dimension `d ≥ 1` at the conjugate exponents
`(p, p')`, `1 ≤ p ≤ 2`:

`(p ^ (1 / p) / p' ^ (1 / p')) ^ ((d - 1) / 2) F₁ ≤ F_d ≤ F₁ ^ d`

(`TauCeti.FourierBound.pow_finrank`, `TauCeti.FourierBound.of_finrank_le`, and
`TauCeti.fourierBound_euclideanSpace_dimension` on `ℝᵈ`). In particular a Banach space has Fourier
type `p` in one positive dimension exactly when it has Fourier type `p` in every positive dimension.
At `p = 1` every Fourier bound for a nonzero space is at least `1`
(`TauCeti.FourierBound.one_le`), which is attained by `‖𝓕 f‖_∞ ≤ ‖f‖₁`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type in different
  dimensions.
-/

public section

noncomputable section

open MeasureTheory Filter Module WithLp ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform Real RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A B : ℝ≥0}

/-! ### Invariance under isometries -/

/-- A Fourier bound on `V` is a Fourier bound on every space `W` linearly isometric to `V`: the
Fourier integral commutes with the isometry. -/
theorem FourierBound.of_linearIsometryEquiv (L : V ≃ₗᵢ[ℝ] W) (h : FourierBound X V p q A) :
    FourierBound X W p q A := by
  obtain ⟨U, hUA, hU⟩ := fourierBound_iff.1 h
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hL' : MeasurePreserving L.symm volume volume := L.symm.measurePreserving
  -- Conjugate `U` by the compositions with `L` and `L⁻¹`.
  let C : Lp X p (volume : Measure W) →L[ℂ] Lp X p (volume : Measure V) :=
    (Lp.compMeasurePreservingₗᵢ ℂ L hL).toContinuousLinearMap
  let D : Lp X q (volume : Measure V) →L[ℂ] Lp X q (volume : Measure W) :=
    (Lp.compMeasurePreservingₗᵢ ℂ L.symm hL').toContinuousLinearMap
  refine .intro (D.comp (U.comp C)) ?_ fun f hf ↦ ?_
  · calc ‖D.comp (U.comp C)‖ ≤ ‖D‖ * (‖U‖ * ‖C‖) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ 1 * (A * 1) := by
          gcongr
          exacts [LinearIsometry.norm_toContinuousLinearMap_le _,
            LinearIsometry.norm_toContinuousLinearMap_le _]
      _ = A := by simp
  -- `C f = f ∘ L`, whose Fourier transform is `𝓕 f ∘ L`.
  have hCf : (C f : V → X) =ᵐ[volume] f ∘ L := Lp.coeFn_compMeasurePreserving f hL
  have hCf₁ : Integrable (C f : V → X) :=
    ((hL.integrable_comp_emb L.toHomeomorph.measurableEmbedding).2 hf).congr hCf.symm
  have hF (v : V) : 𝓕 (C f : V → X) v = 𝓕 (f : W → X) (L v) := by
    rw [Real.fourier_congr_ae hCf, Real.fourier_comp_linearIsometry]
  have hUC : (U (C f) : V → X) ∘ L.symm =ᵐ[volume] 𝓕 (C f : V → X) ∘ L.symm :=
    hL'.quasiMeasurePreserving.ae_eq_comp (hU _ hCf₁)
  filter_upwards [Lp.coeFn_compMeasurePreserving (U (C f)) hL', hUC] with w h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  -- `D (U (C f))` is `U (C f) ∘ L⁻¹` by definition of `D`.
  exact h₁.trans (h₂.trans (by rw [hF, LinearIsometryEquiv.apply_symm_apply]))

/-- **Fourier bounds are invariant under linear isometries.** -/
theorem fourierBound_congr_linearIsometryEquiv (L : V ≃ₗᵢ[ℝ] W) :
    FourierBound X V p q A ↔ FourierBound X W p q A :=
  ⟨.of_linearIsometryEquiv L, .of_linearIsometryEquiv L.symm⟩

/-- **Fourier bounds only depend on the dimension.** Two finite-dimensional real inner product
spaces of the same dimension have the same Fourier bounds. -/
theorem fourierBound_congr_of_finrank_eq (h : finrank ℝ V = finrank ℝ W) :
    FourierBound X V p q A ↔ FourierBound X W p q A :=
  fourierBound_congr_linearIsometryEquiv
    (((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr.trans
      (stdOrthonormalBasis ℝ W).repr.symm)

/-- Every constant is a Fourier bound for the zero space. -/
theorem fourierBound_of_subsingleton [Subsingleton X] : FourierBound X V p q A :=
  .intro 0 (by simp) fun _ _ ↦ ae_of_all _ fun _ ↦ Subsingleton.elim _ _

/-! ### Functions on a Euclidean product -/

section Product

/-- The `Lʳ` seminorm of the tensor product `(w, v) ↦ g w • f v` on `WithLp 2 (W × V)` is
`‖g‖_r ‖f‖_r`. -/
private theorem eLpNorm_withLp_prod_smul {g : W → ℂ} {f : V → X}
    (hg : AEStronglyMeasurable g volume) (hf : AEStronglyMeasurable f volume) (r : ℝ≥0∞) :
    eLpNorm (fun z : WithLp 2 (W × V) ↦ g z.fst • f z.snd) r volume =
      eLpNorm g r volume * eLpNorm f r volume := by
  have hm : AEStronglyMeasurable (fun z : WithLp 2 (W × V) ↦ g z.fst • f z.snd) volume :=
    (hg.comp_fst.smul hf.comp_snd).comp_measurePreserving (WithLp.volume_preserving_ofLp W V)
  rw [← eLpNorm_comp_measurePreserving hm (WithLp.volume_preserving_toLp W V),
    Measure.volume_eq_prod]
  exact eLpNorm_prod_smul hg hf

/-- **Tensoring a Fourier estimate.** If `A` is a Fourier bound for `X` on the Euclidean product
`W × V`, then for an integrable scalar `g ∈ Lᵖ(W)` and an integrable `f ∈ Lᵖ(V; X)`,
`‖𝓕 g‖_q ‖𝓕 f‖_q ≤ A ‖g‖_p ‖f‖_p`: apply the bound to `(w, v) ↦ g w • f v`. -/
theorem FourierBound.eLpNorm_fourier_mul_le_of_withLp_prod
    (h : FourierBound X (WithLp 2 (W × V)) p q A) {g : W → ℂ} (hg : Integrable g)
    (hgp : MemLp g p volume) {f : V → X} (hf : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (𝓕 g) q volume * eLpNorm (𝓕 f) q volume ≤
      A * (eLpNorm g p volume * eLpNorm f p volume) := by
  set F : WithLp 2 (W × V) → X := fun z ↦ g z.fst • f z.snd
  have hF : Integrable F := by
    have hm : AEStronglyMeasurable F volume :=
      (hg.aestronglyMeasurable.comp_fst.smul
        hf.aestronglyMeasurable.comp_snd).comp_measurePreserving
          (WithLp.volume_preserving_ofLp W V)
    exact ((WithLp.volume_preserving_toLp W V).integrable_comp hm).1 (hg.smul_prod hf)
  have hFp : MemLp F p volume := by
    rw [memLp_iff, eLpNorm_withLp_prod_smul hg.aestronglyMeasurable hf.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hgp.eLpNorm_lt_top hfp.eLpNorm_lt_top
  have key := h.eLpNorm_fourier_le hF hFp
  rwa [funext (Real.fourier_prod_smul g f), eLpNorm_withLp_prod_smul
    hg.continuous_fourier.aestronglyMeasurable hf.continuous_fourier.aestronglyMeasurable,
    eLpNorm_withLp_prod_smul hg.aestronglyMeasurable hf.aestronglyMeasurable] at key

/-- **Fourier bounds descend to factors.** Let `A` be a Fourier bound for `X` on the Euclidean
product `W × V`, with `p < ∞`. If an integrable scalar test function `g ∈ Lᵖ(W)` has
`0 < ‖𝓕 g‖_q < ∞` and `‖g‖_p ≤ c ‖𝓕 g‖_q`, then `A c` is a Fourier bound for `X` on `V`. -/
theorem FourierBound.of_withLp_prod_of_eLpNorm_le [CompleteSpace X]
    (h : FourierBound X (WithLp 2 (W × V)) p q A) (hp : p ≠ ∞) {g : W → ℂ} (hg : Integrable g)
    (hgp : MemLp g p volume) (hFg₀ : eLpNorm (𝓕 g) q volume ≠ 0)
    (hFg : eLpNorm (𝓕 g) q volume ≠ ∞) {c : ℝ≥0}
    (hc : eLpNorm g p volume ≤ c * eLpNorm (𝓕 g) q volume) :
    FourierBound X V p q (A * c) := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp ↦ ?_
  refine (ENNReal.mul_le_mul_iff_right hFg₀ hFg).1 ?_
  calc eLpNorm (𝓕 g) q volume * eLpNorm (𝓕 f) q volume
      ≤ A * (eLpNorm g p volume * eLpNorm f p volume) :=
        h.eLpNorm_fourier_mul_le_of_withLp_prod hg hgp hf hfp
    _ ≤ A * (c * eLpNorm (𝓕 g) q volume * eLpNorm f p volume) := by gcongr
    _ = eLpNorm (𝓕 g) q volume * (↑(A * c) * eLpNorm f p volume) := by
        push_cast
        ring

/-- **Fourier bounds descend to factors, with the Gaussian constant.** If `A` is a Fourier bound
for `X` on the Euclidean product `W × V`, with `p < ∞`, then
`A (q ^ (1 / q) / p ^ (1 / p)) ^ (dim W / 2)` is a Fourier bound for `X` on `V` (with
`ENNReal.toReal` reading `∞` and `1 / ∞` as `0`, and `0 ^ 0 = 1`). Test with the self-dual Gaussian
`exp (-π ‖w‖²)` on `W`, whose `Lʳ` norm is `r ^ (-dim W / (2 r))`. -/
theorem FourierBound.of_withLp_prod [CompleteSpace X]
    (h : FourierBound X (WithLp 2 (W × V)) p q A) (hp : p ≠ ∞) :
    FourierBound X V p q
      (A * ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
        ((finrank ℝ W : ℝ) / 2)).toNNReal) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  -- The self-dual Gaussian `g = exp (-π ‖w‖²)` has `‖g‖_r = (r ^ (1 / r)) ^ (-dim W / 2)`.
  set g : 𝓢(W, ℂ) := SchwartzMap.gaussian (b := π) (by simpa using Real.pi_pos)
  have hFg : 𝓕 (g : W → ℂ) = g := by
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi]
  have hgr {r : ℝ≥0∞} (hr : r ≠ 0) : eLpNorm g r volume =
      ENNReal.ofReal ((r.toReal ^ (r⁻¹).toReal) ^ (-(finrank ℝ W : ℝ) / 2)) := by
    rcases eq_or_ne r ∞ with rfl | hr'
    · simp [g, SchwartzMap.eLpNorm_gaussian_top]
    have hr₀ : 0 < r.toReal := ENNReal.toReal_pos hr hr'
    rw [SchwartzMap.eLpNorm_gaussian _ hr hr', Complex.ofReal_re,
      div_mul_cancel_left₀ Real.pi_ne_zero, ENNReal.toReal_inv, ← Real.rpow_mul hr₀.le,
      Real.inv_rpow hr₀.le, ← Real.rpow_neg hr₀.le]
    congr 2
    field_simp
  -- The bases `a = p ^ (1 / p)` and `b = q ^ (1 / q)` are positive.
  have hpos {r : ℝ≥0∞} (hr : 1 ≤ r) : 0 < r.toReal ^ (r⁻¹).toReal := by
    rcases eq_or_ne r ∞ with rfl | hr'
    · simp
    · exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hr') _
  set a := p.toReal ^ (p⁻¹).toReal
  set b := q.toReal ^ (q⁻¹).toReal
  have ha : 0 < a := hpos Fact.out
  have hb : 0 < b := hpos Fact.out
  refine h.of_withLp_prod_of_eLpNorm_le hp g.integrable (g.memLp p) ?_ ?_ (le_of_eq ?_)
  · rw [hFg, hgr hq₀, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hb _
  · rw [hFg, hgr hq₀]
    exact ENNReal.ofReal_ne_top
  · -- `a ^ (-n / 2) = (b / a) ^ (n / 2) * b ^ (-n / 2)` with `n = dim W`.
    rw [hFg, hgr hp₀, hgr hq₀, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [neg_div, Real.rpow_neg ha.le, Real.rpow_neg hb.le, Real.div_rpow hb.le ha.le]
    field_simp

/-- The partial Fourier transform `(x, η) ↦ 𝓕 (F (x, ·)) η` in the second variable of an integrable
function `F` on `V × W` is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_fourier_prod_right {F : V × W → X}
    (hF : Integrable F ((volume : Measure V).prod volume)) :
    AEStronglyMeasurable (fun z : V × W ↦ 𝓕 (fun y ↦ F (z.1, y)) z.2)
      ((volume : Measure V).prod volume) := by
  -- Replace `F` by a strongly measurable representative and use measurability of parametric
  -- integrals.
  set F' := hF.aestronglyMeasurable.mk F
  have hF' : StronglyMeasurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hFF' : F =ᵐ[(volume : Measure V).prod volume] F' := hF.aestronglyMeasurable.ae_eq_mk
  refine ⟨fun z ↦ ∫ y, (𝐞 (-⟪y, z.2⟫) : ℂ) • F' (z.1, y), ?_, ?_⟩
  · refine StronglyMeasurable.integral_prod_right
      (f := fun (z : V × W) (y : W) ↦ (𝐞 (-⟪y, z.2⟫) : ℂ) • F' (z.1, y)) ?_
    refine StronglyMeasurable.smul ?_ (hF'.comp_measurable (by fun_prop))
    exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (by fun_prop))).stronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hFF')]
      with z hz
    rw [Real.fourier_congr_ae hz, Real.fourier_eq]
    simp only [Circle.smul_def]

/-- The first half of the product estimate: if `B` is a Fourier bound for `X` on `W` and
`p ≤ q < ∞`, the partial Fourier transform `G (x, η) = 𝓕 (F (x, ·)) η` of an integrable
`F ∈ Lᵖ(V × W; X)` has mixed norm `‖‖G (·, η)‖_{Lᵖ}‖_{L^q_η} ≤ B ‖F‖_p`. Apply `B` on almost every
section `F (x, ·)` and exchange the two norms by Minkowski's inequality. -/
private theorem eLpNorm_eLpNorm_fourier_prod_right_le (hB : FourierBound X W p q B)
    (hpq : p ≤ q) (hq : q ≠ ∞) {F : V × W → X}
    (hF : Integrable F ((volume : Measure V).prod volume))
    (hFp : MemLp F p ((volume : Measure V).prod volume)) :
    eLpNorm (fun η ↦ eLpNorm (fun x ↦ 𝓕 (fun y ↦ F (x, y)) η) p volume) q volume ≤
      B * eLpNorm F p ((volume : Measure V).prod volume) := by
  have hG := aestronglyMeasurable_fourier_prod_right hF
  refine (eLpNorm_eLpNorm_swap_le hG hpq hq).trans ?_
  have hsec : ∀ᵐ x ∂(volume : Measure V), eLpNorm (fun η ↦ 𝓕 (fun y ↦ F (x, y)) η) q volume ≤
      B * eLpNorm (fun y ↦ F (x, y)) p volume := by
    filter_upwards [hF.prod_right_ae, hFp.ae_memLp_prod_right] with x hx₁ hxp
    exact hB.eLpNorm_fourier_le hx₁ hxp
  calc eLpNorm (fun x ↦ eLpNorm (fun η ↦ 𝓕 (fun y ↦ F (x, y)) η) q volume) p volume
      ≤ eLpNorm (fun x ↦ (B : ℝ≥0∞) * eLpNorm (fun y ↦ F (x, y)) p volume) p volume :=
        eLpNorm_mono_eNorm_ae hG.eLpNorm_prod_right (by simpa using hsec)
    _ = B * eLpNorm F p ((volume : Measure V).prod volume) := by
        rw [eLpNorm_const_mul_ennreal hF.aestronglyMeasurable.eLpNorm_prod_right,
          ← eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]

/-- **Fourier bounds multiply on products.** For `p ≤ q < ∞`, if `A` is a Fourier bound for `X` on
`V` and `B` is one on `W`, then `A B` is a Fourier bound for `X` on the Euclidean product `V × W`.

The Fourier integral on `V × W` is the partial transform in `y ∈ W` followed by the partial
transform in `x ∈ V`. The bound `B` controls `‖𝓕_W f (x, ·)‖_q` for almost every `x`, Minkowski's
inequality for mixed norms (`p ≤ q`) exchanges the order of the norms, and the bound `A` then
controls `‖𝓕 f (·, η)‖_q` for almost every `η`. -/
theorem FourierBound.withLp_prod [CompleteSpace X] (hA : FourierBound X V p q A)
    (hB : FourierBound X W p q B) (hpq : p ≤ q) (hq : q ≠ ∞) :
    FourierBound X (WithLp 2 (V × W)) p q (A * B) := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine fourierBound_of_forall_eLpNorm_fourier_le (ne_top_of_le_ne_top hq hpq) fun f hf hfp ↦ ?_
  set μ := (volume : Measure V)
  set ν := (volume : Measure W)
  -- Work with `F = f ∘ toLp` on `V × W` and its partial transform `G` in the second variable.
  have hto : MeasurePreserving (toLp 2) (μ.prod ν) (volume : Measure (WithLp 2 (V × W))) :=
    WithLp.volume_preserving_toLp V W
  set F : V × W → X := fun z ↦ f (toLp 2 z)
  have hF : Integrable F (μ.prod ν) := (hto.integrable_comp hf.aestronglyMeasurable).2 hf
  have hFp : eLpNorm F p (μ.prod ν) = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hfp.aestronglyMeasurable hto
  set G : V × W → X := fun z ↦ 𝓕 (fun y ↦ F (z.1, y)) z.2
  have hG : AEStronglyMeasurable G (μ.prod ν) := aestronglyMeasurable_fourier_prod_right hF
  have hfG (ξ : V) (η : W) : 𝓕 f (toLp 2 (ξ, η)) = 𝓕 (fun x ↦ G (x, η)) ξ := by
    rw [Real.fourier_eq_partialFourierFst_partialFourierSnd hf]
    -- Both sides are the iterated transform; the right side unfolds the local definition of `G`.
    simp only [Real.partialFourierFst_apply, Real.partialFourierSnd_apply, toLp_fst, toLp_snd]
    rfl
  -- The bound `B` and Minkowski's inequality control the mixed norm of `G`.
  have hmix : eLpNorm (fun η ↦ eLpNorm (fun x ↦ G (x, η)) p μ) q ν ≤ B * eLpNorm f p volume :=
    (eLpNorm_eLpNorm_fourier_prod_right_le hB hpq hq hF
      (hfp.comp_measurePreserving hto)).trans_eq (by rw [hFp])
  -- Almost every section `G (·, η)` is integrable and in `Lᵖ`, so the bound `A` applies.
  have hsecV : ∀ᵐ η ∂ν, eLpNorm (fun ξ ↦ 𝓕 f (toLp 2 (ξ, η))) q μ ≤
      A * eLpNorm (fun x ↦ G (x, η)) p μ := by
    have hfin : ∀ᵐ η ∂ν, eLpNorm (fun x ↦ G (x, η)) p μ < ∞ :=
      ae_lt_top_of_eLpNorm_ne_top hq₀ (hmix.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (memLp_iff.1 hfp))).ne
    filter_upwards [hfin, hG.prodMk_right] with η hηp hηm
    -- `‖G (x, η)‖ ≤ ∫ ‖F (x, y)‖ dy`, which is integrable in `x`.
    have hη₁ : Integrable (fun x ↦ G (x, η)) μ :=
      hF.integral_norm_prod_left.mono' hηm
        (ae_of_all _ fun x ↦ Real.norm_fourier_le_integral_norm _ _)
    simp_rw [hfG]
    exact hA.eLpNorm_fourier_le hη₁ hηp
  -- Compute the `L^q` norm on `V × W` with the inner integral over `V`, and combine.
  have hFf : AEStronglyMeasurable (fun z : V × W ↦ 𝓕 f (toLp 2 z)) (μ.prod ν) :=
    (hf.continuous_fourier.comp (by fun_prop)).aestronglyMeasurable
  calc eLpNorm (𝓕 f) q volume
      = eLpNorm (fun η ↦ eLpNorm (fun ξ ↦ 𝓕 f (toLp 2 (ξ, η))) q μ) q ν := by
        rw [← eLpNorm_comp_measurePreserving hf.continuous_fourier.aestronglyMeasurable hto,
          ← eLpNorm_prod_eq_eLpNorm_eLpNorm_left hFf]
        -- `𝓕 f ∘ toLp 2` is `z ↦ 𝓕 f (toLp 2 z)` by definition of composition.
        rfl
    _ ≤ eLpNorm (fun η ↦ (A : ℝ≥0∞) * eLpNorm (fun x ↦ G (x, η)) p μ) q ν :=
        eLpNorm_mono_eNorm_ae hFf.eLpNorm_prod_left (by simpa using hsecV)
    _ = A * eLpNorm (fun η ↦ eLpNorm (fun x ↦ G (x, η)) p μ) q ν :=
        eLpNorm_const_mul_ennreal hG.eLpNorm_prod_left
    _ ≤ A * (B * eLpNorm f p volume) := by gcongr
    _ = ↑(A * B) * eLpNorm f p volume := by push_cast; ring

end Product

/-! ### Comparison between dimensions -/

section Dimension

/-- **Fourier bounds at `(1, ∞)` are at least `1`.** For a nonzero space, testing on the Gaussian
`g`, which has `‖𝓕 g‖_∞ = ‖g‖₁ = 1`, shows `1 ≤ A`. This is attained: `‖𝓕 f‖_∞ ≤ ‖f‖₁`
(`TauCeti.fourierBound_one_top`). -/
theorem FourierBound.one_le [CompleteSpace X] [Nontrivial X] (h : FourierBound X V 1 ∞ A) :
    1 ≤ A := by
  set g : 𝓢(V, ℂ) := SchwartzMap.gaussian (b := π) (by simpa using Real.pi_pos)
  have h₁ : eLpNorm g 1 volume = 1 := by
    simp [g, SchwartzMap.eLpNorm_gaussian _ one_ne_zero ENNReal.one_ne_top]
  have key := h.eLpNorm_fourier_complex_le g.integrable (g.memLp 1)
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi,
    SchwartzMap.eLpNorm_gaussian_top, h₁, mul_one] at key
  exact_mod_cast key

/-- **Fourier bounds in higher dimensions.** For `p ≤ q < ∞`, if `A` is a Fourier bound for `X` on
a space `V` of dimension one, then `A ^ dim W` is a Fourier bound for `X` on every space `W` of
positive dimension. -/
theorem FourierBound.pow_finrank [CompleteSpace X] (h : FourierBound X V p q A)
    (hV : finrank ℝ V = 1) (hpq : p ≤ q) (hq : q ≠ ∞) (hW : 0 < finrank ℝ W) :
    FourierBound X W p q (A ^ finrank ℝ W) := by
  -- Induction on the dimension, through the Euclidean spaces `ℝⁿ⁺¹ ≃ ℝⁿ × V`.
  have key (n : ℕ) (hn : 1 ≤ n) : FourierBound X (EuclideanSpace ℝ (Fin n)) p q (A ^ n) := by
    induction n, hn using Nat.le_induction with
    | base => simpa using (fourierBound_congr_of_finrank_eq (by simp [hV])).1 h
    | succ n _ ih =>
      rw [pow_succ]
      exact (fourierBound_congr_of_finrank_eq
        (by simp [WithLp.finrank_eq, Module.finrank_prod, hV])).1 (ih.withLp_prod h hpq hq)
  exact (fourierBound_congr_of_finrank_eq (by simp)).1 (key _ hW)

/-- **Fourier bounds in lower dimensions.** For `p < ∞`, if `A` is a Fourier bound for `X` on `W`,
then `A (q ^ (1 / q) / p ^ (1 / p)) ^ ((dim W - dim V) / 2)` is a Fourier bound for `X` on every
space `V` of dimension at most `dim W` (with `ENNReal.toReal` reading `∞` and `1 / ∞` as `0`, and
`0 ^ 0 = 1`). Write `W` as `ℝᵏ × V` and tensor with a Gaussian on `ℝᵏ`. -/
theorem FourierBound.of_finrank_le [CompleteSpace X] (h : FourierBound X W p q A) (hp : p ≠ ∞)
    (hVW : finrank ℝ V ≤ finrank ℝ W) :
    FourierBound X V p q
      (A * ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
        (((finrank ℝ W - finrank ℝ V : ℕ) : ℝ) / 2)).toNNReal) := by
  have h' := (fourierBound_congr_of_finrank_eq
    (W := WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ W - finrank ℝ V)) × V))
    (by simp [WithLp.finrank_eq, Module.finrank_prod, Nat.sub_add_cancel hVW])).1 h
  simpa using h'.of_withLp_prod hp

omit [Fact (1 ≤ q)] in
/-- For conjugate exponents with `p ≤ 2`, the dual exponent `q` is at least `p`. -/
private theorem le_of_inv_add_inv_eq_one (hp : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) : p ≤ q := by
  by_contra! hqp
  have hp' : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
  have h2 : 2⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.2 hp
  have := (ENNReal.add_lt_add_left hp' (ENNReal.inv_lt_inv.2 hqp)).trans_eq hpq
  have h22 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ p⁻¹ + p⁻¹ := add_le_add h2 h2
  rw [ENNReal.inv_two_add_inv_two] at h22
  exact (h22.trans_lt this).false

/-- **Fourier type in different dimensions on `ℝᵈ`.** Let `1 ≤ p ≤ 2` and `q = p'` the conjugate
exponent, and `d ≥ 1`. A Fourier bound `A` for `X` on `ℝ` gives the Fourier bound `A ^ d` on `ℝᵈ`,
and a Fourier bound `A` on `ℝᵈ` gives the Fourier bound
`A (q ^ (1 / q) / p ^ (1 / p)) ^ ((d - 1) / 2)` on `ℝ`. Hence `X` has Fourier type `p` on `ℝ`
exactly when it has Fourier type `p` on `ℝᵈ`, and with `F_d` the best constant,
`(p ^ (1 / p) / q ^ (1 / q)) ^ ((d - 1) / 2) F₁ ≤ F_d ≤ F₁ ^ d`. -/
theorem fourierBound_euclideanSpace_dimension [CompleteSpace X] {d : ℕ} (hd : 0 < d)
    (hp : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) (A : ℝ≥0) :
    (FourierBound X (EuclideanSpace ℝ (Fin 1)) p q A →
      FourierBound X (EuclideanSpace ℝ (Fin d)) p q (A ^ d)) ∧
    (FourierBound X (EuclideanSpace ℝ (Fin d)) p q A →
      FourierBound X (EuclideanSpace ℝ (Fin 1)) p q
        (A * ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
          (((d : ℝ) - 1) / 2)).toNNReal)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne q ∞ with rfl | hq
    · -- At `(1, ∞)` every bound for a nonzero space is at least `1`, which is a bound in every
      -- dimension.
      obtain rfl : p = 1 := by simpa using hpq
      cases subsingleton_or_nontrivial X
      · exact fourierBound_of_subsingleton
      · exact fourierBound_one_top.mono (one_le_pow₀ h.one_le)
    · simpa using h.pow_finrank (W := EuclideanSpace ℝ (Fin d)) (by simp)
        (le_of_inv_add_inv_eq_one hp hpq) hq (by simpa using hd)
  · have hcast : (((finrank ℝ (EuclideanSpace ℝ (Fin d)) -
        finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℕ) : ℝ)) = (d : ℝ) - 1 := by
      simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne')]
    simpa only [hcast] using
      h.of_finrank_le (V := EuclideanSpace ℝ (Fin 1)) (hp.trans_lt ENNReal.ofNat_lt_top).ne
        (by simp only [finrank_euclideanSpace_fin]; omega)

end Dimension

end TauCeti
